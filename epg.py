#!/usr/bin/env python3
"""Hun EPG - magyar XMLTV EPG generátor, musor.tv alapján.

Egyetlen forrás: musor.tv

Minden futáskor (pl. 30 percenként):
  - a musor.tv adatait folyamatosan, kíméletesen frissíti (néhány tucat csatorna futásonként),
  - csatornánként ellenőrzi, hogy van-e érvényes műsor most és a következő órákra,
  - ha a musor.tv épp nem elérhető, a már letöltött műsort tartja meg, és később újrapróbálja,
  - kiírja: epg.xml.gz, epg.xml, report.txt, info.html, status.json, state.json.gz

Csak a Python standard könyvtárát használja.

Helyi teszt:   python epg.py --out output
GitHubon:      python epg.py --out public/<titok> --state-url https://.../<titok>/state.json.gz
"""
import argparse
import gzip
import html
import io
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from xml.sax.saxutils import escape, quoteattr

# ----------------------------------------------------------------- beállítások
DAYS = 4                    # hány napot lásson előre az EPG
MIN_AHEAD_H = 12            # érvényes, ha legalább ennyi órányi műsor van még előre
PRIMARY_REFRESH_H = 24       # musor.tv adat ennyi óránként frissül csatornánként (a felhasználó saját csatornái)
SLOW_REFRESH_H = 48          # saját, de kevésbé fontos csatornák (kedvencek.json "ritkabban")
OTHER_REFRESH_H = 72         # a többi csatorna ritkábban (kímélet); 12 óránál kevesebb előre -> úgyis frissül
RETRY_MIN = 25              # hibás forrást ennyi perc után próbálunk újra (visszaállás)
INVALID_REFRESH_H = 24       # ha a forrás működik, de kevés adatot ad (pl. helyi TV), ennyi óránként nézzük újra
MAX_FAILS_IN_ROW = 4        # ennyi egymás utáni hiba után az adott forrást ebben a futásban kihagyjuk (nem elérhető)
MAX_PRIMARY_PER_RUN = 26    # musor.tv csatornaoldal-lekérések max. száma egy futásban
MUSOR_BUDGET = 20           # musor.tv összes lekérés (csatorna + adatlap) max. egy futásban - kímélet!
MAX_NO_ANSWER = 2           # ennyi válasz nélküli kérés után a musor.tv-t ebben a futásban békén hagyjuk
REFUSED_PAUSE_H = 12        # ha a musor.tv elutasít (403/429), ennyi óráig nem kérdezzük
MIN_GAP_MIN = 170            # két futás között legalább ennyi percig nem kérdezzük a musor.tv-t
REQUEST_DELAY = 0.8         # másodperc két lekérés között ugyanarra az oldalra
HOST_DELAY = {"musor.tv": 2.5}  # a musor.tv-t lassabban kérdezzük
KEEP_PAST_H = 6             # ennyi órányi múltbeli műsort hagy meg
MAX_DETAIL_PER_RUN = 50     # ennyi musor.tv adatlapot kér le legfeljebb egy futásban (a MUSOR_BUDGET-en belül)
DETAIL_CACHE_DAYS = 7       # a letöltött leírásokat ennyi napig megjegyzi
SOURCES = ("musortv",)
SOURCE_NAMES = {"musortv": "musor.tv"}

UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36"
ROOT = Path(__file__).resolve().parent


# ----------------------------------------------------------------- időzóna (CET/CEST, függőség nélkül)
def _last_sunday(year, month):
    d = datetime(year, month + 1, 1, tzinfo=timezone.utc) - timedelta(days=1) if month < 12 else datetime(year, 12, 31, tzinfo=timezone.utc)
    return d - timedelta(days=(d.weekday() + 1) % 7)


def bp_offset(ts):
    """Budapesti UTC-eltolás (óra) egy UTC időbélyegre."""
    dt = datetime.fromtimestamp(ts, timezone.utc)
    start = _last_sunday(dt.year, 3).replace(hour=1)
    end = _last_sunday(dt.year, 10).replace(hour=1)
    return 2 if start <= dt < end else 1


def xmltv_time(ts):
    off = bp_offset(ts)
    dt = datetime.fromtimestamp(ts + off * 3600, timezone.utc)
    return dt.strftime("%Y%m%d%H%M%S") + f" +0{off}00"


# ----------------------------------------------------------------- HTTP
_last_hit = {}
_blocked = set()      # ebben a futásban lassítást kért oldalak (429) -> nem kérdezzük tovább
_refused = set()      # ebben a futásban 403/429-et adott oldalak -> utána hosszabb pihenő
_resting = set()      # szándékos pihenő (kímélet) -> most nem kérdezzük, ez nem hiba
_no_answer = {}       # egymás utáni válasz nélküli kérések oldalanként
_count = {}           # lekérések száma oldalanként ebben a futásban


class RateLimited(RuntimeError):
    """Az oldal lassítást kért, vagy elértük a futásonkénti keretet."""


# ----------------------------------------------------------------- házirend (robots.txt)
ROBOTS_REFRESH_H = 24
_robots = {}          # host -> [(allow, minta), ...] a "User-agent: *" csoportból


def parse_robots(text):
    """A 'User-agent: *' csoport Allow/Disallow sorai."""
    rules, group, in_star, seen_rule = [], [], False, False
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if ":" not in line:
            continue
        k, v = (x.strip() for x in line.split(":", 1))
        k = k.lower()
        if k == "user-agent":
            if seen_rule:  # új csoport kezdődik
                group, in_star, seen_rule = [], False, False
            group.append(v)
            in_star = in_star or v == "*"
        elif k in ("allow", "disallow"):
            seen_rule = True
            if in_star and v:
                rules.append((k == "allow", v))
    return rules


def _robots_match(pattern, path):
    rx = "".join(".*" if ch == "*" else ("$" if ch == "$" and i == len(pattern) - 1 else re.escape(ch))
                 for i, ch in enumerate(pattern))
    return re.match(rx, path) is not None


def robots_allowed(host, path):
    """Google-féle szabály: a leghosszabb illeszkedő minta dönt, egyenlőnél az Allow nyer."""
    best = None
    for allow, pat in _robots.get(host, []):
        if _robots_match(pat, path):
            key = (len(pat), allow)
            if best is None or key > best:
                best = key
    return best is None or best[1]


def load_robots(state, now, note, host="musor.tv"):
    """Naponta egyszer elolvassa az oldal házirendjét; hiba esetén a legutóbbit használja."""
    r = state.setdefault("robots", {})
    if now - r.get("fetched", 0) >= ROBOTS_REFRESH_H * 3600 and host not in _resting:
        try:
            r["rules"] = parse_robots(http_get(f"https://{host}/robots.txt").decode("utf-8", errors="replace"))
            r["fetched"] = now
            note(f"{host}: házirend (robots.txt) beolvasva, {len(r['rules'])} szabály")
        except Exception as e:  # noqa: BLE001
            if "404" in str(e) or "410" in str(e):  # nincs házirend -> minden szabad
                r["rules"], r["fetched"] = [], now
            else:
                note(f"{host}: házirend most nem olvasható ({e}), a legutóbbit használjuk")
    _robots[host] = [tuple(x) for x in r.get("rules", [])]


def _host(url):
    h = url.split("/")[2]
    return h[4:] if h.startswith("www.") else h


def http_get(url, tries=2):
    host = _host(url)
    if host in _resting:
        raise RateLimited(f"{host}: pihenő (kímélet), most szándékosan nem kérdezzük - ez nem hiba")
    if host in _blocked:
        raise RateLimited(f"{host}: nem válaszol vagy lassítást kért, ebben a futásban már nem kérdezzük")
    path = "/" + url.split("/", 3)[3] if url.count("/") >= 3 else "/"
    if not path.startswith("/robots.txt") and not robots_allowed(host, path):
        raise RateLimited(f"{host}: a házirend (robots.txt) tiltja ezt az oldalt, nem kérjük le: {path}")
    if host == "musor.tv" and _count.get(host, 0) >= MUSOR_BUDGET:
        raise RateLimited("musor.tv: futásonkénti keret elérve")
    _count[host] = _count.get(host, 0) + 1
    wait = HOST_DELAY.get(host, REQUEST_DELAY) - (time.time() - _last_hit.get(host, 0))
    if wait > 0:
        time.sleep(wait)
    err = None
    if host == "musor.tv":
        tries = 1
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "hu-HU,hu;q=0.9", "Accept-Encoding": "gzip"})
            with urllib.request.urlopen(req, timeout=30) as r:
                data = r.read()
                if r.headers.get("Content-Encoding") == "gzip":
                    data = gzip.decompress(data)
            _last_hit[host] = time.time()
            _no_answer[host] = 0
            return data
        except urllib.error.HTTPError as e:
            err = e
            if e.code in (403, 429):  # elutasít / lassítást kér -> ebben a futásban békén hagyjuk
                _blocked.add(host)
                _refused.add(host)
                _last_hit[host] = time.time()
                raise RateLimited(f"{host}: HTTP {e.code}, az oldal most nem enged be") from e
            if e.code in (404, 410):
                break
        except Exception as e:  # noqa: BLE001 - halozati hiba, ujraprobaljuk
            err = e
        _no_answer[host] = _no_answer.get(host, 0) + 1
        time.sleep(2 * (i + 1))
    _last_hit[host] = time.time()
    if host == "musor.tv" and _no_answer.get(host, 0) >= MAX_NO_ANSWER:
        _blocked.add(host)
    raise RuntimeError(f"{url}: {err}")


def clean(s, limit=None):
    if not s:
        return ""
    s = re.sub(r"<br\s*/?>|</(?:b|strong|p|h\d)>", "\n", s)
    s = re.sub(r"<[^>]+>", "", s)
    s = html.unescape(s)
    s = re.sub(r"[ \t\r\f\v]+", " ", s)
    s = re.sub(r"\n\s*", "\n", s).strip()
    return s[:limit].rstrip() if limit and len(s) > limit else s


def one_desc(long_t, short_t):
    """Egysoros leírás: a hosszú leírás elöl, a rövid info (műfaj, év) a végén zárójelben.
    Sok lejátszó csak az első sort mutatja, ezért nincs sortörés."""
    long_t = re.sub(r"\s*\n\s*", " ", long_t or "").strip()
    short_t = re.sub(r"\s*\n\s*", " ", short_t or "").strip()
    if long_t and short_t and short_t not in long_t:
        return f"{long_t} ({short_t})"
    return long_t or short_t


def finish(progs, default_len=3600):
    """Sorba rendez, duplikátumot szűr, és a hiányzó végidőt a következő kezdésből számolja."""
    best = {}
    for p in progs:  # azonos kezdés -> a hosszabb leírásút tartjuk meg
        if p[0] not in best or len(p[4]) > len(best[p[0]][4]):
            best[p[0]] = p
    progs = sorted(best.values(), key=lambda p: p[0])
    for i, p in enumerate(progs):
        if not p[1]:
            nxt = progs[i + 1][0] if i + 1 < len(progs) else None
            p[1] = nxt if nxt and nxt - p[0] <= 8 * 3600 else p[0] + default_len
    return progs


# Egy műsor:  [start_ts, stop_ts, cím, alcím, leírás, kategória]

# ----------------------------------------------------------------- 1. musor.tv
def fetch_musortv(cid, now):
    s = http_get(f"https://musor.tv/heti/tvmusor/{cid}").decode("utf-8", errors="replace")
    # Az oldalon ajánló dobozok is vannak más csatornák műsoraival (pl. "Élő most az M1-en").
    # Ezek előtt közvetlenül egy csatorna-fejléc áll -> ha az nem a mi csatornánk, kihagyjuk.
    headers = [(m.start(), (re.search(r'href="([^"]+)"', m.group(0)) or re.search("", "")).group(1) if 'href="' in m.group(0) else "")
               for m in re.finditer(r'<a\b[^>]*class="channelheaderlink"[^>]*>', s)]
    own = f"/{cid}".lower()
    progs = []
    for m in re.finditer(r'itemtype="https://schema.org/BroadcastEvent"', s):
        pos = m.start()
        near = [h for h in headers if pos - 1500 < h[0] < pos]
        if near and not near[-1][1].lower().rstrip("/").endswith(own):
            continue  # más csatorna ajánlója
        b = s[pos:pos + 6000]
        st = re.search(r'itemprop="startDate" content="([^"]+)"', b)
        nm = re.search(r'itemprop="name"[^>]*>\s*(?:<a[^>]*>)?([^<]+)', b)
        if not st or not nm:
            continue
        start = int(datetime.fromisoformat(st.group(1).replace("Z", "+00:00")).timestamp())
        short = re.search(r'itemprop="description"[^>]*>(.*?)</div>', b, re.S)
        long_ = re.search(r'progentrylong"[^>]*>(.*?)</div>', b, re.S)
        short_t = clean(short.group(1) if short else "", 200)
        long_t = clean(long_.group(1) if long_ else "", 1500)
        link = re.search(r'itemprop="name"[^>]*>\s*<a[^>]*href="(/tvmusor/[^"]+)"', b)
        # 7. mező: adatlap URL, ha a hosszú leírás hiányzik (később onnan pótoljuk)
        progs.append([start, None, clean(nm.group(1), 300), "", one_desc(long_t, short_t), "",
                      link.group(1) if link and not long_t else ""])
    return finish(progs)


def fetch_musortv_detail(url):
    """Egy műsor adatlapjáról a teljes leírás + műfaj."""
    s = http_get("https://musor.tv" + url).decode("utf-8", errors="replace")
    m = re.search(r'<div class="event_description">(.*?)<div class="topseparator">', s, re.S)
    if not m:
        return "", ""
    block = re.sub(r'<div style="float[^>]*>.*?</div>', "", m.group(1), count=1, flags=re.S)
    ctype = re.search(r'<div class="event_content_type">(.*?)</div>', block, re.S)
    block = re.sub(r'<div class="event_content_type">.*?</div>', "", block, flags=re.S)
    text = clean(block, 2000)
    text = re.sub(r"^\([^)]*\)\s*", "", text)          # eredeti cím zárójelben az elején
    cat = clean(ctype.group(1)) if ctype else ""
    cat = re.sub(r"^(Információk|Film|Sorozat)\s*:\s*", "", cat)
    return text.strip(), cat


# ----------------------------------------------------------------- ellenőrzés
def is_valid(progs, now):
    if not progs:
        return False
    # éjjel nem sugárzó csatornáknál a következő műsor reggel kezdődhet -> 8 óra türelem
    return progs[0][0] <= now + 8 * 3600 and max(p[1] for p in progs) >= now + MIN_AHEAD_H * 3600


def coverage_h(progs, now):
    return round((max(p[1] for p in progs) - now) / 3600, 1) if progs else 0


# ----------------------------------------------------------------- állapot
STATE_VERSION = 2   # emelni kell, ha a feldolgozás változik -> minden forrás újra letöltődik


def load_state(state_file, state_url):
    raw = None
    if state_url:
        for i in range(4):
            try:
                raw = http_get(state_url, tries=2)
                print(f"Állapot betöltve: {state_url}")
                break
            except Exception as e:  # noqa: BLE001
                if "404" in str(e) and os.environ.get("EPG_FRESH_START") == "1":  # csak szándékos újrakezdésnél
                    print(f"Nincs korábbi állapot ({e}) -> teljes letöltés (EPG_FRESH_START=1)")
                    break
                print(f"Az állapot most nem tölthető le ({e}), újrapróba...")
                time.sleep(15 * (i + 1))
        else:
            # A GitHub épp akadozik: ilyenkor NEM indulunk üresről (az félkész EPG-t és sok lekérést okozna).
            # Kihagyjuk ezt a futást, a kint lévő EPG változatlan marad; a következő futás újra próbálja.
            print("SKIP: az állapot nem elérhető -> ez a futás kimarad, a kint lévő EPG változatlan")
            sys.exit(75)
    elif state_file and state_file.exists():
        raw = state_file.read_bytes()
        print(f"Állapot betöltve: {state_file}")
    if raw:
        try:
            st = json.loads(gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw)
            if st.get("version") != STATE_VERSION:
                print("Új feldolgozási verzió -> minden műsoradat újratöltése (a csatornalista-változások megmaradnak)")
                st["channels"] = {k: {} for k in st.get("channels", {})}
                st["version"] = STATE_VERSION
                st["full_refresh"] = True
            # 2026-12-21: .hu -> .hunepg azonosítók (a letöltött adat megmarad, nem kell újra lekérni)
            st["channels"] = {(k[:-3] + ".hunepg" if k.endswith(".hu") else k): v for k, v in st["channels"].items()}
            # csak a musor.tv adata marad meg (a korábbi többi forrásé törlődik)
            st["channels"] = {k: {x: v[x] for x in SOURCES if x in v} for k, v in st["channels"].items()}
            auto = st.get("auto") or {}
            auto["seen"] = {x: v for x, v in auto.get("seen", {}).items() if x in SOURCES}
            auto["added"] = [{x: c[x] for x in ("id", "name", "musortv")} for c in auto.get("added", []) if c.get("musortv")]
            auto["remap"] = {b: {x: v for x, v in m.items() if x in SOURCES} for b, m in auto.get("remap", {}).items()}
            if auto["seen"] or auto["added"]:
                st["auto"] = auto
            return st
        except Exception as e:  # noqa: BLE001
            print(f"Sérült állapotfájl, újrakezdés: {e}")
    return {"version": STATE_VERSION, "channels": {}}


def slot(state, ch_id, src):
    return state["channels"].setdefault(ch_id, {}).setdefault(src, {"fetched": 0, "tried": 0, "error": "", "progs": []})


def store(sl, progs, now, err=""):
    sl["tried"] = now
    if err:
        sl["error"] = err[:300]
        return
    sl["error"] = ""
    sl["fetched"] = now
    sl["progs"] = [p for p in progs if p[1] > now - KEEP_PAST_H * 3600]


DEAD_RETRY_H = 24           # műsor nélküli (üres) csatornát ennyi óránként nézünk csak meg


def is_dead(sl):
    """Sosem volt még műsora, és a musor.tv üres oldalt ad -> nem hiba, csak üres csatorna."""
    return not sl.get("fetched") and "üres oldal" in (sl.get("error") or "")


def needs_fetch(sl, now, refresh_h):
    """Kell-e most lekérni ezt a forrást ehhez a csatornához?"""
    if sl["tried"] and now - sl["tried"] < RETRY_MIN * 60:
        return False                        # nemrég próbáltuk, ne terheljük
    if is_dead(sl) and now - sl["tried"] < DEAD_RETRY_H * 3600:
        return False                        # sosem volt műsora (pl. TV Éger) -> elég naponta egyszer ránézni
    if sl["error"] or not sl["fetched"]:
        return True                         # hiba volt / nincs adat -> újrapróbálás (visszaállás)
    limit = refresh_h if is_valid(sl["progs"], now) else INVALID_REFRESH_H
    return now - sl["fetched"] > limit * 3600


def load_favorites():
    """A felhasználó saját csatornái (data/kedvencek.json). Ha hiányzik vagy hibás: mindegyik naponta frissül, mint régen."""
    try:
        return set(json.loads((ROOT / "data" / "kedvencek.json").read_text(encoding="utf-8"))["csatornak"])
    except Exception:  # noqa: BLE001
        return set()


FAVORITES = load_favorites()


def load_slow():
    try:
        return set(json.loads((ROOT / "data" / "kedvencek.json").read_text(encoding="utf-8")).get("ritkabban", []))
    except Exception:  # noqa: BLE001
        return set()


SLOW = load_slow()


def load_prio1():
    """Prio 1 csatornák (kedvencek.json "prio1"): mindig elöl, naponta. Ha van ilyen lista, a többi saját csatorna 2 naponta frissül."""
    try:
        return set(json.loads((ROOT / "data" / "kedvencek.json").read_text(encoding="utf-8")).get("prio1", []))
    except Exception:  # noqa: BLE001
        return set()


PRIO1 = load_prio1()


def load_musor_on():
    """data/beallitasok.json "musortv_be": false -> a musor.tv-t egyáltalán nem kérdezzük (főkapcsoló)."""
    try:
        return bool(json.loads((ROOT / "data" / "beallitasok.json").read_text(encoding="utf-8")).get("musortv_be", True))
    except Exception:  # noqa: BLE001
        return True


MUSOR_ON = load_musor_on()


def refresh_h(cid):
    """Hány óránként frissüljön egy csatorna: prio 1 24, többi saját 48, többi 72."""
    if FAVORITES and cid not in FAVORITES:
        return OTHER_REFRESH_H
    if PRIO1:
        return PRIMARY_REFRESH_H if cid in PRIO1 else SLOW_REFRESH_H
    return SLOW_REFRESH_H if cid in SLOW else PRIMARY_REFRESH_H

FILM_RE = re.compile(r"film|sorozat", re.I)


def title_key(url):
    """/tvmusor/Zoom_In_I_99_/60066998 -> Zoom_In (sorozatrész-szám nélkül)"""
    return re.sub(r"(_[IVXLC]+)?(_\d+)?_*$", "", url.split("/")[2])


def enrich_descriptions(channels, state, now, note):
    cache = state.setdefault("details", {})
    for k in [k for k, v in cache.items() if now - v[2] > DETAIL_CACHE_DAYS * 86400]:
        del cache[k]

    def apply(p, hit):
        text, cat, _ = hit
        if text:
            p[4] = one_desc(text, p[4])
        if cat and not p[5]:
            p[5] = cat
        p[6] = ""

    want = []
    for c in channels:
        for p in state["channels"].get(c["id"], {}).get("musortv", {}).get("progs", []):
            if len(p) > 6 and p[6]:
                if p[6] in cache:
                    apply(p, cache[p[6]])
                elif now - 3 * 3600 < p[0] < now + DAYS * 86400:
                    want.append(p)
    # ha egy cím adatlapja már kétszer üres volt (pl. Teleshop, Képújság), nem kérdezzük tovább
    empty, filled = {}, set()
    for url, v in cache.items():
        if v[0]:
            filled.add(title_key(url))
        else:
            empty[title_key(url)] = empty.get(title_key(url), 0) + 1

    def hopeless(p):
        k = title_key(p[6])
        return k not in filled and empty.get(k, 0) >= 2

    fav_urls, prio_urls = set(), set()
    for c in channels:
        if c["id"] in FAVORITES:
            urls = {p[6] for p in state["channels"].get(c["id"], {}).get("musortv", {}).get("progs", []) if len(p) > 6 and p[6]}
            fav_urls |= urls
            if c["id"] in PRIO1:
                prio_urls |= urls
    want = [p for p in want if not hopeless(p)]
    # prio 1, aztán a többi saját csatorna, ezen belül filmek, sorozatok előre
    want.sort(key=lambda p: (p[6] not in prio_urls, p[6] not in fav_urls, not FILM_RE.search(p[4]), p[0]))
    done = fails = in_row = 0
    for p in want:
        if done >= MAX_DETAIL_PER_RUN or in_row >= MAX_FAILS_IN_ROW:
            break
        if p[6] in cache:  # ugyanaz az adatlap többször is szerepelhet
            apply(p, cache[p[6]])
            continue
        if hopeless(p):
            continue
        try:
            text, cat = fetch_musortv_detail(p[6])
            cache[p[6]] = [text, cat, now]
            if text:
                filled.add(title_key(p[6]))
            else:
                empty[title_key(p[6])] = empty.get(title_key(p[6]), 0) + 1
            apply(p, cache[p[6]])
            done += 1
            in_row = 0
        except RateLimited as e:
            note(f"musor.tv leírások: {e}")
            break
        except Exception:  # noqa: BLE001
            fails += 1
            in_row += 1
    left = sum(1 for p in want if p[6] and p[6] not in cache and not hopeless(p))
    state["details_left"] = left
    note(f"musor.tv leírások: {done} adatlap letöltve, {fails} hiba, még hátra: {left}")


def fetch_each(todo, src, fn, state, now, note):
    """Csatornánkénti lekérés; ha a forrás sorozatban hibázik, a futás hátralevő részében kihagyja."""
    ok = fail = in_row = 0
    for c in todo:
        if in_row >= MAX_FAILS_IN_ROW:
            note(f"{SOURCE_NAMES[src]} most nem elérhető ({in_row} hiba sorban) -> a többit a következő futásban próbálja")
            break
        sl = slot(state, c["id"], src)
        try:
            progs = fn(c[src], now)
            if not progs:
                raise RuntimeError("üres oldal / nincs műsor")
            old = max(sl.get("progs") or [[0, 0, ""]], key=lambda p: p[1])
            store(sl, progs, now)
            new = max(progs, key=lambda p: p[1])
            state.setdefault("_round", []).append([c["id"], c["name"], old[1], old[2], new[1], new[2]])
            ok += 1
            in_row = 0
        except RateLimited as e:
            note(f"{SOURCE_NAMES[src]}: {e} -> a többit a következő futásban")
            break
        except Exception as e:  # noqa: BLE001
            store(sl, None, now, str(e))
            fail += 1
            in_row += 1
    return ok, fail


# ----------------------------------------------------------------- csatornalista automatikus frissítése (naponta)
LIST_CHECK_H = 24           # ennyi óránként nézi meg a forrásoldalak csatornalistáját
MAX_AUTO_NEW = 15           # ennél több új csatorna egyszerre gyanús -> csak jelez, nem vesz fel
HEALTHY_RATIO = 0.8         # a mi csatornáink legalább ennyi része legyen meg a listában, különben az oldal hibás
ADULT_RE = re.compile(r"xxx|adult|erot|brazzers|hustler|playboy|private|redlight|dorcel|penthouse|vivid|blue ?hustler|eroxx", re.I)
RADIO_RE = re.compile(r"r[aá]di[oó]", re.I)


ALIAS_DAYS = 30             # átnevezés után a régi azonosító ennyi napig még működik


def apply_auto(base, auto, now=None):
    """channels.json + az automatikus változások (átnevezés, új azonosító, új cím, új csatorna).
    c["base"] = az eredeti (belső) kulcs, c["id"] = az aktuális XMLTV azonosító, c["aliases"] = régi azonosítók."""
    now = now or int(time.time())
    out = [dict(c, base=c["id"]) for c in base]
    ids = {c["id"] for c in out}
    out += [dict(c, base=c["id"]) for c in auto.get("added", []) if c["id"] not in ids]
    for c in out:
        for src, new_id in (auto.get("remap", {}).get(c["base"]) or {}).items():
            c[src] = new_id
        if c["base"] in auto.get("rename", {}):
            c["name"] = auto["rename"][c["base"]]
        r = auto.get("reid", {}).get(c["base"])
        if r:
            c["id"] = r["id"]
            c["aliases"] = [a for a in r.get("old", []) if a["until"] > now]
    return sorted(out, key=lambda c: c["name"].lower())


CHANGES_KEEP_DAYS = 30      # ennyi napig mutatja az info oldal a csatorna-változásokat


def log_change(state, now, kind, text):
    """Csatorna-változás feljegyzése az info oldalhoz (pl. átnevezés, új, eltűnt)."""
    ch = [x for x in state.get("changes", []) if now - x["t"] < CHANGES_KEEP_DAYS * 86400]
    ch.insert(0, {"t": now, "k": kind, "x": text})
    state["changes"] = ch[:40]


def load_skipped():
    """A felhasználó által kivett csatornák (data/kihagyott.json) - ezeket az automatikus lista nem veszi vissza."""
    try:
        return json.loads((ROOT / "data" / "kihagyott.json").read_text(encoding="utf-8"))["csatornak"]
    except Exception:  # noqa: BLE001
        return []


def auto_update_channels(base, state, now, note, force=False):
    """Naponta: a musor.tv csatornalistáját összeveti a miénkkel, és biztonságos esetben automatikusan javít."""
    last = state.get("list_check") or {}
    if not force and now - last.get("time", 0) < LIST_CHECK_H * 3600:
        return
    if not robots_allowed("musor.tv", "/"):
        note("csatornalista-ellenőrzés kihagyva: a musor.tv házirendje tiltja a főoldalt")
        return
    try:
        from tools import build_channel_map as bm
        from tools.finalize_channels import EXCLUDE, SUFFIX, slug
    except Exception as e:  # noqa: BLE001
        note(f"csatornalista-ellenőrzés nem indítható: {e}")
        return
    live = {}
    for src, fn in (("musortv", bm.musortv),):
        try:
            live[src] = {k: html.unescape(v) for k, v in fn().items()}
        except Exception as e:  # noqa: BLE001
            note(f"csatornalista-ellenőrzés: {SOURCE_NAMES[src]} nem elérhető ({e})")
            state["_lc_fail"] = True
            if "403" in str(e) or "429" in str(e):
                _refused.add("musor.tv")
    auto = state.setdefault("auto", {"remap": {}, "rename": {}, "added": []})
    auto.setdefault("reid", {})
    channels = apply_auto(base, auto, now)
    abbr = {"musortv": "M"}
    res = {"time": now, "renamed": [], "reid": [], "moved": [], "added": [], "missing": [], "skipped": []}

    def changed_slot(ch_id, src):
        sl = state["channels"].get(ch_id, {}).get(src)
        if sl:
            sl.update(fetched=0, tried=0, error="", progs=[])

    healthy = {}
    for src, lst in live.items():
        ours = [c[src] for c in channels if c.get(src)]
        ratio = sum(1 for x in ours if x in lst) / max(1, len(ours))
        healthy[src] = ratio >= HEALTHY_RATIO
        if not healthy[src]:
            res["skipped"].append(f"{SOURCE_NAMES[src]}: a lista hiányos ({ratio:.0%}), ebből most nem módosít")

    seen = auto.setdefault("seen", {})          # forrásonként a legutóbb látott csatornanevek

    # 1) átnevezés: ugyanazon a címen a musor.tv más nevet mutat, mint legutóbb
    pending = {}
    if healthy.get("musortv"):
        for c in channels:
            before, nn = seen.get("musortv", {}).get(c["musortv"]), live["musortv"].get(c["musortv"])
            if before and nn and nn != before and nn != c["name"]:
                pending[c["base"]] = nn
        if len(pending) > MAX_AUTO_NEW:     # tömeges változás = inkább az oldal alakult át -> semmit nem nevezünk át
            res["skipped"].append(f"{len(pending)} átnevezés egyszerre - gyanús, nem módosítottam")
            pending = {}

    # 2) új cím keresése minden forrásban (a régi ÉS a függő új néven is)
    for src in live:
        lst = live[src]
        if not healthy[src]:
            continue
        used = {c[src] for c in channels if c.get(src)}
        free = {cid: n for cid, n in lst.items() if cid not in used}
        for c in channels:
            if c.get(src) and c[src] not in lst:
                names = {bm.norm(c["name"])} | ({bm.norm(pending[c["base"]])} if c["base"] in pending else set())
                cands = [cid for cid, n in free.items() if bm.norm(n) in names]
                if len(cands) == 1:
                    res["moved"].append(f"{c['name']}: {SOURCE_NAMES[src]} {c[src]} -> {cands[0]}")
                    auto["remap"].setdefault(c["base"], {})[src] = cands[0]
                    c[src] = cands[0]
                    free.pop(cands[0])
                    changed_slot(c["id"], src)
                else:
                    res["missing"].append(f"{c['name']} ({SOURCE_NAMES[src]}: {c[src]})")

    # 3) az átnevezések érvényesítése
    for c in channels:
        new_name = pending.get(c["base"])
        if not new_name:
            continue
        old_name = c["name"]
        res["renamed"].append(f"{old_name} -> {new_name}")
        auto["rename"][c["base"]] = new_name
        c["name"] = new_name
        # az azonosító is kövesse az új nevet
        new_id = slug(new_name) + SUFFIX
        if new_id != c["id"]:
            taken = {x["id"].lower() for x in channels} | {a["id"].lower() for x in channels for a in x.get("aliases", [])}
            while new_id.lower() in taken:
                new_id = new_id[:-len(SUFFIX)] + "2" + SUFFIX
            r = auto["reid"].setdefault(c["base"], {"id": c["id"], "old": []})
            r["old"] = [a for a in r["old"] if a["id"] != new_id]
            r["old"].append({"id": c["id"], "name": old_name, "until": now + ALIAS_DAYS * 86400})
            r["id"] = new_id
            if c["id"] in state["channels"]:
                state["channels"][new_id] = state["channels"].pop(c["id"])
            res["reid"].append(f"{c['id']} -> {new_id} (a régi {ALIAS_DAYS} napig még működik)")
            c["aliases"] = r["old"]
            c["id"] = new_id

    for src, lst in live.items():
        if healthy.get(src):
            seen[src] = dict(lst)

    # új csatornák
    new_rows = {}
    for src in SOURCES:
        if src not in live or not healthy[src]:
            continue
        used = {c[src] for c in channels if c.get(src)} | {c.get(src) for c in load_skipped()}
        for cid, name in live[src].items():
            if cid in used or f"{abbr[src]}:{cid}" in EXCLUDE or ADULT_RE.search(name) or RADIO_RE.search(name):
                continue
            key = bm.norm(name)
            if any(bm.norm(c["name"]) == key for c in channels):
                continue  # már megvan más néven/forrásban
            row = new_rows.setdefault(key, {"name": name, "musortv": None})
            row[src] = cid
    # új csatornát NEM veszünk fel magától: csak jelezzük az info oldalon, a felhasználó dönt
    if len(new_rows) > MAX_AUTO_NEW:
        res["skipped"].append(f"{len(new_rows)} új csatorna egyszerre - gyanús (lehet, hogy az oldal alakult át)")
    else:
        waiting = auto.setdefault("new", {})
        for key in [k for k in waiting if k not in new_rows]:
            log_change(state, now, "gone", f"Az új csatorna eltűnt a musor.tv-ről: {waiting.pop(key)['name']}")
        for key, row in new_rows.items():
            if key not in waiting:
                waiting[key] = {**row, "first": now}
                log_change(state, now, "new", f"Új csatorna jelent meg: {row['name']}")
                res["added"].append(row["name"])

    if live:
        for t in res["renamed"]:
            log_change(state, now, "rename", f"Átnevezték: {t.replace(' -> ', ' → ')} (az EPG magától átállt)")
        for t in res["moved"]:
            log_change(state, now, "move", f"Új címre került a musor.tv-n: {t.split(':')[0]} (az EPG magától átállt)")
        before = set(last.get("missing", []))
        for t in res["missing"]:
            if t not in before:
                log_change(state, now, "missing", f"Eltűnt a musor.tv-ről: {t.split(' (')[0]}")
        state["list_check"] = res
        note("csatornalista: átnevezve {}, új cím {}, új csatorna {}, hiányzik {}".format(
            len(res["renamed"]), len(res["moved"]), len(res["added"]), len(res["missing"])))


# ----------------------------------------------------------------- egyszerű magyar összefoglaló (info.html)
_NAPOK = ["hétfő", "kedd", "szerda", "csütörtök", "péntek", "szombat", "vasárnap"]
_NAP_R = ["h", "k", "sze", "cs", "p", "szo", "v"]


def _bp(ts):
    return datetime.fromtimestamp(ts + bp_offset(ts) * 3600, timezone.utc)


def _mikor(ts, now):
    """'ma 08:12', 'tegnap 21:40', 'dec. 20. 13:05'."""
    if not ts:
        return "még soha"
    d, n = _bp(ts), _bp(now)
    diff = (n.date() - d.date()).days
    nap = "ma" if diff == 0 else "tegnap" if diff == 1 else f"{d.month:02d}.{d.day:02d}."
    return f"{nap} {d:%H:%M}"


def _eddig(ts):
    d = _bp(ts)
    return f"{d.month:02d}.{d.day:02d}. ({_NAP_R[d.weekday()]}) {d:%H:%M}"


def _hiba_magyarul(err):
    """A kör hibájának egyszerű magyar magyarázata az oldalra."""
    e = (err or "").lower()
    if "timed out" in e or "timeout" in e:
        why = "a musor.tv nem válaszolt időben (lassú vagy túlterhelt volt)"
    elif "403" in e or "429" in e:
        why = "a musor.tv most nem engedett be"
    elif "üres oldal" in e:
        why = "a musor.tv üres oldalt adott"
    else:
        why = "a musor.tv most nem volt elérhető"
    return (f"Ebben a körben {why}. Ez nem a rendszer hibája: a rendszer kíméletből abbahagyta, "
            "és a következő kör (kb. 3 óra múlva) magától újra próbálja. A műsor addig is megvan. "
            "Ha egy napnál tovább tart, e-mailt kapsz.")


def _next_round(state, now):
    """Mikor kérdezi legközelebb a musor.tv-t: a pihenő után a következő ütemezett futás (:07 / :37)."""
    t = max(now, state.get("last_musor", 0) + MIN_GAP_MIN * 60, state.get("pause_until", 0))
    d = _bp(t)
    m = next((x for x in (7, 37) if x >= d.minute + (1 if d.second else 0)), None)
    d = d.replace(minute=m, second=0, microsecond=0) if m is not None else (d.replace(minute=7, second=0, microsecond=0) + timedelta(hours=1))
    return int(d.timestamp()) - bp_offset(t) * 3600


def _round_at(due, first):
    """Az első (kb. 3 óránkénti) kör, ami már a csatorna esedékessége után van."""
    return first if due <= first else first + -(-(due - first) // 10800) * 10800


def _kb(ts, now):
    """kb. ma 17:37 / kb. holnap 01:07 / kb. 12.29. 03:07"""
    d, n = _bp(ts), _bp(now)
    day = "ma" if d.date() == n.date() else "holnap" if (d.date() - n.date()).days == 1 else f"{d:%m.%d.}"
    return f"kb. {day} {d:%H:%M}"


def make_html(channels, chosen, state, now, alerts):
    """Áttekinthető állapotoldal: zöld/piros lámpa + a saját csatornák listában, logóval."""
    from html import escape as E
    try:
        logos = json.loads((ROOT / "data" / "logos.json").read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001
        logos = {}
    horizon = now + DAYS * 86400
    try:
        page = set(json.loads((ROOT / "data" / "kedvencek.json").read_text(encoding="utf-8")).get("oldalon", []))
    except Exception:  # noqa: BLE001
        page = set()
    show = (lambda c: c["id"] in page) if page else (lambda c: not FAVORITES or c["id"] in FAVORITES)
    own = sorted([c for c in channels if show(c)], key=lambda c: c["name"].lower())
    cards, bad, data, names = [], 0, {}, {}
    next_round = _next_round(state, now)
    for n, c in enumerate(own, 1):
        sl = state["channels"].get(c["id"], {}).get(chosen.get(c["id"]) or "musortv", {})
        progs = sorted((p for p in sl.get("progs", []) if p[0] < horizon), key=lambda p: p[0])
        cur = next((p for p in progs if p[0] <= now < p[1]), None)
        ahead_h = (max(p[1] for p in progs) - now) / 3600 if progs else 0
        cls = "ok" if ahead_h >= 48 else "warn" if ahead_h >= MIN_AHEAD_H else "bad"
        bad += cls == "bad"
        last = max(progs, key=lambda p: p[1]) if progs else None
        eddig = (f"{_eddig(last[1])}-ig<div class='lt'>{E(html.unescape(last[2]))}</div>") if last else "nincs műsor"
        logo = f'<img src="{E(logos[c["id"]])}" alt="">' if logos.get(c["id"]) else ""
        most = (f"<span class='tm'>{_bp(cur[0]):%H:%M}–{_bp(cur[1]):%H:%M}</span> {E(html.unescape(cur[2]))}") if cur else ""
        gyak = {24: "naponta", 48: "2 naponta", 72: "3 naponta"}.get(refresh_h(c["id"]), "")
        if c["id"] in PRIO1:
            gyak = "⭐ prio 1 · " + gyak
        due = _round_at(sl.get("fetched", 0) + refresh_h(c["id"]) * 3600, next_round)
        gyak += f"<br>következő: {_kb(due, now)}"
        # a lapozható műsorhoz: nap, kezdés, vége, cím, leírás (a már kész adatból, nem a musor.tv-ről)
        names[str(n)] = c["name"]
        data[str(n)] = [[f"{_bp(p[0]):%Y-%m-%d}", f"{_bp(p[0]):%H:%M}", f"{_bp(p[1]):%H:%M}", html.unescape(p[2]),
                         html.unescape(p[4])[:400], int(p[0] <= now < p[1])] for p in progs if p[1] > now - 6 * 3600]
        cards.append(f'<tr class="{cls} ch" data-n="{n}" data-end="{last[1] if last else 0}" title="Kattints a műsorért"><td class="dot"></td><td class="no">{n}.</td><td class="logo">{logo}</td><td class="nm">{E(c["name"])}</td>'
                     f'<td class="now">{most}</td><td class="till">{eddig}</td>'
                     f'<td class="upd">{_mikor(sl.get("fetched", 0), now)}<div class="lt">{gyak}</div></td></tr>')
    good = not alerts
    hist_html = []
    for i, h in enumerate(state.get("history", [])):
        items = h.get("items", [])
        fwd = sum(1 for it in items if it[4] >= it[2])
        okk = "✅" if items and fwd == len(items) and not h.get("fail") else "⚠️"
        rows = "".join(
            f"<tr><td class='nm'>{E(it[1])}</td><td>{(_eddig(it[2]) + '-ig') if it[2] else '-'}"
            f"<div class='lt'>{E(html.unescape(it[3]))}</div></td><td class='arr'>→</td>"
            f"<td><b>{_eddig(it[4])}-ig</b><div class='lt'>{E(html.unescape(it[5]))}</div></td></tr>"
            for it in sorted(items, key=lambda x: x[1].lower()))
        hist_html.append(
            f"<details class='hist'><summary>{okk} <b>{'Legutóbbi' if i == 0 else 'Előző'} frissítés: {_mikor(h['t'], now)}</b>"
            f" – {len(items)} csatorna, ebből {fwd} vitte tovább a műsort"
            + (f", {h['fail']} hiba" if h.get("fail") else "") + " <span class='lt'>(kattints a részletekért)</span></summary>"
            + (f"<p class='al' style='color:#e3b341;text-align:left'>{_hiba_magyarul(h.get('err', ''))}</p>" if h.get("fail") else "")
            + f"<table><tr><th>Csatorna</th><th>Előtte</th><th></th><th>Most</th></tr>{rows}</table></details>")
    # csatorna-változások (naponta nézi a musor.tv csatornalistáját)
    ico = {"new": "🆕", "rename": "🔄", "move": "🔄", "missing": "❌", "gone": "➖"}
    recent = [x for x in state.get("changes", []) if now - x["t"] < CHANGES_KEEP_DAYS * 86400]
    waiting = list((state.get("auto") or {}).get("new", {}).values())
    checked = (state.get("list_check") or {}).get("time", 0)
    chk = f"utoljára ellenőrizve: {_mikor(checked, now)}" if checked else "még nem volt ellenőrzés"
    if recent or waiting:
        li = "".join(f"<li>🆕 <b>{E(w['name'])}</b> – új csatorna, még nincs az EPG-ben. Kell? Szólj Claude-nak.</li>" for w in waiting)
        li += "".join(f"<li>{ico.get(x['k'], '•')} {_mikor(x['t'], now)}: {E(x['x'])}</li>" for x in recent)
        changes_html = (f"<details class='hist chg' open><summary>📢 <b>Csatorna-változások</b> "
                        f"<span class='lt'>({chk}; az elmúlt {CHANGES_KEEP_DAYS} nap)</span></summary><ul>{li}</ul></details>")
    else:
        changes_html = (f"<details class='hist'><summary>📢 <b>Csatorna-változások: nincs</b> <span class='lt'>({chk})</span></summary>"
                        "<p class='lt' style='white-space:normal;max-width:none'>A rendszer naponta megnézi a musor.tv csatornalistáját. "
                        "Ha egy csatornát átneveznek, új jelenik meg vagy eltűnik, itt sárgán megjelenik.</p></details>")
    ct = state.get("contact") or {}
    if ct:
        last_c = (f"✅ {_mikor(ct['t'], now)} – rendben válaszolt" if ct.get("ok") else
                  f"⚠️ {_mikor(ct['t'], now)} – nem engedett be (403), ezért 12 órát pihenünk – a műsor addig is megvan" if ct.get("refused") else
                  f"⚠️ {_mikor(ct['t'], now)} – nem válaszolt időben (nem a mi hibánk, a következő kör újra próbálja)")
    else:
        last_c = "még nincs adat"
    soon = sorted((_round_at(state["channels"].get(c["id"], {}).get("musortv", {}).get("fetched", 0)
                             + refresh_h(c["id"]) * 3600, next_round), c["name"]) for c in own)
    groups = {}
    for t, nm in soon:
        k = _kb(t, now)
        if len(groups) < 4 or k in groups:
            groups.setdefault(k, []).append(nm)
    plan = "".join(f"<li><b>{k}</b>: {len(v)} csatorna – {E(', '.join(v[:12]))}{' …' if len(v) > 12 else ''}</li>" for k, v in groups.items())
    nxt_txt = _kb(next_round, now) if MUSOR_ON else "kikapcsolva ⏸️"
    sched_html = (f"<details class='hist'><summary>🕒 <b>Frissítési rend – következő kör: {nxt_txt}</b> "
                  "<span class='lt'>(kattints)</span></summary><ul class='sch'>"
                  f"<li><b>Utolsó kapcsolat a musor.tv-vel:</b> {last_c}</li>"
                  f"<li><b>Következő kör:</b> {_kb(next_round, now)} (a musor.tv-t legfeljebb kb. 3 óránként kérdezzük; a GitHub néha 10–30 percet késik)</li>"
                  "<li><b>Gyakoriság:</b> ⭐ prio 1 naponta · a többi saját csatornád 2 naponta · extra csatornák 3 naponta · "
                  "csatornalista-ellenőrzés naponta</li>"
                  f"<li><b>Mikor jön új műsor a listád csatornáira:</b><ul>{plan}</ul></li>"
                  "<li><b>A tévén</b> (TiviMate) az IPTVEditor napi egyszeri letöltése után látszik.</li></ul></details>")
    g = _bp(now)
    banner = ("<div class='banner ok'>✅ MŰKÖDIK</div>" if good else
              "<div class='banner bad'>❌ GOND VAN – szólj Claude-nak</div>"
              + "".join(f"<p class='al'>{E(a)}</p>" for a in alerts))
    if not MUSOR_ON:
        banner = ("<div class='banner' style='background:#5a4a12'>⏸️ SZÜNETEL</div>"
                  "<p class='al' style='color:#e3b341'>A musor.tv-t most egyáltalán nem kérdezzük (a kérésedre leállítva). "
                  "A meglévő műsor megy, amíg tart. Visszakapcsolni Claude tudja.</p>")
    elif good and bad:
        banner += (f"<p class='al' style='color:#e3b341'>{bad} csatornán most kevés a műsor - valószínűleg a musor.tv-n "
                   "sincs még több; a rendszer magától újra megnézi. Ha napokig így marad, szólj.</p>")
    days = []
    for i in range(DAYS + 1):
        d = _bp(now + i * 86400)
        lab = "Ma" if i == 0 else "Holnap" if i == 1 else f"{d.month:02d}.{d.day:02d}. ({_NAP_R[d.weekday()]})"
        days.append([f"{d:%Y-%m-%d}", lab])
    js_data = json.dumps({"d": data, "days": days, "n": names}, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return f"""<!doctype html><html lang="hu"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta name="robots" content="noindex">
<title>EPG állapot</title><style>
body{{background:#14161a;color:#e8e8e8;font-family:Segoe UI,Arial,sans-serif;margin:0;padding:20px}}
.banner{{font-size:38px;font-weight:700;text-align:center;padding:18px;border-radius:14px;margin:0 auto 6px;max-width:700px}}
.banner.ok{{background:#1f5f2f}} .banner.bad{{background:#7a1f1f}} .al{{text-align:center;color:#ffb4b4}}
.sub{{text-align:center;color:#aaa;margin:6px 0 22px}}
table{{border-collapse:collapse;margin:0 auto;width:100%;max-width:1100px}}
.srch{{max-width:1100px;margin:0 auto 14px}} #q{{width:100%;box-sizing:border-box;font-size:17px;padding:10px 14px;border-radius:10px;border:1px solid #3a3f48;background:#1e2127;color:#eee}}
.srch label{{font-size:13px;color:#999;display:inline-block;margin:6px 4px}} #qr .r{{padding:6px 10px;border-bottom:1px solid #262a31;cursor:pointer}} #qr .r:hover{{background:#232833}}
#qr .d{{color:#7cc4ff;font-weight:600;display:inline-block;width:150px}} #qr .c{{color:#bbb;display:inline-block;width:190px}} #qr .cur{{background:#1d3a24}} #qr .info{{color:#999;padding:6px 10px}}
#srt{{cursor:pointer;color:#7cc4ff;white-space:nowrap}} th{{text-align:left;color:#999;font-weight:600;font-size:13px;padding:6px 8px;border-bottom:1px solid #333}}
td{{padding:6px 8px;border-bottom:1px solid #24272d;vertical-align:middle}}
tr:hover td{{background:#1c1f25}}
.dot{{width:6px;padding:0}} tr.ok .dot{{background:#2ea043}} tr.warn .dot{{background:#d29922}} tr.bad .dot{{background:#f85149}}
tr.bad td{{background:#2a1c1e}}
.logo{{width:90px;text-align:center}} .logo img{{max-height:30px;max-width:80px;vertical-align:middle}}
.nm{{font-weight:700;white-space:nowrap}} .till{{white-space:nowrap;font-weight:600}}
.now{{color:#bbb;font-size:14px;max-width:360px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}}
.upd{{font-size:13px;color:#888;white-space:nowrap}} .no{{color:#888;text-align:right;width:28px}}
.lt{{font-size:12px;color:#999;font-weight:400;max-width:260px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}}
.tm{{color:#7cc4ff;font-weight:600}}
tr.ch{{cursor:pointer}} tr.open td{{background:#232833}}
.pg td{{background:#181b21!important;padding:10px 16px}}
.tabs button{{background:#2a2f38;color:#ddd;border:0;border-radius:8px;padding:6px 12px;margin:0 6px 8px 0;cursor:pointer;font-size:14px}}
.tabs button.on{{background:#2f6feb;color:#fff}}
.pl div.it{{padding:5px 0;border-bottom:1px solid #262a31}} .pl .t{{color:#7cc4ff;font-weight:600;display:inline-block;width:105px}}
.pl .ti{{font-weight:600}} .pl .ds{{color:#aaa;font-size:13px;margin:2px 0 0 105px}} .pl .cur{{background:#1d3a24;border-radius:6px}}
.pl .end{{color:#e3b341;margin-top:8px}}
.hist{{max-width:1100px;margin:8px auto;background:#1e2127;border-radius:10px;padding:10px 14px}}
.chg{{background:#3a3214;border:1px solid #8a7420}} .chg ul{{margin:8px 0 2px;padding-left:20px;line-height:1.6}}
.sch{{margin:8px 0 2px;padding-left:20px;line-height:1.6}} .sch ul{{padding-left:18px}}
.hist summary{{cursor:pointer;font-size:16px}} .guide ul{{margin:8px 0 2px;padding-left:20px;line-height:1.55}} .hist table{{margin-top:8px}} .arr{{color:#7cc4ff;font-size:18px}} .leg{{text-align:center;color:#999;font-size:13px;margin-top:22px}}
</style></head><body>
{banner}
<details class="hist guide"><summary>❓ <b>Mit látok itt? – rövid útmutató</b> <span class='lt'>(kattints)</span></summary>
<ul>
<li><b>✅ MŰKÖDIK</b> fent: minden rendben, a rendszer magától fut. Ha helyette <b>❌ GOND VAN</b> áll, szólj Claude-nak (e-mailt is kapsz).</li>
<li><b>Az oldal óránként frissül magától.</b> Bármikor megnyitod, mindig a legújabbat látod.</li>
<li><b>Legutóbbi / Előző frissítés:</b> ekkor hozott új műsort a rendszer. Rákattintva látod csatornánként: <i>előtte meddig volt → most meddig van</i>. Ha a „most” későbbi, a frissítés rendben továbbvitte a műsort.</li>
<li><b>A lista:</b> a te csatornáid. <b>Műsor eddig</b> = meddig van adat (alatta az utolsó műsor címe). <b>Most megy</b> = mettől meddig, mi. <b>Frissült</b> = mikor jött utoljára új műsor erre a csatornára, és milyen gyakran (naponta / 2 naponta). A ⭐ prio 1 csatornák mindig elsőként frissülnek, leírással együtt.</li>
<li><b>Színes csík bal oldalt:</b> 🟩 rendben: legalább 2 napnyi műsor előre (általában 3–4 nap) · 🟨 kevesebb – ritka, többnyire a musor.tv-n sincs még több · 🟥 12 óránál kevesebb – a rendszer magától újra lekéri.</li>
<li><b>🔎 Keresés:</b> írj be egy címet (pl. egy filmet), és megmutatja, melyik csatornádon, mikor megy – ameddig EPG van (kb. 4 nap). Ékezet nélkül is megtalálja. Találatra kattintva megnyílik az a nap a csatornánál.</li>
<li><b>Rendezés:</b> a „Műsor eddig” fejlécre kattintva: eredeti sorrend → legkevesebb műsor elöl → legtöbb műsor elöl.</li>
<li><b>Kattints egy csatornára:</b> lenyílik a teljes műsora. Fent a gombokkal (Ma, Holnap, …) lapozol a napok között. Ami most megy, zölddel ki van emelve. Újra kattintva becsukódik.</li>
<li><b>📢 Csatorna-változások:</b> ha a musor.tv-n egy csatornát átneveznek, új jön vagy eltűnik, itt sárgán megjelenik. Átnevezésnél az EPG magától átáll. Új csatorna csak akkor kerül be, ha szólsz.</li>
<li><b>A tévén</b> (TiviMate) pár órával régebbi állapot is lehet, mert az IPTVEditor naponta egyszer tölti le az EPG-t. Ez normális.</li>
<li>Ez az oldal <b>csak a te GitHubodról</b> jön, a musor.tv-t nem terheli, akárhányszor nyitod meg.</li>
</ul></details>
{sched_html}
{changes_html}
{''.join(hist_html)}
<div class="sub">Utoljára frissült: {g:%Y.%m.%d.} ({_NAPOK[g.weekday()]}) {g:%H:%M} · a te csatornáid: {len(own)} db</div>
<div class="srch"><input id="q" type="search" placeholder="🔎 Keresés a műsorban, pl. Halálos iramban" autocomplete="off">
<label><input id="qd" type="checkbox"> a leírásban is</label><div id="qr"></div></div>
<table><tr><th></th><th>#</th><th></th><th>Csatorna</th><th>Most megy</th><th id="srt" title="Kattints: eredeti sorrend / legkevesebb elöl / legtöbb elöl">Műsor eddig <span id="srtl">⇅</span></th><th>Frissült</th></tr>{''.join(cards)}</table>
<div class="leg">🟩 rendben: legalább 2 napnyi műsor előre (általában 3–4 nap) · 🟨 kevesebb: ritka, többnyire a musor.tv-n sincs még több ·
🟥 12 óránál kevesebb: a rendszer magától újra lekéri<br>
Kattints egy csatornára: lenyílik a teljes műsora napokra bontva (a legfrissebb EPG-ből).<br>
Az IPTVEditor naponta egyszer tölti le az EPG-t, ezért a tévén pár óra késés lehet.</div>
<script>
const D={js_data};
function esc(s){{return s.replace(/[&<>"]/g,c=>({{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}}[c]));}}
function show(n,day,box){{
  const L=(D.d[n]||[]).filter(p=>p[0]===day);
  let h='<div class="tabs">'+D.days.map(d=>'<button class="'+(d[0]===day?'on':'')+'" data-day="'+d[0]+'">'+d[1]+'</button>').join('')+'</div><div class="pl">';
  h+=L.length?L.map(p=>'<div class="it'+(p[5]?' cur':'')+'"><span class="t">'+p[1]+'–'+p[2]+'</span><span class="ti">'+esc(p[3])+'</span>'+(p[4]?'<div class="ds">'+esc(p[4])+'</div>':'')+'</div>').join(''):'<div class="end">Erre a napra még nincs műsor az EPG-ben.</div>';
  const all=D.d[n]||[]; if(all.length&&L.length&&all[all.length-1]===L[L.length-1]) h+='<div class="end">▲ Eddig tart az EPG ennél a csatornánál.</div>';
  box.innerHTML=h+'</div>';
  box.querySelectorAll('button').forEach(b=>b.onclick=e=>{{e.stopPropagation();show(n,b.dataset.day,box);}});
}}
const nz=t=>t.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const dl={{}};D.days.forEach(d=>dl[d[0]]=d[1]);
const q=document.getElementById('q'),qd=document.getElementById('qd'),qr=document.getElementById('qr');
function search(){{
  const w=nz(q.value.trim());if(w.length<2){{qr.innerHTML='';return;}}
  const res=[];
  for(const n in D.d) for(const p of D.d[n]) if(nz(p[3]).includes(w)||(qd.checked&&nz(p[4]).includes(w))) res.push([p[0]+p[1],n,p]);
  res.sort((a,b)=>a[0]<b[0]?-1:1);
  qr.innerHTML=res.length?res.slice(0,150).map(r=>'<div class="r'+(r[2][5]?' cur':'')+'" data-n="'+r[1]+'" data-day="'+r[2][0]+'"><span class="d">'+(dl[r[2][0]]||r[2][0])+' '+r[2][1]+'–'+r[2][2]+'</span><span class="c">'+esc(D.n[r[1]])+'</span><b>'+esc(r[2][3])+'</b>'+(r[2][5]?' <i>(most megy)</i>':'')+'</div>').join('')+(res.length>150?'<div class="info">… és még '+(res.length-150)+' találat</div>':'')
    :'<div class="info">Nincs találat az EPG-ben (a te csatornáidon, kb. 4 napra előre).</div>';
  qr.querySelectorAll('.r').forEach(el=>el.onclick=()=>{{
    const tr=document.querySelector('tr.ch[data-n="'+el.dataset.n+'"]');
    let nx=tr.nextElementSibling; if(!(nx&&nx.classList.contains('pg'))){{tr.click();nx=tr.nextElementSibling;}}
    show(el.dataset.n,el.dataset.day,nx.firstChild);tr.scrollIntoView({{behavior:'smooth',block:'start'}});
  }});
}}
q.oninput=search;qd.onchange=search;
let mode=0;const tb=document.querySelector('tr.ch').parentNode;const orig=[...document.querySelectorAll('tr.ch')];
const th=document.getElementById('srt');
th.onclick=()=>{{
  mode=(mode+1)%3;
  document.querySelectorAll('tr.pg').forEach(r=>r.remove());document.querySelectorAll('tr.open').forEach(r=>r.classList.remove('open'));
  const rows=[...orig];
  if(mode===1) rows.sort((a,b)=>a.dataset.end-b.dataset.end);
  if(mode===2) rows.sort((a,b)=>b.dataset.end-a.dataset.end);
  rows.forEach(r=>tb.appendChild(r));
  document.getElementById('srtl').textContent=['⇅','▲ legkevesebb elöl','▼ legtöbb elöl'][mode];
}};
document.querySelectorAll('tr.ch').forEach(tr=>tr.onclick=()=>{{
  const nx=tr.nextElementSibling;
  if(nx&&nx.classList.contains('pg')){{nx.remove();tr.classList.remove('open');return;}}
  const r=document.createElement('tr');r.className='pg';const td=document.createElement('td');td.colSpan=7;r.appendChild(td);
  tr.after(r);tr.classList.add('open');show(tr.dataset.n,D.days[0][0],td);
}});
</script>
</body></html>
"""


# ----------------------------------------------------------------- kimenet
def write_outputs(out_dir, channels, chosen, state, now, log):
    out_dir.mkdir(parents=True, exist_ok=True)
    horizon = now + DAYS * 86400
    buf = io.StringIO()
    buf.write('<?xml version="1.0" encoding="UTF-8"?>\n<!DOCTYPE tv SYSTEM "xmltv.dtd">\n')
    buf.write(f'<tv generator-info-name="hun-epg" date="{xmltv_time(now)}">\n')
    def xml_ids(c):
        """Az aktuális azonosító + átnevezés után a régi(ek), átmenetileg."""
        return [(c["id"], c["name"])] + [(a["id"], a["name"] + " (régi)") for a in c.get("aliases", [])]

    try:  # saját, átlátszó logók (data/logos.json) - ha hiányzik vagy hibás, logó nélkül megy tovább
        logos = json.loads((ROOT / "data" / "logos.json").read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001
        logos = {}
    for c in channels:
        if not chosen.get(c["id"]):
            continue  # egyik forrásban sincs műsor -> ne legyen üres csatorna a fájlban
        icon = f'    <icon src={quoteattr(logos[c["id"]])}/>\n' if logos.get(c["id"]) else ""
        for xid, xname in xml_ids(c):
            buf.write(f'  <channel id={quoteattr(xid)}>\n    <display-name lang="hu">{escape(xname)}</display-name>\n{icon}  </channel>\n')
    count = 0
    for c in channels:
        src = chosen.get(c["id"])
        if not src:
            continue
        for prog in state["channels"][c["id"]][src]["progs"]:
            start, stop, title, sub, desc, cat = prog[:6]
            for xid, _ in xml_ids(c):
                if stop < now - KEEP_PAST_H * 3600 or start > horizon:
                    break
                count += 1
                buf.write(f'  <programme start="{xmltv_time(start)}" stop="{xmltv_time(stop)}" channel={quoteattr(xid)}>\n')
                buf.write(f'    <title lang="hu">{escape(title or "?")}</title>\n')
                if sub:
                    buf.write(f'    <sub-title lang="hu">{escape(sub)}</sub-title>\n')
                if desc:
                    buf.write(f'    <desc lang="hu">{escape(desc)}</desc>\n')
                if cat:
                    buf.write(f'    <category lang="hu">{escape(cat)}</category>\n')
                buf.write("  </programme>\n")
    buf.write("</tv>\n")
    xml = buf.getvalue().encode("utf-8")
    (out_dir / "epg.xml").write_bytes(xml)
    (out_dir / "epg.xml.gz").write_bytes(gzip.compress(xml, 9, mtime=0))
    (out_dir / "state.json.gz").write_bytes(gzip.compress(json.dumps(state, ensure_ascii=False, separators=(",", ":")).encode("utf-8"), 6))

    # riport
    stamp = datetime.fromtimestamp(now + bp_offset(now) * 3600, timezone.utc).strftime("%Y-%m-%d %H:%M")
    per_src = {s: 0 for s in SOURCES}
    rows, status = [], {"generated": stamp, "programmes": count, "channels": {}}
    for c in channels:
        src = chosen.get(c["id"])
        progs = state["channels"].get(c["id"], {}).get(src, {}).get("progs", []) if src else []
        ok = is_valid(progs, now)
        if src:
            per_src[src] += 1
        flag = "OK " if ok else ("-- " if not src else "!! ")
        errs = "; ".join(f"{SOURCE_NAMES[s]}: {v['error']}" for s, v in state["channels"].get(c["id"], {}).items() if v.get("error"))
        rows.append(f"{flag} {c['name'][:30]:30} {SOURCE_NAMES.get(src, '-- nincs adat --'):14} {coverage_h(progs, now):6}h  {errs[:120]}")
        status["channels"][c["id"]] = {"name": c["name"], "source": src, "valid": ok, "hours_ahead": coverage_h(progs, now)}
    long_n = sum(1 for c in channels if chosen.get(c["id"])
                 for p in state["channels"][c["id"]][chosen[c["id"]]]["progs"] if len(p[4]) > 80)
    all_n = sum(len(state["channels"][c["id"]][chosen[c["id"]]]["progs"]) for c in channels if chosen.get(c["id"]))
    pct_long = round(100 * long_n / all_n) if all_n else 0
    films = [p for c in channels if chosen.get(c["id"]) == "musortv"
             for p in state["channels"][c["id"]]["musortv"]["progs"] if p[1] > now and FILM_RE.search(p[4])]
    pct_film = round(100 * sum(1 for p in films if len(p[4]) > 80) / len(films)) if films else 0
    bad = sum(1 for r in rows if r.startswith("!!"))
    empty = sum(1 for r in rows if r.startswith("--"))
    head = [f"HUN EPG riport - {stamp} (Budapest)",
            f"Csatornák: {len(channels)} | műsorok: {count} | kevés adat: {bad} | nincs műsor: {empty}",
            "Forrás szerint: " + ", ".join(f"{SOURCE_NAMES[s]}={n}" for s, n in per_src.items()),
            f"Leírás: filmek és sorozatok (musor.tv) {pct_film}%, összes műsor {pct_long}%"
            + (f" | musor.tv adatlapokból még megnézendő: {state.get('details_left', 0)}" if state.get("details_left") else " | kész"),
            "Jelölés: OK = rendben | !! = kevés adat (<12 óra előre) | -- = a musor.tv most nem ad műsort",
            "-" * 100]
    lc = state.get("list_check")
    lc_lines = []
    if lc:
        when = datetime.fromtimestamp(lc["time"] + bp_offset(lc["time"]) * 3600, timezone.utc).strftime("%Y-%m-%d %H:%M")
        lc_lines = ["-" * 100, f"CSATORNALISTA AUTOMATIKUS FRISSÍTÉS ({when}):"]
        for key, label in (("renamed", "ÁTNEVEZVE (automatikusan)"), ("reid", "AZONOSÍTÓ VÁLTOZOTT - az editorban állítsd át az újra"), ("moved", "ÚJ CÍM (automatikusan átállítva)"),
                           ("added", "ÚJ CSATORNA (automatikusan felvéve)"), ("missing", "HIÁNYZIK a musor.tv listájáról"),
                           ("skipped", "NEM MÓDOSÍTOTT (biztonsági okból)")):
            lc_lines += [f"  {label}: {x}" for x in lc.get(key, [])]
        if not any(lc.get(k) for k in ("renamed", "reid", "moved", "added", "missing", "skipped")):
            lc_lines.append("  nincs változás")
        auto = state.get("auto") or {}
        n = len(auto.get("rename", {})) + len(auto.get("remap", {})) + len(auto.get("added", []))
        if n:
            lc_lines.append(f"  (összesen {n} automatikus módosítás van érvényben az alap listához képest)")
    (out_dir / "report.txt").write_text("\n".join(head + rows + lc_lines + ["-" * 100, "Futási napló:"] + log) + "\n", encoding="utf-8")
    (out_dir / "status.json").write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")

    # egészség-ellenőrzés -> health.txt (a GitHub ebből küld e-mailt, ha baj van)
    mt = [c for c in channels if c.get("musortv")]
    def age(c):
        return now - state["channels"].get(c["id"], {}).get("musortv", {}).get("fetched", 0)
    own = [c for c in mt if not FAVORITES or c["id"] in FAVORITES]
    other = [c for c in mt if c not in own]
    # mindegyik csatornának a saját frissítési ideje + 24 óra a határ (24->48, 48->72, 72->96 óra)
    own_pct = round(100 * sum(age(c) < (refresh_h(c["id"]) + 24) * 3600 for c in own) / len(own)) if own else 100
    other_pct = round(100 * sum(age(c) < (OTHER_REFRESH_H + 24) * 3600 for c in other) / len(other)) if other else 100
    fresh_pct = min(own_pct, other_pct)
    with_data = sum(1 for c in channels if chosen.get(c["id"]))
    alerts = []
    if not MUSOR_ON:
        pass  # szándékosan kikapcsolva: nem riasztunk (az info oldal jelzi), a meglévő műsor megy, amíg tart
    elif own_pct < 50:
        alerts.append(f"ALERT: a saját csatornáidnak csak {own_pct}%-a frissült időben "
                      "(lehet, hogy átalakult az oldal vagy letiltott) - szólj Claude-nak")
    if MUSOR_ON and other_pct < 50:
        alerts.append(f"ALERT: a többi csatornának csak {other_pct}%-a frissült az elmúlt 96 órában - szólj Claude-nak")
    if not robots_allowed("musor.tv", "/heti/tvmusor/x"):
        alerts.append("ALERT: a musor.tv házirendje (robots.txt) már tiltja a műsoroldalakat, "
                      "a rendszer nem kéri le őket - szólj Claude-nak")
    if MUSOR_ON and with_data < 0.8 * len(channels):
        alerts.append(f"ALERT: csak {with_data}/{len(channels)} csatornán van műsor")
    status["health"] = {"musortv_fresh_pct": fresh_pct, "channels_with_data": with_data, "alerts": alerts}
    (out_dir / "status.json").write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")
    (out_dir / "health.txt").write_text(("\n".join(alerts) if alerts else "OK") + "\n", encoding="utf-8")
    try:  # az állapotoldal csak kényelmi extra: ha hibázna, az EPG-t akkor se állítsa meg
        (out_dir / "info.html").write_text(make_html(channels, chosen, state, now, alerts), encoding="utf-8")
    except Exception as e:  # noqa: BLE001
        print(f"info.html nem készült el (az EPG ettől rendben van): {e}")
    return count, bad, per_src


# ----------------------------------------------------------------- fő logika
def run(args):
    t0 = time.time()
    now = int(time.time())
    base = json.loads((ROOT / "data" / "channels.json").read_text(encoding="utf-8"))
    out_dir = Path(args.out)
    state = load_state(None if args.state_url else out_dir / "state.json.gz", args.state_url)
    state.pop("full_refresh", None)
    log = []

    def note(msg):
        print(msg)
        log.append(msg)

    # kímélet: ha nemrég már kérdeztük a musor.tv-t (pl. feltöltés miatti plusz futás), most csak újraírjuk a fájlt
    rest = not args.full and not args.check_channels and now - state.get("last_musor", 0) < MIN_GAP_MIN * 60
    if not MUSOR_ON:
        rest = True
        note("musor.tv: KIKAPCSOLVA (data/beallitasok.json) - egyáltalán nem kérdezzük, csak a meglévő műsort adjuk tovább")
    elif not args.full and now < state.get("pause_until", 0):
        rest = True
        note("musor.tv: a legutóbbi elutasítás (403) után pihenünk - ez szándékos, nem hiba")
    if rest:
        _resting.add("musor.tv")
        note(f"musor.tv: {MIN_GAP_MIN} percen belül már kérdeztük, most kihagyjuk (kímélet)")
    else:
        state["last_musor"] = now
    load_robots(state, now, note)  # a musor.tv saját házirendjét betartjuk

    # 0) naponta egyszer: csatornalista automatikus frissítése (átnevezés, új cím, új csatorna)
    if not args.only and not rest:
        auto_update_channels(base, state, now, note, force=args.check_channels)
    channels = apply_auto(base, state.get("auto") or {}, now)
    if args.only:
        wanted = {x.strip().lower() for x in args.only.split(",")}
        channels = [c for c in channels if c["id"].lower() in wanted or c["name"].lower() in wanted]

    # 1) musor.tv - elsődleges, gördülő frissítés
    todo = []
    for c in channels:
        if not c["musortv"]:
            continue
        sl = slot(state, c["id"], "musortv")
        if needs_fetch(sl, now, refresh_h(c["id"])):
            todo.append(c)
    # legrégebbi elöl; a legutóbb hibás csatornák a végén, hogy ne tartsák fel a többit
    todo.sort(key=lambda c: (bool(slot(state, c["id"], "musortv")["error"]), c["id"] not in PRIO1, bool(FAVORITES) and c["id"] not in FAVORITES,
                             slot(state, c["id"], "musortv")["fetched"]))  # saját csatornák előre
    limit = None if args.full else MAX_PRIMARY_PER_RUN
    todo = todo[:limit]
    ok, fail = fetch_each(todo, "musortv", fetch_musortv, state, now, note)
    rnd = state.pop("_round", [])
    # az info.html-hez: a legutóbbi két tényleges musor.tv-frissítés (az üres, műsor nélküli csatornák nem számítanak hibának)
    errs = [slot(state, c["id"], "musortv")["error"] for c in todo
            if slot(state, c["id"], "musortv").get("tried") == now and slot(state, c["id"], "musortv")["error"]
            and not is_dead(slot(state, c["id"], "musortv"))]
    if rnd or errs:
        state["history"] = ([{"t": now, "items": rnd, "fail": len(errs), "err": (errs[0] if errs else "")[:200]}]
                            + state.get("history", []))[:2]
    note(f"musor.tv: {ok} frissítve, {fail} hiba (sorban: {len(todo)})")

    # 1b) hiányzó hosszú leírások pótlása a musor.tv adatlapjairól (gyorsítótárral)
    enrich_descriptions(channels, state, now, note)
    if not rest and not args.only:   # az info oldalhoz: sikerült-e most beszélni a musor.tv-vel
        state["contact"] = {"t": now, "ok": "musor.tv" not in _blocked and not state.pop("_lc_fail", False),
                            "refused": "musor.tv" in _refused}
    if "musor.tv" in _refused:       # elutasított (403/429) -> hosszabb pihenő, hogy biztosan ne zavarjuk
        state["pause_until"] = now + REFUSED_PAUSE_H * 3600
        note(f"musor.tv elutasított (403/429) -> {REFUSED_PAUSE_H} óráig nem kérdezzük")

    # 2) mely csatornákhoz van műsor
    chosen = {}
    for c in channels:
        slots = state["channels"].get(c["id"], {})
        cands = [s for s in SOURCES if c.get(s) and s in slots and slots[s]["progs"]]
        valid = [s for s in cands if is_valid(slots[s]["progs"], now)]
        if valid:
            chosen[c["id"]] = valid[0]
        elif cands:
            chosen[c["id"]] = max(cands, key=lambda s: max(p[1] for p in slots[s]["progs"]))

    # régi, már nem létező csatornák kidobása az állapotból
    ids = {c["id"] for c in channels}
    if not args.only:
        state["channels"] = {k: v for k, v in state["channels"].items() if k in ids}
    state["updated"] = now

    count, bad, per_src = write_outputs(out_dir, channels, chosen, state, now, log)
    print(f"KÉSZ: {count} műsor, {len(channels)} csatorna, hiányos: {bad} | {per_src} | {time.time() - t0:.0f} mp -> {out_dir}")
    return 0


def main():
    ap = argparse.ArgumentParser(description="Hun EPG generátor")
    ap.add_argument("--out", default=str(ROOT / "output"), help="kimeneti mappa")
    ap.add_argument("--state-url", default="", help="előző állapot URL-je (GitHub Pages)")
    ap.add_argument("--full", action="store_true", help="minden musor.tv csatorna frissítése most")
    ap.add_argument("--check-channels", action="store_true", help="csatornalista-ellenőrzés most")
    ap.add_argument("--only", default="", help="csak ezek a csatornák (id vagy név, vesszővel) - teszthez")
    return run(ap.parse_args())


if __name__ == "__main__":
    sys.exit(main())
