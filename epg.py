#!/usr/bin/env python3
"""Hun EPG - magyar XMLTV EPG generátor, automatikus forrásváltással.

Források prioritási sorrendben:  1. musor.tv   2. port.hu   3. tvmustra.hu

Minden futáskor (pl. 30 percenként):
  - a musor.tv adatait folyamatosan, kíméletesen frissíti (néhány tucat csatorna futásonként),
  - csatornánként ellenőrzi, hogy van-e érvényes műsor most és a következő órákra,
  - ahol a musor.tv-ből nincs, ott port.hu-ra, majd tvmustra-ra vált,
  - ha a musor.tv újra jó, automatikusan visszaáll rá,
  - kiírja: epg.xml.gz, epg.xml, report.txt, status.json, state.json.gz

Csak a Python standard könyvtárát használja.

Helyi teszt:   python epg.py --out output
GitHubon:      python epg.py --out public/<titok> --state-url https://.../<titok>/state.json.gz
"""
import argparse
import gzip
import html
import io
import json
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
PRIMARY_REFRESH_H = 6       # musor.tv adat ennyi óránként frissül csatornánként
FALLBACK_REFRESH_H = 4      # tartalék forrás adat ennyi óránként frissül (ha használjuk)
RETRY_MIN = 25              # hibás forrást ennyi perc után próbálunk újra (visszaállás)
INVALID_REFRESH_H = 2       # ha a forrás működik, de kevés adatot ad (pl. helyi TV), ennyi óránként nézzük újra
MAX_FAILS_IN_ROW = 4        # ennyi egymás utáni hiba után az adott forrást ebben a futásban kihagyjuk (nem elérhető)
MAX_PRIMARY_PER_RUN = 30    # musor.tv csatornaoldal-lekérések max. száma egy futásban
MUSOR_BUDGET = 50           # musor.tv összes lekérés (csatorna + adatlap) max. egy futásban - kímélet!
REQUEST_DELAY = 0.8         # másodperc két lekérés között ugyanarra az oldalra
HOST_DELAY = {"musor.tv": 2.5}  # a musor.tv-t lassabban kérdezzük
PORT_BATCH = 15             # ennyi csatornát kér le egyszerre a port.hu-tól
KEEP_PAST_H = 6             # ennyi órányi múltbeli műsort hagy meg
MAX_DETAIL_PER_RUN = 50     # ennyi musor.tv adatlapot kér le legfeljebb egy futásban (a MUSOR_BUDGET-en belül)
DETAIL_CACHE_DAYS = 7       # a letöltött leírásokat ennyi napig megjegyzi
SOURCES = ("musortv", "porthu", "tvmustra")
SOURCE_NAMES = {"musortv": "musor.tv", "porthu": "port.hu", "tvmustra": "tvmustra.hu"}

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


def bp_local_to_ts(y, mo, d, h, mi):
    naive = datetime(y, mo, d, h, mi, tzinfo=timezone.utc).timestamp()
    off = bp_offset(naive - 3600)
    return int(naive - off * 3600)


def bp_today(now):
    return datetime.fromtimestamp(now + bp_offset(now) * 3600, timezone.utc).date()


def xmltv_time(ts):
    off = bp_offset(ts)
    dt = datetime.fromtimestamp(ts + off * 3600, timezone.utc)
    return dt.strftime("%Y%m%d%H%M%S") + f" +0{off}00"


# ----------------------------------------------------------------- HTTP
_last_hit = {}
_blocked = set()      # ebben a futásban lassítást kért oldalak (429) -> nem kérdezzük tovább
_count = {}           # lekérések száma oldalanként ebben a futásban


class RateLimited(RuntimeError):
    """Az oldal lassítást kért, vagy elértük a futásonkénti keretet."""


def _host(url):
    h = url.split("/")[2]
    return h[4:] if h.startswith("www.") else h


def http_get(url, tries=2):
    host = _host(url)
    if host in _blocked:
        raise RateLimited(f"{host}: lassítást kért, ebben a futásban nem kérdezzük")
    if host == "musor.tv" and _count.get(host, 0) >= MUSOR_BUDGET:
        raise RateLimited("musor.tv: futásonkénti keret elérve")
    _count[host] = _count.get(host, 0) + 1
    wait = HOST_DELAY.get(host, REQUEST_DELAY) - (time.time() - _last_hit.get(host, 0))
    if wait > 0:
        time.sleep(wait)
    err = None
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "hu-HU,hu;q=0.9", "Accept-Encoding": "gzip"})
            with urllib.request.urlopen(req, timeout=30) as r:
                data = r.read()
                if r.headers.get("Content-Encoding") == "gzip":
                    data = gzip.decompress(data)
            _last_hit[host] = time.time()
            return data
        except urllib.error.HTTPError as e:
            err = e
            if e.code in (403, 429):  # elutasít / lassítást kér -> ebben a futásban békén hagyjuk
                _blocked.add(host)
                _last_hit[host] = time.time()
                raise RateLimited(f"{host}: HTTP {e.code}, az oldal most nem enged be") from e
            if e.code in (404, 410):
                break
        except Exception as e:  # noqa: BLE001 - halozati hiba, ujraprobaljuk
            err = e
        time.sleep(2 * (i + 1))
    _last_hit[host] = time.time()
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


# ----------------------------------------------------------------- 2. port.hu
def fetch_porthu_batch(ids, now):
    day0 = bp_today(now)
    q = "&".join(f"channel_id%5B%5D={i}" for i in ids)
    url = f"https://port.hu/tvapi?{q}&i_datetime_from={day0}&i_datetime_to={day0 + timedelta(days=DAYS)}"
    data = json.loads(http_get(url).decode("utf-8", errors="replace"))
    out = {i: [] for i in ids}
    for day in data.values():
        for ch in day.get("channels", []):
            for p in ch.get("programs", []):
                try:
                    start = int(datetime.fromisoformat(p["start_datetime"]).timestamp())
                    stop = int(datetime.fromisoformat(p["end_datetime"]).timestamp()) if p.get("end_datetime") else None
                except (KeyError, ValueError, TypeError):
                    continue
                desc = one_desc(clean(p.get("description"), 1500), clean(p.get("short_description"), 300))
                cat = ((p.get("restriction") or {}).get("category") or "").replace("-", " ")
                out.setdefault(ch["id"], []).append([start, stop if stop and stop > start else None,
                                                     clean(p.get("title"), 300), clean(p.get("episode_title"), 300), desc, cat])
    return {k: finish(v) for k, v in out.items()}


# ----------------------------------------------------------------- 3. tvmustra.hu
def fetch_tvmustra(cid, now):
    progs = []
    day0 = bp_today(now)
    for n in range(-1, DAYS):  # tegnapi oldal is: azon vannak a ma éjféli műsorok
        day = day0 + timedelta(days=n)
        s = http_get(f"https://www.tvmustra.hu/tvmusor/{cid}/{day}").decode("utf-8", errors="replace")
        rows = re.findall(r'<div class="v-time">\s*(\d{1,2}):(\d{2})\s*</div>\s*<div class="v-title">([^<]+)</div>', s)
        cur, last_min = day, -1
        for h, m, title in rows:
            mins = int(h) * 60 + int(m)
            if mins < last_min:  # éjfél után: következő nap
                cur = cur + timedelta(days=1)
            last_min = mins
            progs.append([bp_local_to_ts(cur.year, cur.month, cur.day, int(h), int(m)), None, clean(title, 300), "", "", ""])
    return finish(progs)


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
        try:
            raw = http_get(state_url, tries=2)
            print(f"Állapot betöltve: {state_url}")
        except Exception as e:  # noqa: BLE001
            print(f"Nincs korábbi állapot ({e}) -> teljes letöltés")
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


def needs_fetch(sl, now, refresh_h):
    """Kell-e most lekérni ezt a forrást ehhez a csatornához?"""
    if sl["tried"] and now - sl["tried"] < RETRY_MIN * 60:
        return False                        # nemrég próbáltuk, ne terheljük
    if sl["error"] or not sl["fetched"]:
        return True                         # hiba volt / nincs adat -> újrapróbálás (visszaállás)
    limit = refresh_h if is_valid(sl["progs"], now) else INVALID_REFRESH_H
    return now - sl["fetched"] > limit * 3600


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

    want = [p for p in want if not hopeless(p)]
    want.sort(key=lambda p: (not FILM_RE.search(p[4]), p[0]))  # filmek, sorozatok előre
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
            store(sl, progs, now)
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


def auto_update_channels(base, state, now, note, force=False):
    """Naponta: a 3 oldal csatornalistáját összeveti a miénkkel, és biztonságos esetben automatikusan javít."""
    last = state.get("list_check") or {}
    if not force and now - last.get("time", 0) < LIST_CHECK_H * 3600:
        return
    try:
        from tools import build_channel_map as bm
        from tools.finalize_channels import EXCLUDE, SUFFIX, slug
    except Exception as e:  # noqa: BLE001
        note(f"csatornalista-ellenőrzés nem indítható: {e}")
        return
    live = {}
    for src, fn in (("musortv", bm.musortv), ("porthu", lambda: bm.porthu()[0]), ("tvmustra", bm.tvmustra)):
        try:
            live[src] = {k: html.unescape(v) for k, v in fn().items()}
        except Exception as e:  # noqa: BLE001
            note(f"csatornalista-ellenőrzés: {SOURCE_NAMES[src]} nem elérhető ({e})")
    auto = state.setdefault("auto", {"remap": {}, "rename": {}, "added": []})
    auto.setdefault("reid", {})
    channels = apply_auto(base, auto, now)
    abbr = {"musortv": "M", "porthu": "P", "tvmustra": "T"}
    res = {"time": now, "renamed": [], "reid": [], "pending": [], "moved": [], "added": [], "missing": [], "skipped": []}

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

    # 1) port.hu (stabil számazonosító) jelzi az átnevezést -> előbb csak "függőben"
    pending = {}
    if live.get("porthu") is not None and healthy.get("porthu"):
        for c in channels:
            nn = live["porthu"].get(c.get("porthu") or "")
            if nn and nn != c["name"]:
                pending[c["base"]] = nn

    seen = auto.setdefault("seen", {})          # forrásonként a legutóbb látott csatornanevek
    moved_src = {}                               # csatorna -> mely forrásokban kapott új címet most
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
                    moved_src.setdefault(c["base"], set()).add(src)
                    c[src] = cands[0]
                    free.pop(cands[0])
                    changed_slot(c["id"], src)
                else:
                    res["missing"].append(f"{c['name']} ({SOURCE_NAMES[src]}: {c[src]})")

    # 3) átnevezés csak akkor, ha legalább 2 forrás egyezően mutatja az új nevet
    #    (ha a csatorna csak 1 forrásban van, az az egy is elég)
    for c in channels:
        new_name = pending.get(c["base"])
        if not new_name:
            continue
        others = [s for s in ("musortv", "tvmustra") if c.get(s)]
        def confirms(s):
            if s not in live or not healthy.get(s):
                return False
            now_name = live[s].get(c[s], "")
            before = seen.get(s, {}).get(c[s])
            return (bm.norm(now_name) == bm.norm(new_name)          # ugyanazt az új nevet mutatja
                    or s in moved_src.get(c["base"], ())            # új címre költözött
                    or (before is not None and now_name and bm.norm(before) != bm.norm(now_name)))  # nála is változott a név
        agree = [s for s in others if confirms(s)]
        if others and not agree:
            res["pending"].append(f"{c['name']} -> {new_name} (port.hu már átnevezte, a többi forrás még nem - várunk)")
            continue
        old_name = c["name"]
        res["renamed"].append(f"{old_name} -> {new_name} (megerősítette: port.hu" + "".join(f", {SOURCE_NAMES[s]}" for s in agree) + ")")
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

    # új csatornák: csak musor.tv / port.hu alapján (magyar kínálat); tvmustra-t csak párosításhoz használjuk
    new_rows = {}
    for src in ("musortv", "porthu"):
        if src not in live or not healthy[src]:
            continue
        used = {c[src] for c in channels if c.get(src)}
        for cid, name in live[src].items():
            if cid in used or f"{abbr[src]}:{cid}" in EXCLUDE or ADULT_RE.search(name) or RADIO_RE.search(name):
                continue
            key = bm.norm(name)
            if any(bm.norm(c["name"]) == key for c in channels):
                continue  # már megvan más néven/forrásban
            row = new_rows.setdefault(key, {"name": name, "musortv": None, "porthu": None, "tvmustra": None})
            row[src] = cid
            if src == "porthu":
                row["name"] = name
    if new_rows and "tvmustra" in live:
        used_t = {c["tvmustra"] for c in channels if c.get("tvmustra")}
        for key, row in new_rows.items():
            t = [cid for cid, n in live["tvmustra"].items() if cid not in used_t and bm.norm(n) == key]
            if len(t) == 1:
                row["tvmustra"] = t[0]
    if len(new_rows) > MAX_AUTO_NEW:
        res["skipped"].append(f"{len(new_rows)} új csatorna egyszerre - gyanús, nem vettem fel: " + ", ".join(r["name"] for r in new_rows.values()))
    else:
        ids = {c["id"] for c in channels}
        for row in new_rows.values():
            cid = slug(row["name"])
            while cid + SUFFIX in ids:
                cid += "2"
            ids.add(cid + SUFFIX)
            auto["added"].append({"id": cid + SUFFIX, **row})
            res["added"].append(f"{row['name']} ({cid}{SUFFIX})")

    if live:
        state["list_check"] = res
        note("csatornalista: átnevezve {}, új cím {}, új csatorna {}, hiányzik {}".format(
            len(res["renamed"]), len(res["moved"]), len(res["added"]), len(res["missing"])))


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

    for c in channels:
        if not chosen.get(c["id"]):
            continue  # egyik forrásban sincs műsor -> ne legyen üres csatorna a fájlban
        for xid, xname in xml_ids(c):
            buf.write(f'  <channel id={quoteattr(xid)}>\n    <display-name lang="hu">{escape(xname)}</display-name>\n  </channel>\n')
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
        flag = "OK " if ok and src == "musortv" else ("TAR" if ok else ("-- " if not src else "!! "))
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
            f"Csatornák: {len(channels)} | műsorok: {count} | kevés adat: {bad} | egyik forrásban sincs: {empty}",
            "Forrás szerint: " + ", ".join(f"{SOURCE_NAMES[s]}={n}" for s, n in per_src.items()),
            f"Leírás: filmek és sorozatok (musor.tv) {pct_film}%, összes műsor {pct_long}%"
            + (f" | musor.tv adatlapokból még megnézendő: {state.get('details_left', 0)}" if state.get("details_left") else " | kész"),
            "Jelölés: OK = musor.tv (elsődleges) | TAR = tartalék forrásból | !! = kevés adat (<12 óra előre) | -- = egyik forrás sem ad műsort",
            "-" * 100]
    lc = state.get("list_check")
    lc_lines = []
    if lc:
        when = datetime.fromtimestamp(lc["time"] + bp_offset(lc["time"]) * 3600, timezone.utc).strftime("%Y-%m-%d %H:%M")
        lc_lines = ["-" * 100, f"CSATORNALISTA AUTOMATIKUS FRISSÍTÉS ({when}):"]
        for key, label in (("renamed", "ÁTNEVEZVE (automatikusan)"), ("reid", "AZONOSÍTÓ VÁLTOZOTT - az editorban állítsd át az újra"), ("pending", "FÜGGŐBEN (még csak 1 forrás változtatott)"), ("moved", "ÚJ CÍM (automatikusan átállítva)"),
                           ("added", "ÚJ CSATORNA (automatikusan felvéve)"), ("missing", "HIÁNYZIK egy forrásból (a tartalék pótolja)"),
                           ("skipped", "NEM MÓDOSÍTOTT (biztonsági okból)")):
            lc_lines += [f"  {label}: {x}" for x in lc.get(key, [])]
        if not any(lc.get(k) for k in ("renamed", "reid", "pending", "moved", "added", "missing", "skipped")):
            lc_lines.append("  nincs változás")
        auto = state.get("auto") or {}
        n = len(auto.get("rename", {})) + len(auto.get("remap", {})) + len(auto.get("added", []))
        if n:
            lc_lines.append(f"  (összesen {n} automatikus módosítás van érvényben az alap listához képest)")
    (out_dir / "report.txt").write_text("\n".join(head + rows + lc_lines + ["-" * 100, "Futási napló:"] + log) + "\n", encoding="utf-8")
    (out_dir / "status.json").write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")

    # egészség-ellenőrzés -> health.txt (a GitHub ebből küld e-mailt, ha baj van)
    mt = [c for c in channels if c.get("musortv")]
    fresh = sum(1 for c in mt if now - state["channels"].get(c["id"], {}).get("musortv", {}).get("fetched", 0) < 12 * 3600)
    fresh_pct = round(100 * fresh / len(mt)) if mt else 100
    with_data = sum(1 for c in channels if chosen.get(c["id"]))
    alerts = []
    if fresh_pct < 50:
        alerts.append(f"ALERT: a musor.tv csatornák csak {fresh_pct}%-a frissült az elmúlt 12 órában "
                      "(lehet, hogy átalakult az oldal vagy letiltott) - szólj Claude-nak")
    if with_data < 0.8 * len(channels):
        alerts.append(f"ALERT: csak {with_data}/{len(channels)} csatornán van műsor")
    status["health"] = {"musortv_fresh_pct": fresh_pct, "channels_with_data": with_data, "alerts": alerts}
    (out_dir / "status.json").write_text(json.dumps(status, ensure_ascii=False, indent=1), encoding="utf-8")
    (out_dir / "health.txt").write_text(("\n".join(alerts) if alerts else "OK") + "\n", encoding="utf-8")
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

    # 0) naponta egyszer: csatornalista automatikus frissítése (átnevezés, új cím, új csatorna)
    if not args.only:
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
        if needs_fetch(sl, now, PRIMARY_REFRESH_H):
            todo.append(c)
    todo.sort(key=lambda c: slot(state, c["id"], "musortv")["fetched"])
    limit = None if args.full else MAX_PRIMARY_PER_RUN
    todo = todo[:limit]
    ok, fail = fetch_each(todo, "musortv", fetch_musortv, state, now, note)
    note(f"musor.tv: {ok} frissítve, {fail} hiba (sorban: {len(todo)})")

    # 1b) hiányzó hosszú leírások pótlása a musor.tv adatlapjairól (gyorsítótárral)
    enrich_descriptions(channels, state, now, note)

    # 2) kik kellenek tartalékból?
    def primary_ok(c):
        return c["musortv"] and is_valid(slot(state, c["id"], "musortv")["progs"], now)

    need = [c for c in channels if not primary_ok(c)]

    # 3) port.hu - első tartalék (csoportos lekérés)
    todo = [c for c in need if c["porthu"] and needs_fetch(slot(state, c["id"], "porthu"), now, FALLBACK_REFRESH_H)]
    ok = fail = fails_in_row = 0
    for i in range(0, len(todo), PORT_BATCH):
        batch = todo[i:i + PORT_BATCH]
        if fails_in_row >= 2:
            note("port.hu nem elérhető, a többi csatornát a következő futásban próbálja")
            break
        try:
            res = fetch_porthu_batch([c["porthu"] for c in batch], now)
            for c in batch:
                progs = res.get(c["porthu"]) or []
                store(slot(state, c["id"], "porthu"), progs, now, "" if progs else "nincs adat")
                ok += bool(progs)
                fail += not progs
            fails_in_row = 0
        except RateLimited as e:
            note(f"port.hu: {e}")
            break
        except Exception as e:  # noqa: BLE001
            for c in batch:
                store(slot(state, c["id"], "porthu"), None, now, str(e))
            fail += len(batch)
            fails_in_row += 1
    note(f"port.hu: {ok} frissítve, {fail} hiba (tartalék kellett: {len(need)} csatornának)")

    # 4) tvmustra.hu - második tartalék
    need2 = [c for c in need if not (c["porthu"] and is_valid(slot(state, c["id"], "porthu")["progs"], now))]
    todo = [c for c in need2 if c["tvmustra"] and needs_fetch(slot(state, c["id"], "tvmustra"), now, FALLBACK_REFRESH_H)]
    ok, fail = fetch_each(todo, "tvmustra", fetch_tvmustra, state, now, note)
    note(f"tvmustra.hu: {ok} frissítve, {fail} hiba (2. tartalék kellett: {len(need2)} csatornának)")

    # 5) választás csatornánként: az első érvényes forrás prioritás szerint, különben a leghosszabb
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
