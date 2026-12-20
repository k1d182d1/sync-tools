"""Csatornalista-segéd: letölti a 3 forrás csatornalistáját, és név alapján
összepárosítja őket. Kimenet: data/channels_draft.json (kézi átnézésre).

Futtatás:  python tools/build_channel_map.py
"""
import json
import re
import sys
import unicodedata
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36"


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "hu-HU,hu;q=0.9"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return r.read().decode("utf-8", errors="replace")


def norm(name):
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    s = s.replace("+", " plus ").replace("plusz", "plus").replace("&", " ")
    s = re.sub(r"\(.*?\)", " ", s)
    s = re.sub(r"[^a-z0-9]+", " ", s)
    words = [w for w in s.split() if w not in {"hd", "uhd", "4k", "tv", "televizio", "channel", "english", "the", "hu"}]
    s = "".join(words)
    s = {"rtlketto": "rtl2", "rtlharom": "rtl3", "m2petofi": "m2", "spiler1": "spiler", "mtveuro": "mtv"}.get(s, s)
    return s


def musortv():
    s = get("https://musor.tv/")
    out = {}
    for m in re.finditer(r'href="/mai/tvmusor/([A-Za-z0-9_]+)"[^>]*title="Tovább a(?:\(z\))? (.+?) mai (?:tv-)?műsor', s):
        out.setdefault(m.group(1), m.group(2).strip())
    for cid in re.findall(r'href="/mai/tvmusor/([A-Za-z0-9_]+)"', s):
        out.setdefault(cid, cid.replace("_", " "))
    return out


def porthu():
    d = json.loads(get("https://port.hu/tvapi/init-new"))
    return {c["id"]: c["name"] for c in d["channels"]}, {c["id"]: c.get("groupName") for c in d["channels"]}


def tvmustra():
    s = get("https://www.tvmustra.hu/")
    out = {}
    for m in re.finditer(r'href="(?:https://www\.tvmustra\.hu)?/tvmusor/([A-Za-z0-9_]+)"[^>]*>\s*<span class="ch-text-name[^"]*">([^<]+)</span>', s):
        out.setdefault(m.group(1), m.group(2).strip())
    for cid in re.findall(r'href="(?:https://www\.tvmustra\.hu)?/tvmusor/([A-Za-z0-9_]+)"', s):
        out.setdefault(cid, cid.replace("_", " "))
    return out


def main():
    mt = musortv()
    ph, pgroup = porthu()
    tm = tvmustra()
    print(f"musor.tv: {len(mt)}  port.hu: {len(ph)}  tvmustra: {len(tm)}")

    rows = {}
    for src, lst in (("musortv", mt), ("porthu", ph), ("tvmustra", tm)):
        for cid, name in lst.items():
            key = norm(name) or norm(cid)
            if key in rows and rows[key][src] is not None:
                key = f"{key}#{cid}"  # azonos nev ugyanabban a forrasban: kulon sor
            r = rows.setdefault(key, {"name": name, "musortv": None, "porthu": None, "tvmustra": None, "names": {}})
            r[src] = cid
            r["names"][src] = name
            if src == "porthu":
                r["name"] = name
                r["port_group"] = pgroup.get(cid)

    out = sorted(rows.values(), key=lambda r: r["name"].lower())
    path = ROOT / "data" / "channels_draft.json"
    path.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    full = sum(1 for r in out if r["musortv"] and r["porthu"] and r["tvmustra"])
    print(f"Sorok: {len(out)}, mindhárom forrásban: {full} -> {path}")


if __name__ == "__main__":
    sys.exit(main())
