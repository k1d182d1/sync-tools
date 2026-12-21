"""A channels_draft.json-ból elkészíti a végleges data/channels.json-t:
kézi összevonások + kizárások. Ezt a fájlt használja az EPG script.

Futtatás:  python tools/finalize_channels.py
"""
import html
import json
import re
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ("musortv", "porthu", "tvmustra")
ABBR = {"M": "musortv", "P": "porthu", "T": "tvmustra"}
SUFFIX = ".hunepg"  # egyedi végződés: a sima ".hu" ütközött az IPTVEditor saját EPG-jének azonosítóival

# Ugyanaz a csatorna, csak a forrasok mashogy nevezik -> egy sorba
MERGES = [
    "M:BBCWORLD P:tvchannel-126",
    "M:EPIC_DRAMA T:EPICDRAMA",
    "M:FILMBOX_PLUS_LOVE_CRIME T:FILMBOX_PLUSZ_LOVE_CRIME",
    "M:FISHING_HUNTING T:FH",
    "M:FASHIONTV T:FTV",
    "M:FTVHD T:FTVHD",
    "M:FUNBOX_UHD T:FUNBOX",
    "M:GYONGYOS_TV P:tvchannel-278",
    "M:ID P:tvchannel-279 T:DISCOVERYID",
    "M:LIFE_TV P:tvchannel-212",
    "M:M4_SPORT T:M4",
    "M:MEZZOHD T:MEZZOHD",
    "M:MTVHU P:tvchannel-144",
    "M:MUSICMIX P:tvchannel-240",
    "P:tvchannel-159 T:NATGEOHD",
    "P:tvchannel-294 T:NATIONALGEOWILDHD",
    "M:OZONE_TV P:tvchannel-213",
    "M:TV4 P:tvchannel-38",
    "P:tvchannel-23 T:TV5MONDE",
    "M:BONUM P:tvchannel-275 T:EWTN",
    "M:ZEG_TV T:ZEGTV",
    "M:EUROSPORT T:EUROSPORT",
]

# Kihagyva: radiok, felnott csatornak, csak tvmustran levo kulfoldi foadok, duplikatumok
EXCLUDE = set("""
M:MR1 M:MR2 M:MR3 M:MR4 M:MR_SPORT_RADIO M:CSUKAS_RADIO M:DANKO_RADIO M:SZAKCSI_RADIO
T:MR1KOSSUTH T:MR2PETOFI T:MR3BARTOK T:MR4NEMZETISEGI T:MR6DANKO
P:tvchannel-19 T:BRAZZERSTVEUROPE T:EROX T:HUSTLERTV T:PLAYBOYTV T:PRIVATETV T:REDLIGHTHD
T:3SAT T:ARD T:ARTE T:ZDF T:ORF1 T:ORF2 T:PRO7 T:SAT1 T:RTL_DE T:RTL2_DE T:SUPERRTL T:VOX
T:HRT1 T:HRT2 T:TVE T:KIKA T:DEUTSCHEWELLE
T:SPEKTRUMHD T:FILMPLUS T:MOZIPLUS T:THEHISTORYCHANNELHD M:DUCKTV P:tvchannel-777
""".split())


def tag(src, cid):
    return f"{next(k for k, v in ABBR.items() if v == src)}:{cid}"


def slug(name):
    """EPG azonosító a csatorna nevéből: kisbetű, ékezet nélkül, szóköz nélkül, a + megmarad.
    pl. RTL -> rtl, Mozi+ -> mozi+, RTL HÁROM -> rtlharom, Fishing & Hunting -> fishingandhunting"""
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    s = s.replace("&", "and")
    s = re.sub(r"\((english|russian|hd|hd / 4k)\)", "", s)
    return re.sub(r"[^a-z0-9+]+", "", s) or "channel"


def main():
    rows = json.loads((ROOT / "data" / "channels_draft.json").read_text(encoding="utf-8"))
    by_tag = {}
    for r in rows:
        for s in SRC:
            if r[s]:
                by_tag[tag(s, r[s])] = r

    for m in MERGES:
        tags = m.split()
        target = by_tag[tags[0]]
        for t in tags[1:]:
            other = by_tag[t]
            if other is target:
                continue
            # a masik sor minden forrasat atvesszuk, ahol a celsorban meg ures
            for src in SRC:
                if other[src] and not target[src]:
                    target[src] = other[src]
                    target["names"][src] = other["names"][src]
                    by_tag[tag(src, other[src])] = target
                    other[src] = None
                    other["names"].pop(src, None)

    out, used = [], set()
    for r in rows:
        if not any(r[s] for s in SRC):
            continue
        if any(r[s] and tag(s, r[s]) in EXCLUDE for s in SRC):
            continue
        if re.search(r"r[aá]di[oó]", r["name"], re.I):
            continue
        name = html.unescape(r["names"].get("porthu") or r["names"].get("musortv") or r["names"].get("tvmustra"))
        cid = slug(name)
        while cid + SUFFIX in used:
            cid += "2"
        used.add(cid + SUFFIX)
        out.append({"id": cid + SUFFIX, "name": name, **{s: r[s] for s in SRC}})

    out.sort(key=lambda c: c["name"].lower())
    path = ROOT / "data" / "channels.json"
    path.write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    cnt = {s: sum(1 for c in out if c[s]) for s in SRC}
    print(f"{len(out)} csatorna -> {path}  | forrasonkent: {cnt}")


if __name__ == "__main__":
    main()
