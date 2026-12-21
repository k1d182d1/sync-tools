"""Csatornalista-segéd: a musor.tv csatornalistája és a nevek összehasonlítása."""
import re
import unicodedata
import urllib.request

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
