"""Csatorna-azonosítók képzése és a kihagyott csatornák listája (ezt használja az epg.py)."""
import re
import unicodedata

SUFFIX = ".hunepg"  # egyedi végződés: a sima ".hu" ütközött az IPTVEditor saját EPG-jének azonosítóival

# Kihagyva: rádiók, duplikátum
EXCLUDE = set("""
M:MR1 M:MR2 M:MR3 M:MR4 M:MR_SPORT_RADIO M:CSUKAS_RADIO M:DANKO_RADIO M:SZAKCSI_RADIO M:DUCKTV M:TV_EGER M:UJBUDA_TV
""".split())


def slug(name):
    """EPG azonosító a csatorna nevéből: kisbetű, ékezet nélkül, szóköz nélkül, a + megmarad.
    pl. RTL -> rtl, Mozi+ -> mozi+, RTL HÁROM -> rtlharom, Fishing & Hunting -> fishingandhunting"""
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode().lower()
    s = s.replace("&", "and")
    s = re.sub(r"\((english|russian|hd|hd / 4k)\)", "", s)
    return re.sub(r"[^a-z0-9+]+", "", s) or "channel"
