import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_v2 as A
from collections import Counter
# S_all names from ilps.CLUSTER_DATA
S_ALL = """(3)^3/2 (3)^7/5 (3)^4/3 (5) (3,5)^8/3 (3,5)^7/3 (3,5,3) (6,3,6) (6,3,6,5) (3,6,6,3) (3,5,6,3) (6,3,6,6,3) (6,3,6,5,3)
(3,6) (3,6,5) (9,3,5,3) (3,9,3,5,3) (3,9,3,5) (5,3,9,3,5) (3,6,6,3,6,6,3) (3,6,5,6,3) (9,3,6) (3,9,3,6) (3,5^3) (6^656_6) (6^6_5^6_6)
(6^_3_6) (6^_3_6,5) (6^_3_6,5,3) (6^_3_6,6,3) (6^_9_6) (9,3,5^3) (3,9,3,5^3) (5,9,3,5^3) (5,3,9,3,5^3) (5^3,3,9,3,5^3) (9,5^3,3)
(3,9,5^3,3) (5^3,3,9,5,9,3,5^3)""".split()
S = set(S_ALL)
def toks(name): return name[1:-1].split(",")
def rev(name): return "(" + ",".join(reversed(toks(name))) + ")"
def in_S(name): return name in S or rev(name) in S
 
def ext_name(name, side, s):
    t = toks(name)
    t = [str(s)] + t if side == "L" else t + [str(s)]
    return "(" + ",".join(t) + ")"
 
def run():
    rows = []
    for name, cp, sizes in A.clusters():
        segs = cp.segments()
        for i, seg in enumerate(segs):
            for s in sizes:
                if cp.reason_impossible(seg, s): continue
                dfp = 1 if i in (0, len(segs) - 1) else 2
                if cp.cert(seg, s, dfp): continue
                te = {A.E(seg[j], seg[j+1]) for j in range(len(seg)-1)}
                adjf = [(fn, cp.faces[fn][1]) for fn in cp.faces if cp.faces[fn][0] & te]
                side = "L" if i == 0 else ("R" if i == len(segs)-1 else None)
                en = ext_name(name, side, s) if side else None
                st = (en is not None and in_S(en))
                rows.append((name, i, s, seg, adjf, side, en, st))
    return rows
 
if __name__ == "__main__":
    rows = run()
    for r in rows:
        name, i, s, seg, adjf, side, en, st = r
        tag = "STRUCT(Pi_f max)" if st else ("chain-ext not in S_all" if side else "interior (dist-2 f')")
        print(f"{name:22} seg{i} {seg!s:18} |f'|={s} adj={[a for a,_ in adjf]!s:30} ext={en} -> {tag}")
    print(Counter(("STRUCT" if r[7] else ("chainext_notinS" if r[5] else "interior")) for r in rows))