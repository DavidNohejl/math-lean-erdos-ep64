import sys, os, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_v2 as A, mkspec
SIZES = "3,5,6,7,9,10,11,12,13"
def cases():
    out = []
    for name, cp, sizes in A.clusters():
        segs = cp.segments()
        for i, seg in enumerate(segs):
            for s in sizes:
                if cp.reason_impossible(seg, s): continue
                dfp = 1 if i in (0, len(segs)-1) else 2
                if cp.cert(seg, s, dfp): continue
                out.append((name, i, s, seg, dfp))
    return out
if __name__ == "__main__":
    R = int(sys.argv[1]); maxls = [int(x) for x in sys.argv[2].split(",")]; cap = sys.argv[3]
    for name, i, s, seg, dfp in cases():
        spec = f"specs/{re.sub(r'[^0-9a-z]+','_',name)}_{i}_{s}_R{R}.spec"; os.makedirs("specs", exist_ok=True)
        mkspec.build_spec(name, i, s, R, spec)
        res = []
        for ml in maxls:
            r = subprocess.run(["./grow_root", spec, cap, SIZES, str(ml)], capture_output=True, text=True, timeout=3000).stdout.strip()
            m = re.search(r"nodes=(\d+)( \(CAP HIT\))? complete_leaves=(\d+)", r)
            res.append(f"L{ml}:" + ("IMPOSSIBLE" if "impossible" in r else (m.group(3) + ("+CAP" if m.group(2) else "")) ))
        print(f"{name:22} seg{i} |f'|={s} dfp={dfp} {seg!s:20}", " ".join(res), flush=True)
 
 
def adj_cases(R, maxls, cap):
    """interior-segment cases with f' ALSO adjacent to f (one outer edge of f' lies on f; dual triangle f, F_i, f')."""
    for name, i, s, seg, dfp in cases():
        if dfp != 2: continue
        te = len(seg) - 1; outer = s - te
        for j in range(outer):
            spec = f"specs/adj_{re.sub(r'[^0-9a-z]+','_',name)}_{i}_{s}_{j}_R{R}.spec"
            try:
                mkspec.build_spec(name, i, s, R, spec, fedge=j)
            except AssertionError as e:
                print(name, i, s, j, "spec invalid:", e); continue
            res = []
            for ml in maxls:
                r = subprocess.run(["./grow_root", spec, cap, SIZES, str(ml)], capture_output=True, text=True, timeout=3000).stdout.strip()
                m = re.search(r"nodes=(\d+)( \(CAP HIT\))? complete_leaves=(\d+)", r)
                res.append(f"L{ml}:" + ("IMPOSSIBLE" if "impossible" in r else (m.group(3) + ("+CAP" if m.group(2) else ""))))
            print(f"{name:14} seg{i} |f'|={s} fedge={j}", " ".join(res), flush=True)
 