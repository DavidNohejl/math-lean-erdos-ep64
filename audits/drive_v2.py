import sys, os, subprocess, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_v2 as A, mkspec_v2 as mkspec

def _grow_root_bin():
    for c in ("./grow_root", "./grow_root.exe",
              os.path.join(HERE, "..", "calculations", "rooted", "grow_root.exe"),
              os.path.join(HERE, "..", "calculations", "rooted", "grow_root")):
        if os.path.exists(c):
            return c
    return "./grow_root"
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
    _tools = os.path.abspath(os.path.join(HERE, "..", "tools"))
    if _tools not in sys.path: sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    R = int(sys.argv[1]); maxls = [int(x) for x in sys.argv[2].split(",")]; cap = sys.argv[3]
    all_cases = cases()
    with DiscordProgress(f"drive_v2 (R={R}, L={sys.argv[2]})", total=len(all_cases), unit="cases") as dp:
        for idx, (name, i, s, seg, dfp) in enumerate(all_cases, 1):
            spec = f"specs/{re.sub(r'[^0-9a-z]+','_',name)}_{i}_{s}_R{R}.spec"; os.makedirs("specs", exist_ok=True)
            mkspec.build_spec(name, i, s, R, spec)
            res = []
            for ml in maxls:
                r = subprocess.run([_grow_root_bin(), spec, cap, SIZES, str(ml)], capture_output=True, text=True, timeout=3000).stdout.strip()
                m = re.search(r"nodes=(\d+)( \(CAP HIT\))? complete_leaves=(\d+)", r)
                res.append(f"L{ml}:" + ("IMPOSSIBLE" if "impossible" in r else (m.group(3) + ("+CAP" if m.group(2) else "")) ))
            print(f"{name:22} seg{i} |f'|={s} dfp={dfp} {seg!s:20}", " ".join(res), flush=True)
            dp.update(idx, detail=f"{name} seg{i} |f'|={s}: {' '.join(res)}")
        dp.finish(f"Finished {len(all_cases)} audit cases (R={R})", ok=True)
 
 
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
                r = subprocess.run([_grow_root_bin(), spec, cap, SIZES, str(ml)], capture_output=True, text=True, timeout=3000).stdout.strip()
                m = re.search(r"nodes=(\d+)( \(CAP HIT\))? complete_leaves=(\d+)", r)
                res.append(f"L{ml}:" + ("IMPOSSIBLE" if "impossible" in r else (m.group(3) + ("+CAP" if m.group(2) else ""))))
            print(f"{name:14} seg{i} |f'|={s} fedge={j}", " ".join(res), flush=True)
 