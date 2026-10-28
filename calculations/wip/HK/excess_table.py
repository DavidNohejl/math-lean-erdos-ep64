import sys, time
import calculations.wip.HK.exact_exempt as X, calculations.wip.HK.exempt_cluster as ex, calculations.wip.HK.lit as lit
def excess(k, degrade, limit=3*10**6):
    if k in (17, 18):
        cases = {n: (ex.augment(e) if degrade else e) for n, e in lit.subcases("paper").items()}
    elif k == 19:
        d = {"(3,5)^8/3": 1}
        if degrade:
            for s in ex.STAR.get("(3,5)^8/3", []): d[s] = 1
        cases = {"eq23": [(d, None, 1)]}
    else:
        cases = {"none": []}
    best = None; nsurv = 0
    for name, extra in cases.items():
        surv, nodes = X.run(k, extra, degrade, limit=limit)
        nsurv += len(surv)
        if surv and (best is None or surv[0][0] > best[0]): best = (surv[0][0], name, surv[0][1])
    return nsurv, best
t0 = time.time()
print(f"{'k':>3} {'thr':>4} | {'std surv':>8} | {'deg surv':>8} {'max total':>9} {'excess':>7}  worst")
for k in [int(a) for a in sys.argv[1:]]:
    try:
        s0, _ = excess(k, False)
        s1, b = excess(k, True)
        ex_ = (b[0] - (k - 4)) if b else 0.0
        print(f"{k:3d} {k-4:4d} | {s0:8d} | {s1:8d} {(b[0] if b else float('nan')):9.3f} {max(ex_,0):7.3f}  {b[2] if b else ''}   [{time.time()-t0:.0f}s]", flush=True)
    except RuntimeError as e:
        print(f"{k:3d} search limit hit ({e})", flush=True)