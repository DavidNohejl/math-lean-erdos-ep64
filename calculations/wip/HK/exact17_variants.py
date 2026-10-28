import calculations.wip.HK.exact17 as exact17, calculations.wip.HK.lit as lit
from calculations.wip.HK.exact17 import *
from calculations.wip.HK.omega_check import omega, parse
import copy
def make(model_name):
    def ext_sets(_):
        E={}
        for cd in CLUSTER_DATA:
            n=cd[0]
            if n not in SF_NAMES: continue
            sz=parse(n)
            base = omega(sz)[0] if (sz and model_name!="paperOmega") else set(cd[5])
            if model_name in ("true","true_no10") and n in exact17.PSEUDO:
                if not (model_name=="true_no10" and n=="(3,5)^7/3"):
                    base = omega(exact17.PSEUDO[n])[0]
            E[n]=base
        return E
    return ext_sets
labels={"paperOmega":"paper Omega, no pseudoclusters",
        "trueOmega":"true Omega for chains, NO 9/10-face pseudoclusters",
        "true_no10":"true Omega + pseudoclusters, but (3,5)^7/3 without its 10-face",
        "true":"true Omega + all pseudoclusters"}
for mode in ("paper","sole3"):
    print("\n== sub-case mode:",mode)
    for m,l in labels.items():
        exact17.ext_sets=make(m)
        tot=0; worst=None
        for name,extra in lit.subcases(mode).items():
            s=exact17.enumerate_survivors(extra,"x")
            tot+=len(s)
            for t in s:
                if worst is None or t[0]>worst[0]: worst=(t[0],name,t[1])
        print(f"  {l:62s} survivors={tot:3d}"+(f"  max total {worst[0]:.3f} in {worst[1]}: {worst[2]}" if worst else ""))
