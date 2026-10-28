import collections, sys
import calculations.wip.HK.exact_exempt as X, calculations.wip.HK.exempt_cluster as ex, calculations.wip.HK.lit as lit
from calculations.wip.HK.omega_check import build
from calculations.wip.HK.slack_per_cluster import analyse
# 1. which edges give which Omega' for (5,3,9,3,5)
sz=(5,3,9,3,5)
adj,s,t,Xs=build(sz)
full,res=analyse(sz)
print("(5,3,9,3,5) Omega =",sorted(full))
byOm=collections.defaultdict(list)
for e,S in res.items():
    if S!=full: byOm[tuple(sorted(S))].append(e)
for om,es in sorted(byOm.items()): print(f"  Omega'={list(om)}  <- {len(es)} edge(s):",es)
print("variants used in IP:",[(n,sorted(c[5])) for c in ex.CLUSTER_DATA for n in [c[0]] if n.startswith('(5,3,9,3,5)*')])
# 2. all survivors, k=17 and 19, grouped by the degraded type
for k in (17,19):
    cases = ({n:ex.augment(e) for n,e in lit.subcases("paper").items()} if k==17 else
             {"eq23":[({**{"(3,5)^8/3":1},**{s2:1 for s2 in ex.STAR["(3,5)^8/3"]}},None,1)]})
    cnt=collections.Counter(); allv=[]
    for name,extra in cases.items():
        surv,_=X.run(k,extra,True)
        for T,c,vs in surv:
            st=[n for n in c if "*" in n]
            cnt[st[0].split("*")[0] if st else "none"]+=1
            allv.append((T,name,c,vs))
    print(f"\nk={k}: survivors by degraded type:",dict(cnt))
    allv.sort(key=lambda r:-r[0])
    for T,name,c,vs in allv[:8]: print(f"   {T:.3f} [{name.split()[0]}] {c} Vs={vs}")
