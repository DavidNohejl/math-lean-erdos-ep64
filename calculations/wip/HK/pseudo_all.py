import copy, sys
import calculations.wip.HK.ilps_gemini as ilps_gemini
from calculations.wip.HK.ilps_gemini import CLUSTER_DATA, IDX, solve_for_k, POWERS_OF_2, TOL
PSEUDO={"(3)^3/2":7,"(3)^7/5":8,"(3,5)^8/3":7,"(3)^4/3":11,"(3,5)^7/3":8}
def setM(n,v):
    i=IDX[n]; t=list(CLUSTER_DATA[i]); t[4]=v; CLUSTER_DATA[i]=tuple(t)
mode=sys.argv[1] if len(sys.argv)>1 else "paper"
for n,v in PSEUDO.items(): setM(n,v)
for slack in (0,1):
    bad=[]
    for k in range(14,72):
        if k in POWERS_OF_2: continue
        v,w,c=solve_for_k(k,mode,slack=slack)
        if 4-k+v>TOL: bad.append((k,round(v,3),c,w['clusters'] if w else None))
    print(f"mode={mode} slack={slack}: failing k =",[(b[0],b[1]) for b in bad])
    for b in bad: print("    ",b)
