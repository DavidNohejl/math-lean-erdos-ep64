import io, contextlib, collections, json
from fractions import Fraction as Fr
with contextlib.redirect_stdout(io.StringIO()):
    import model_exact2 as M
    from calculations.wip.HK.omega_check import parse
X=M.X
def sizes(n):
    b=n.split("*")[0]; return M.PSEUDO.get(b) or parse(b)
tab={}
for k in (14,17,19):
    with contextlib.redirect_stdout(io.StringIO()):
        if k==17:
            surv=[]
            for name,extra in M.lit.subcases("paper").items():
                s,_=X.run(k,M.augment(extra),True); surv+=s
        elif k==19:
            d={"(3,5)^8/3":1}
            for s in M.STAR.get("(3,5)^8/3",[]): d[s]=1
            surv,_=X.run(k,[(d,None,1)],True)
        else: surv,_=X.run(k,[],True)
    for t,c,rem in surv:
        eps=Fr(t)-(k-4) if not isinstance(t,Fr) else t-(k-4)
        stars=[n for n in c if "*" in n]
        for n in stars:
            key=(k,tuple(sizes(n) or ()),n.split("*")[0],n)
            tab[key]=max(tab.get(key,Fr(-99)),eps)
        if len(stars)>1: print("multi-star survivor",k,stars,float(eps))
rows=sorted(tab.items())
for (k,sz,b,n),e in rows: print(k,sz,n,float(e))
json.dump([[k,list(sz),b,n,str(e)] for (k,sz,b,n),e in rows],open("eps_table.json","w"))
