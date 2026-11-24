import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.abspath(os.path.join(_HERE, "..", "ilp")))
import hk_exact as H, ilps, geom
 
def make_extra(k, use_F, report=None):
    data={c[0]:c for c in ilps.CLUSTER_DATA}; out=[]
    for y,(cy,gy) in H.PSEUDO_CHAINS.items():
        sy=[(s,False) for s in cy]
        for xname,cd in data.items():
            if xname in H.PSEUDO_CHAINS or xname=="(3)^4/3" or not (cd[3] if use_F else cd[2]): continue
            sx=geom.parse(xname)
            if sx is None: continue
            for tag,spx in (("L",sy+sx),("R",sy+list(reversed(sx)))):
                try: bad=geom.forbidden(spx)
                except (ValueError,AssertionError): continue      # impossible in a cubic graph
                if bad:
                    if report is not None: report.append((y,xname,tag)); 
                    continue
                om=geom.omega(spx)|set(cd[5])|H.chain_omega(cy)
                out.append(H.Type(f"[{y}>{xname}{tag}]",data[y][1]+cd[1],data[y][6]+cd[6],True,om,{y:1,xname:1} if y!=xname else {y:2}))
    return out
 
if __name__=="__main__":
    _tools = os.path.abspath(os.path.join(_HERE, "..", "..", "tools"))
    if _tools not in sys.path: sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress
    rep=[]; ex=make_extra(20,False,rep)
    print("pair types kept:",len(ex)," rejected (own 2^m cycle in patch):",len(rep))
    print(f"{'k':>3} {'target':>6} {'base':>9} {'ext3':>9} {'delta':>7}  witness")
    ks = list(range(17, 31))
    with DiscordProgress("ext3 (k=17..30)", total=len(ks), unit="k-values") as dp:
        all_ok = True
        for i, k in enumerate(ks, 1):
            uf=k in (17,18)
            b,_=H.max_total(k,[],uf)
            e,ew=H.max_total(k,[],uf,extra_types=lambda kk,u: make_extra(kk,u))
            all_ok &= (float(e) <= k - 4 + 1e-9)
            print(f"{k:3d} {k-4:6d} {float(b):9.4f} {float(e):9.4f} {float(e-b):7.4f}  {ew if e!=b else ''}",flush=True)
            dp.update(i, detail=f"k={k} target={k-4} ext3={float(e):.4f}")
        dp.finish(f"k=17..30 all<=k-4: {all_ok}", ok=all_ok)