import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.abspath(os.path.join(_HERE, "..", "ilp")))
import hk_exact as H, ilps, geom

def make_extra(k, use_F, report=None):
    data={c[0]:c for c in ilps.CLUSTER_DATA}; out=[]
    for y,(cy,gy) in H.PSEUDO_CHAINS.items():
        sy=[(s,False) for s in cy]
        cands=[]
        for xname,cd in data.items():
            if xname in H.PSEUDO_CHAINS or xname=="(3)^4/3": continue
            if xname in geom.STACK:                       # underlined types, incl. inactive beta types (pessimistic: counted active)
                rest,cap=geom.STACK[xname]
                cands.append((xname,cd,{"pre":sy,"rest":rest,"cap":cap},{"pre":list(reversed(rest)),"rest":list(reversed(sy)),"cap":cap}))
                continue
            if not (cd[3] if use_F else cd[2]): continue
            sx=geom.parse(xname)
            if sx is None: continue                       # (6^656_6),(6^6_5^6_6): Omega={0}, cannot help a pair
            cands.append((xname,cd,sy+sx,sy+list(reversed(sx))))
        for xname,cd,spL,spR in cands:
            for tag,sp in (("L",spL),("R",spR)):
                try: bad=geom.forbidden(sp)
                except (ValueError,AssertionError): continue
                if bad:
                    if report is not None: report.append((y,xname,tag))
                    continue
                om=geom.omega(sp)|set(cd[5])|H.chain_omega(cy)
                out.append(H.Type(f"[{y}>{xname}{tag}]",data[y][1]+cd[1],data[y][6]+cd[6],True,om,{y:1,xname:1} if y!=xname else {y:2}))
    return out

if __name__=="__main__":
    _tools = os.path.abspath(os.path.join(_HERE, "..", "..", "tools"))
    if _tools not in sys.path: sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress
    rep=[]; ex=make_extra(20,False,rep)
    stack=[t for t in ex if any(n in geom.STACK for n in t.comps)]
    print("pair types kept:",len(ex)," of which with underlined types:",len(stack)," rejected:",len(rep))
    print(f"{'k':>3} {'target':>6} {'base':>9} {'ext4':>9} {'delta':>7}  witness")
    ks = list(range(17, 31))
    with DiscordProgress("ext4 (k=17..30)", total=len(ks), unit="k-values") as dp:
        all_ok = True
        for i, k in enumerate(ks, 1):
            uf=k in (17,18)
            b,_=H.max_total(k,[],uf)
            e,ew=H.max_total(k,[],uf,extra_types=lambda kk,u: make_extra(kk,u))
            all_ok &= (float(e) <= k - 4 + 1e-9)
            print(f"{k:3d} {k-4:6d} {float(b):9.4f} {float(e):9.4f} {float(e-b):7.4f}  {ew if e!=b else ''}",flush=True)
            dp.update(i, detail=f"k={k} target={k-4} ext4={float(e):.4f}")
        dp.finish(f"k=17..30 all<=k-4: {all_ok}", ok=all_ok)