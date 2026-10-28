import io, contextlib, json
with contextlib.redirect_stdout(io.StringIO()):
    import model_exact2 as M
    import calculations.wip.HK.ilps as ilps, calculations.wip.HK.exempt_cluster as ex
    from calculations.wip.HK.omega_check import omega, parse
    from reroute import detours
    from calculations.wip.HK.where_e0 import face_map
rows=json.load(open("eps_table.json")); cd={c[0]:c for c in ilps.CLUSTER_DATA}
loc={}   # variant name -> set of face-index tuples
for n,names in M.STAR.items():
    sz=M.PSEUDO.get(n) or parse(n); dt=detours(sz); fm=face_map(sz); full=frozenset(omega(sz)[0])
    om2name={frozenset(cd[nm][5]):nm for nm in names}
    for e in fm:
        if e[0][0]=="x" and e[1][0]=="x": continue
        om=frozenset(w for w,es in dt if e not in es)
        if om in om2name: loc.setdefault(om2name[om],set()).add(tuple(sorted(fm[e])))
out=[]
for k,sz,base,name,e in rows:
    out.append(dict(k=k,sizes=sz,base=base,name=name,eps=e,pseudo=base in ex.PSEUDO,locs=sorted(map(list,loc[name]))))
    print(k,sz,name,e[:6],"PSEUDO" if base in ex.PSEUDO else "",sorted(loc[name]))
json.dump(out,open("eps_loc.json","w"))
