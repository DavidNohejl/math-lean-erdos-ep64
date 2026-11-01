#!/usr/bin/env python3
"""run_all.py - rooted enumeration + leaf scoring for many (k, cluster) cases at once.
  * enumerations are cached per (cluster, e0 edge, maxl): a cluster that occurs for several k is enumerated once, and reruns resume
  * all enumeration jobs run in a process pool over every core (longest/least-known first), with a per-job time limit
  * scoring runs in the same pool; each leaf is scored twice: strict (degraded caps for all faces) and 'std3' (non-degraded caps for faces at depth>=3)
  * eps of the main large face depends on where e0 sits in its cluster (eps2.eps_main); eps of extra large faces comes from eps2.eps_run
usage: python3 run_all.py [--cases "17:5,3,9,3,5;19:5,3,9,3,5"] [--preset all|k19|k17|k14] [--maxl 2] [--jobs N] [--jobtime 120]
"""
import os, sys, re, subprocess, argparse, time, json, itertools
from fractions import Fraction as Fr
import concurrent.futures as cf
sys.path.insert(0,'.'); sys.path.insert(0,'./claude')
PRESETS={
 19:["6,3,6,5,3","5,3,9,3,5"],
 17:["6,3,6,5,3","5,3,9,3,5","6,3,6","3,9,3,5,3","3,9,3,5","9,3,5,3","9,3,5","6,3,6,6,3"],
 14:["6,3,6,5","6,3,6","6,3,6,5,3","9,3,5","10,3,5","6,3,6,6,3","3,9","3,9,3,5","3,10"]}   # corrected k=14 model (k14_v3.py): (9,3,6) has eps 0
SZ="3,5,6,7,9,10,11,12,13"
MAXL_G=2
 
def find_bin():
    for b in ("./grow_root","./grow_root.exe","./claude/grow_root"):
        if os.path.exists(b): return b
    sys.exit("grow_root binary not found (compile: g++ -O2 -std=c++17 -o grow_root grow_root.cpp)")
 
def run_task(a):
    """one grow_root invocation on one prefix: kind 'run' (search below prefix) or 'split' (list children at depth len+S)"""
    binp,base,kind,pre,S,cap,tmo=a
    d=base+".d"; os.makedirs(d,exist_ok=True)
    X="-" if pre=="" else pre
    env=dict(os.environ); env["GR_PREFIX"]=pre
    leaves=f"{d}/p_{X}.leaves"; t=time.time()
    if kind=="split":
        plen=len(pre.split(".")) if pre else 0
        env["GR_SPLIT"]=str(plen+S); env["GR_SPLITFILE"]=f"{d}/p_{X}.tmp"
    try:
        r=subprocess.run([binp,base+".spec",str(cap),SZ,str(MAXL_G),leaves,"1000000"],capture_output=True,text=True,timeout=tmo,env=env)
    except subprocess.TimeoutExpired:
        return base,pre,kind,"TIMEOUT",""
    out=r.stdout.strip().split("\n")[0] if r.stdout.strip() else ""
    if r.returncode!=0: return base,pre,kind,"ERROR",(r.stderr or out)[:200]
    if "CAP HIT" in out: return base,pre,kind,"TIMEOUT",out
    if kind=="split":
        tmp=f"{d}/p_{X}.tmp"; kids=open(tmp).read() if os.path.exists(tmp) else ""
        open(f"{d}/p_{X}.split","w").write(kids)
    else:
        open(f"{d}/p_{X}.done","w").write(out+f" wall={time.time()-t:.0f}s")
    return base,pre,kind,"ok",out
 
def pending(base,pre):
    """prefixes below `pre` that still need a 'run' (or the 'split' of an unsplit root); read from disk state"""
    d=base+".d"; X="-" if pre=="" else pre
    if os.path.exists(f"{d}/p_{X}.done"): return []
    if os.path.exists(f"{d}/p_{X}.split"):
        return [x for c in open(f"{d}/p_{X}.split").read().split() for x in pending(base,c)]
    return [pre]
 
def assemble(base):
    """concatenate all finished prefix leaf files into base.leaves and write base.done (the interface the scorer reads)"""
    d=base+".d"; nodes=0; nleaf=0; out=open(base+".leaves","w")
    def walk(pre):
        nonlocal nodes,nleaf
        X="-" if pre=="" else pre
        f=f"{d}/p_{X}.leaves"
        if os.path.exists(f): out.write(open(f).read())
        if os.path.exists(f"{d}/p_{X}.done"):
            m=re.search(r"nodes=(\d+) complete_leaves=(\d+)",open(f"{d}/p_{X}.done").read())
            if m: nodes+=int(m.group(1)); nleaf+=int(m.group(2))
        elif os.path.exists(f"{d}/p_{X}.split"):
            for c in open(f"{d}/p_{X}.split").read().split(): walk(c)
    walk(""); out.close()
    open(base+".done","w").write(f"nodes={nodes} complete_leaves={nleaf} (split enumeration)")
    return nodes,nleaf
 
def score_job(args):
    k,sizes,e,maxl,cdir=args
    import mkpatch, eps2, ub_leaf_dp as D
    from score_leaf import parse
    tag="".join(map(str,sizes)); base=f"{cdir}/{tag}_{e[0]}_{e[1]}_L{maxl}"
    cl=mkpatch.cluster(sizes)
    fidx=tuple(sorted(cl['edge_faces'][(min(e),max(e))])); em=eps2.eps_main(k,sizes,fidx)
    L=parse(base+".leaves") if os.path.exists(base+".leaves") else []
    res={}
    for name,sd in (("strict",None),("std3",3)):
        D.STD_DEPTH=sd; D.EPS_MODE='chain'
        sc=[D.analyse(l,epsL=em)[0] for l in L]
        res[name]=(float(max(sc)) if sc else 0.0, sum(1 for x in sc if x>=8))
    return k,sizes,e,len(L),str(em),res
 
def main():
    ap=argparse.ArgumentParser(); ap.add_argument("--cases"); ap.add_argument("--preset",default="k19")
    ap.add_argument("--maxl",type=int,default=2); ap.add_argument("--jobs",type=int,default=os.cpu_count()); ap.add_argument("--timeout",type=int,default=3600)
    ap.add_argument("--jobtime",type=int,default=120,help="wall-clock limit per prefix job; a job over it is split two levels deeper"); ap.add_argument("--split0",type=int,default=4); ap.add_argument("--splitstep",type=int,default=2)
    ap.add_argument("--cap",type=int,default=500000000); ap.add_argument("--cache",default="cache"); a=ap.parse_args()
    if a.cases: cases=[(int(c.split(":")[0]),tuple(int(x) for x in c.split(":")[1].split(","))) for c in a.cases.split(";")]
    else:
        ks=[19,17,14] if a.preset=="all" else [int(a.preset[1:])]
        cases=[(k,tuple(int(x) for x in c.split(","))) for k in ks for c in PRESETS[k]]
    os.makedirs(a.cache,exist_ok=True); binp=find_bin()
    import mkpatch
    uniq=sorted({s for _,s in cases})
    global MAXL_G; MAXL_G=a.maxl
    edges=[(s,e) for s in uniq for e in mkpatch.all_e0(mkpatch.cluster(s))]
    base_of=lambda s,e: f"{a.cache}/{''.join(map(str,s))}_{e[0]}_{e[1]}_L{a.maxl}"
    print(f"{len(cases)} cases, {len(uniq)} distinct clusters, {len(edges)} (cluster, edge) enumerations, {a.jobs} workers; "
          f"job time limit {a.jobtime}s, root split depth {a.split0}, re-split step {a.splitstep}",flush=True)
    
    bad=set(); t0=time.time(); nsplit=0
    ex=cf.ProcessPoolExecutor(a.jobs)

    # Process each edge sequentially to avoid flooding the task queue
    for s, e in edges:
        base = base_of(s, e)
        if os.path.exists(base + ".done"):
            print(f"  [Cached] {s} edge {e} already done.", flush=True)
            continue

        print(f"\n--- Processing {s} edge {e} ---", flush=True)
        if not os.path.exists(base + ".spec"):
            mkpatch.write_spec(mkpatch.cluster(s), e, base + ".spec", 3)

        edge_inflight = {}
        edge_todo = {}

        def submit_edge(pre):
            if (base, pre) in edge_inflight: return
            X = "-" if pre == "" else pre
            unsplit_root = (pre == "" and not os.path.exists(f"{base}.d/p_-.split"))
            kind = "split" if unsplit_root else "run"
            tmo = a.jobtime if kind == "run" else max(a.jobtime, 600)
            edge_inflight[(base, pre)] = ex.submit(run_task, (binp, base, kind, pre, a.split0, a.cap, tmo))
            edge_todo[(base, pre)] = kind

        for pre in pending(base, ""):
            submit_edge(pre)

        while edge_inflight:
            done, _ = cf.wait(list(edge_inflight.values()), timeout=60, return_when=cf.FIRST_COMPLETED)
            for key in [k for k, f in edge_inflight.items() if f in done]:
                f = edge_inflight.pop(key)
                b, pre = key
                _, _, kind, st, info = f.result()
                edge_todo.pop(key)
                
                if st == "TIMEOUT" and kind == "run":
                    plen = len(pre.split(".")) if pre else 0
                    edge_inflight[(b, pre)] = ex.submit(run_task, (binp, b, "split", pre, a.splitstep, a.cap, max(a.jobtime, 600)))
                    edge_todo[(b, pre)] = "split"
                    nsplit += 1
                    continue
                if st != "ok":
                    bad.add((s, e))
                    print(f"  !! {s} edge {e} prefix '{pre}' {kind}: {st} {info}", flush=True)
                    continue
                for p in pending(base, ""):
                    submit_edge(p)

        if pending(base, ""):
            bad.add((s, e))
            print(f"  !! {s} edge {e}: INCOMPLETE ({len(pending(base,''))} prefixes unfinished)", flush=True)
        else:
            n, l = assemble(base)
            print(f"  -> enumerated {s} edge {e}: {n} nodes, {l} leaves", flush=True)

    print(f"\nAll enumerations finished in {time.time()-t0:.0f}s. Starting scoring phase...")
    
    if True:
        sj=[(k,s,e,a.maxl,a.cache) for k,s in cases for e in mkpatch.all_e0(mkpatch.cluster(s)) if (s,e) not in bad]
        rows={}
        for k,s,e,nl,em,res in ex.map(score_job,sj,chunksize=1): rows.setdefault((k,s),[]).append((e,nl,em,res))
    
    summary=[]
    for (k,s),rs in sorted(rows.items()):
        print(f"\n=== k={k} cluster {s}  (strict = degraded caps everywhere; std3 = non-degraded caps for faces at depth>=3)")
        print(f"{'e0':<10}{'leaves':>7}{'eps_main':>9}{'strict':>8}{'>=8':>5}{'std3':>8}{'>=8':>5}")
        for e,nl,em,res in sorted(rs):
            print(f"{str(e):<10}{nl:>7}{em:>9}{res['strict'][0]:>8.2f}{res['strict'][1]:>5}{res['std3'][0]:>8.2f}{res['std3'][1]:>5}")
        inc=[(s2,e) for (s2,e) in bad if s2==s]
        ws=max(r[3]['strict'][0] for r in rs); w3=max(r[3]['std3'][0] for r in rs)
        ns=sum(r[3]['strict'][1] for r in rs); n3=sum(r[3]['std3'][1] for r in rs)
        status="INCOMPLETE" if inc else ("CLOSED(strict)" if ns==0 else ("CLOSED(std3 only)" if n3==0 else "OPEN"))
        print(f"  -> worst strict {ws:.2f}, worst std3 {w3:.2f}; {status}"+(f"; {len(inc)} edge(s) unfinished" if inc else ""))
        summary.append(dict(k=k,cluster=list(s),worst_strict=ws,worst_std3=w3,open_strict=ns,open_std3=n3,incomplete=len(inc),status=status))
    
    json.dump(summary,open("summary.json","w"),indent=1)
    print("\nSUMMARY"); 
    for r in summary: print(f"  k={r['k']:<3}{str(tuple(r['cluster'])):<20}{r['status']:<20} strict {r['worst_strict']:.2f}  std3 {r['worst_std3']:.2f}")

if __name__=="__main__": main()