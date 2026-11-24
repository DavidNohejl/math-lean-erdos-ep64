#!/usr/bin/env python3
"""run_all.py - rooted enumeration + leaf scoring for many (k, cluster) cases at once."""
import os, sys, re, subprocess, argparse, time, json
from collections import deque
from fractions import Fraction as Fr
import concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
sys.path.insert(0, HERE)
sys.path.insert(0, TOOLS)

from discord_progress import DiscordProgress

PRESETS = {
    19: ["6,3,6,5,3", "5,3,9,3,5"],
    17: ["6,3,6,5,3", "5,3,9,3,5", "6,3,6", "3,9,3,5,3", "3,9,3,5", "9,3,5,3", "9,3,5", "6,3,6,6,3"],
    14: ["6,3,6,5", "6,3,6", "6,3,6,5,3", "9,3,5", "10,3,5", "6,3,6,6,3", "3,9", "3,9,3,5", "3,10"]
}
SZ = "3,5,6,7,9,10,11,12,13"
MAXL_G = 2


def find_bin():
    for b in (
        os.path.join(HERE, "grow_root_fast.exe"), os.path.join(HERE, "grow_root_fast"),
        os.path.join(HERE, "grow_root.exe"), os.path.join(HERE, "grow_root"),
        "./grow_root_fast.exe", "./grow_root_fast",
        "./grow_root.exe", "./grow_root",
    ):
        if os.path.exists(b):
            return os.path.abspath(b)
    sys.exit("grow_root binary not found (compile: g++ -O2 -std=c++17 -o grow_root grow_root.cpp)")


def run_task(a):
    """One grow_root invocation on one prefix: kind 'run' or 'split'."""
    binp, base, kind, pre, S, cap, tmo = a
    d = base + ".d"
    X = "-" if pre == "" else pre
    leaves = f"{d}/p_{X}.leaves"
    tmp = f"{d}/p_{X}.tmp"
    t = time.time()

    env = os.environ.copy()
    env["GR_PREFIX"] = pre
    if kind == "split":
        plen = len(pre.split(".")) if pre else 0
        env["GR_SPLIT"] = str(plen + S)
        env["GR_SPLITFILE"] = tmp
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass
    else:
        env.pop("GR_SPLIT", None)
        env.pop("GR_SPLITFILE", None)

    cmd = [binp, base + ".spec", str(cap), SZ, str(MAXL_G), leaves, "1000000"]

    try:
        p = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=env
        )
        stdout, stderr = p.communicate(timeout=tmo)
    except subprocess.TimeoutExpired:
        if os.name == "nt":
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], capture_output=True)
        else:
            p.kill()
        try:
            p.communicate(timeout=2)
        except Exception:
            pass
        return base, pre, kind, "TIMEOUT", f"wall>{tmo}s"
    except Exception as ex:
        return base, pre, kind, "ERROR", f"spawn_exc: {ex}"

    out = stdout.strip().split("\n")[0] if stdout and stdout.strip() else ""
    err = stderr.strip() if stderr and stderr.strip() else ""

    if p.returncode != 0:
        rc_hex = hex(p.returncode & 0xFFFFFFFF)
        return base, pre, kind, "ERROR", f"rc={p.returncode} ({rc_hex}) {(err or out)[:160]}"

    if "CAP HIT" in out:
        return base, pre, kind, "TIMEOUT", out

    if kind == "split":
        if not os.path.exists(tmp):
            return base, pre, kind, "ERROR", f"split missing .tmp (out={out})"
        kids = open(tmp).read()
        open(f"{d}/p_{X}.split", "w").write(kids)
        try:
            os.remove(tmp)
        except OSError:
            pass
        return base, pre, kind, "ok", kids
    else:
        open(f"{d}/p_{X}.done", "w").write(out + f" wall={time.time()-t:.1f}s")
        return base, pre, kind, "ok", out


def pending(base, pre=""):
    """Fast in-memory directory scan of prefixes below `pre` that still need work."""
    d = base + ".d"
    if not os.path.exists(d):
        return [pre]
    files = set(os.listdir(d))

    def _walk(p):
        X = "-" if p == "" else p
        if f"p_{X}.done" in files:
            return []
        if f"p_{X}.split" in files:
            try:
                children = open(f"{d}/p_{X}.split").read().split()
            except OSError:
                return [p]
            res = []
            for c in children:
                res.extend(_walk(c))
            return res
        return [p]

    return _walk(pre)


def assemble(base):
    """Concatenate all finished prefix leaf files into base.leaves and write base.done."""
    d = base + ".d"
    files = set(os.listdir(d)) if os.path.exists(d) else set()
    nodes = 0
    nleaf = 0
    with open(base + ".leaves", "w") as out:
        def walk(pre):
            nonlocal nodes, nleaf
            X = "-" if pre == "" else pre
            lf = f"p_{X}.leaves"
            df = f"p_{X}.done"
            sf = f"p_{X}.split"
            if lf in files:
                out.write(open(f"{d}/{lf}").read())
            if df in files:
                m = re.search(r"nodes=(\d+) complete_leaves=(\d+)", open(f"{d}/{df}").read())
                if m:
                    nodes += int(m.group(1))
                    nleaf += int(m.group(2))
            elif sf in files:
                for c in open(f"{d}/{sf}").read().split():
                    walk(c)
        walk("")
    open(base + ".done", "w").write(f"nodes={nodes} complete_leaves={nleaf} (split enumeration)")
    return nodes, nleaf


def score_job(args):
    k, sizes, e, maxl, cdir = args
    import mkpatch, eps2, ub_leaf_dp as D
    from score_leaf import parse
    tag = "".join(map(str, sizes))
    base = f"{cdir}/{tag}_{e[0]}_{e[1]}_L{maxl}"
    cl = mkpatch.cluster(sizes)
    fidx = tuple(sorted(cl['edge_faces'][(min(e), max(e))]))
    em = eps2.eps_main(k, sizes, fidx)
    L = parse(base + ".leaves") if os.path.exists(base + ".leaves") else []
    res = {}
    for name, sd in (("strict", None), ("std3", 3)):
        D.STD_DEPTH = sd
        D.EPS_MODE = 'chain'
        sc = [D.analyse(l, epsL=em)[0] for l in L]
        res[name] = (float(max(sc)) if sc else 0.0, sum(1 for x in sc if x >= 8))
    return k, sizes, e, len(L), str(em), res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases")
    ap.add_argument("--preset", default="k19")
    ap.add_argument("--maxl", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--jobtime", type=int, default=120)
    ap.add_argument("--split0", type=int, default=4)
    ap.add_argument("--splitstep", type=int, default=2)
    ap.add_argument("--cap", type=int, default=500000000)
    ap.add_argument("--cache", default="cache")
    a = ap.parse_args()

    if a.cases:
        cases = [(int(c.split(":")[0]), tuple(int(x) for x in c.split(":")[1].split(","))) for c in a.cases.split(";")]
    else:
        ks = [19, 17, 14] if a.preset == "all" else [int(a.preset[1:])]
        cases = [(k, tuple(int(x) for x in c.split(","))) for k in ks for c in PRESETS[k]]

    os.makedirs(a.cache, exist_ok=True)
    binp = find_bin()
    import mkpatch
    uniq = sorted({s for _, s in cases})
    global MAXL_G
    MAXL_G = a.maxl
    edges = [(s, e) for s in uniq for e in mkpatch.all_e0(mkpatch.cluster(s))]
    base_of = lambda s, e: f"{a.cache}/{''.join(map(str, s))}_{e[0]}_{e[1]}_L{a.maxl}"

    print(f"{len(cases)} cases, {len(uniq)} distinct clusters, {len(edges)} (cluster, edge) enumerations, {a.jobs} workers; "
          f"job time limit {a.jobtime}s, root split depth {a.split0}, re-split step {a.splitstep}", flush=True)

    bad = set()
    t0 = time.time()
    nsplit = 0
    ex = cf.ProcessPoolExecutor(a.jobs)

    # ---- live status file (read by monitor.ps1); written atomically every ~2 s ----
    status_path = os.path.join(a.cache, "status.json")
    todo_edges = [(s_, e_) for s_, e_ in edges if not os.path.exists(base_of(s_, e_) + ".done")]
    init_pending = {base_of(s_, e_): len(pending(base_of(s_, e_), "")) for s_, e_ in todo_edges}
    ST = dict(phase="enumerating", started=t0, jobs=a.jobs, jobtime=a.jobtime, split0=a.split0, splitstep=a.splitstep,
              edges_total=len(edges), edges_done=len(edges) - len(todo_edges), current_edge="",
              pending_edge=0, pending_later=sum(init_pending.values()), running=0, queued=0,
              runs_ok=0, splits_ok=0, timeouts_run=0, timeouts_split=0, errors=0)
    dp = DiscordProgress(f"runall_v4 (L={a.maxl}, {len(edges)} edges)", total=len(edges),
                         detail=f"{len(todo_edges)} edges to run, {a.jobs} workers", unit="edges")
    dp.start()
    def write_status(**kw):
        ST.update(kw); ST["ts"] = time.time(); ST["elapsed"] = ST["ts"] - t0
        try:
            tmp = status_path + ".tmp"
            with open(tmp, "w") as fh:
                json.dump(ST, fh)
            os.replace(tmp, status_path)
        except OSError:
            pass          # reader may hold the file open; try again next time
        dp.update(
            done=ST["edges_done"],
            total=ST["edges_total"],
            detail=(f"Phase: `{ST['phase']}` | Edge: `{ST['current_edge'] or '-'}` | "
                    f"Active: {ST['running']} Queued: {ST['queued']} | "
                    f"Runs OK: {ST['runs_ok']} Splits: {ST['splits_ok']} Errors: {ST['errors']}"),
        )
    write_status()
    last_status = 0.0

    for s, e in edges:
        base = base_of(s, e)
        if os.path.exists(base + ".done"):
            print(f"  [Cached] {s} edge {e} already done.", flush=True)
            continue

        os.makedirs(base + ".d", exist_ok=True)
        if not os.path.exists(base + ".spec"):
            mkpatch.write_spec(mkpatch.cluster(s), e, base + ".spec", 3)

        todo_list = pending(base, "")
        ST["pending_later"] -= init_pending.get(base, 0)
        ST["current_edge"] = f"{s} edge {e}"
        write_status(pending_edge=len(todo_list))
        print(f"\n--- Processing {s} edge {e} ({len(todo_list)} pending prefixes) ---", flush=True)

        # Bounded work queue: only submit up to 2 * jobs at a time so splits run IMMEDIATELY
        work_queue = deque()
        queued_or_inflight = set()
        edge_inflight = {}

        for pre in todo_list:
            unsplit_root = (pre == "" and not os.path.exists(f"{base}.d/p_-.split"))
            kind = "split" if unsplit_root else "run"
            step = a.split0 if unsplit_root else a.splitstep
            work_queue.append((pre, kind, step))
            queued_or_inflight.add((pre, kind))

        def pump_queue():
            while work_queue and len(edge_inflight) < a.jobs * 2:
                pre, kind, step = work_queue.popleft()
                tmo = a.jobtime if kind == "run" else max(a.jobtime * 2, 600)
                fut = ex.submit(run_task, (binp, base, kind, pre, step, a.cap, tmo))
                edge_inflight[fut] = (pre, kind, step)

        pump_queue()
        last_report = time.time()
        ok_runs = 0
        ok_splits = 0

        while edge_inflight or work_queue:
            pump_queue()
            done, _ = cf.wait(list(edge_inflight.keys()), timeout=1, return_when=cf.FIRST_COMPLETED)
            for fut in done:
                pre, kind, step = edge_inflight.pop(fut)
                queued_or_inflight.discard((pre, kind))
                _, _, _, st, info = fut.result()

                if st == "TIMEOUT" and kind == "run":
                    ST["timeouts_run"] += 1
                    plen = len(pre.split(".")) if pre else 0
                    if (pre, "split") not in queued_or_inflight:
                        # Push split to the FRONT of the queue so it executes immediately!
                        work_queue.appendleft((pre, "split", a.splitstep))
                        queued_or_inflight.add((pre, "split"))
                        nsplit += 1
                        print(f"  [Timeout -> Queue Split #{nsplit}] Depth {plen}->{plen+a.splitstep}: {pre}", flush=True)
                    continue

                if st == "TIMEOUT" and kind == "split":
                    ST["timeouts_split"] += 1
                if st == "TIMEOUT" and kind == "split" and step > 1:
                    # the split itself was too slow: retry it shallower instead of abandoning the edge
                    ns = max(1, step - 2)
                    work_queue.appendleft((pre, "split", ns))
                    queued_or_inflight.add((pre, "split"))
                    nsplit += 1
                    print(f"  [Split timeout -> retry depth +{ns}] prefix '{pre}'", flush=True)
                    continue

                if st == "ok":
                    if kind == "split":
                        ok_splits += 1
                        ST["splits_ok"] += 1
                        children = info.split()
                        print(f"  [Split Saved #{ok_splits}] {pre} -> {len(children)} children", flush=True)
                        # Push children to FRONT (depth-first) so subtrees finish quickly
                        for c in reversed(children):
                            if (c, "run") not in queued_or_inflight:
                                work_queue.appendleft((c, "run", a.splitstep))
                                queued_or_inflight.add((c, "run"))
                    else:
                        ok_runs += 1
                        ST["runs_ok"] += 1
                else:
                    bad.add((s, e))
                    ST["errors"] += 1
                    print(f"  !! {s} edge {e} prefix '{pre}' {kind}: {st} {info}", flush=True)

            if time.time() - last_status >= 2:
                last_status = time.time()
                write_status(running=len(edge_inflight), queued=len(work_queue),
                             pending_edge=len(work_queue) + len(edge_inflight))
            if time.time() - last_report >= 10:
                print(f"  [Heartbeat] Active: {len(edge_inflight)} | Queued: {len(work_queue)} | "
                      f"Done Runs: {ok_runs} | Saved Splits: {ok_splits}", flush=True)
                last_report = time.time()

        rem = pending(base, "")
        if rem:
            bad.add((s, e))
            print(f"  !! {s} edge {e}: INCOMPLETE ({len(rem)} prefixes unfinished)", flush=True)
        else:
            n, l = assemble(base)
            print(f"  -> enumerated {s} edge {e}: {n} nodes, {l} leaves", flush=True)
            write_status(edges_done=ST["edges_done"] + 1, pending_edge=0, running=0, queued=0)

    write_status(phase="scoring", current_edge="", pending_edge=0, pending_later=0, running=0, queued=0)
    print(f"\nAll enumerations finished in {time.time()-t0:.0f}s. Starting scoring phase...")

    sj = [(k, s, e, a.maxl, a.cache) for k, s in cases for e in mkpatch.all_e0(mkpatch.cluster(s)) if (s, e) not in bad]
    rows = {}
    for k, s, e, nl, em, res in ex.map(score_job, sj, chunksize=1):
        rows.setdefault((k, s), []).append((e, nl, em, res))

    summary = []
    for (k, s), rs in sorted(rows.items()):
        print(f"\n=== k={k} cluster {s}  (strict = degraded caps everywhere; std3 = non-degraded caps for faces at depth>=3)")
        print(f"{'e0':<10}{'leaves':>7}{'eps_main':>9}{'strict':>8}{'>=8':>5}{'std3':>8}{'>=8':>5}")
        for e, nl, em, res in sorted(rs):
            print(f"{str(e):<10}{nl:>7}{em:>9}{res['strict'][0]:>8.2f}{res['strict'][1]:>5}{res['std3'][0]:>8.2f}{res['std3'][1]:>5}")
        inc = [(s2, e) for (s2, e) in bad if s2 == s]
        ws = max(r[3]['strict'][0] for r in rs)
        w3 = max(r[3]['std3'][0] for r in rs)
        ns = sum(r[3]['strict'][1] for r in rs)
        n3 = sum(r[3]['std3'][1] for r in rs)
        status = "INCOMPLETE" if inc else ("CLOSED(strict)" if ns == 0 else ("CLOSED(std3 only)" if n3 == 0 else "OPEN"))
        print(f"  -> worst strict {ws:.2f}, worst std3 {w3:.2f}; {status}" + (f"; {len(inc)} edge(s) unfinished" if inc else ""))
        summary.append(dict(k=k, cluster=list(s), worst_strict=ws, worst_std3=w3, open_strict=ns, open_std3=n3, incomplete=len(inc), status=status))

    json.dump(summary, open("summary.json", "w"), indent=1)
    write_status(phase="done")
    all_closed = all(r["status"].startswith("CLOSED") for r in summary) and not bad
    dp.finish(
        f"{len(summary)} cases scored | " + ", ".join(f"k={r['k']} {r['status']}" for r in summary[:6]),
        ok=all_closed,
    )
    print("\nSUMMARY")
    for r in summary:
        print(f"  k={r['k']:<3}{str(tuple(r['cluster'])):<20}{r['status']:<20} strict {r['worst_strict']:.2f}  std3 {r['worst_std3']:.2f}")


if __name__ == "__main__":
    main()