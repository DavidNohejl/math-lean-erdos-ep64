import sys, glob, itertools
from fractions import Fraction as Fr
from score_leaf import parse, build, G
import ub_leaf

def max_vg_given_sizes(s, h1_sz, h2_sz):
    if s < 9:
        return Fr(1, 3)
    if 3 not in (h1_sz, h2_sz):
        return Fr(1, 3)
    other = h2_sz if h1_sz == 3 else h1_sz
    if other == 5:
        return Fr(1)
    if other == 6:
        return Fr(2, 3)
    if other >= 9:
        return Fr(1, 2)
    return Fr(1, 3)

def max_semi_given_sizes(s, h1_sz, h2_sz):
    if s < 7:
        return Fr(0)
    if h1_sz == 6 and h2_sz == 6:
        return Fr(2, 3) if s < 9 else Fr(1)
    return Fr(0)

def max_adj_given_size(s, h_sz, h_prev_sz, h_next_sz):
    if h_sz == 3:
        if s < 9:
            return Fr(0)
        a, b = sorted((h_prev_sz, h_next_sz))
        if s == 9:
            if a == 5 and b >= 11:
                return Fr(1, 6)
            if a == 6 and b >= 11:
                return Fr(1, 6)
            if a == 6 and b == 6:
                return Fr(2, 3)
            return Fr(0)
        elif s == 10:
            if a == 10 and b >= 10:
                return Fr(1, 3)
            if a >= 11 and b >= 11:
                return Fr(1, 5)
            if a == 5 and b >= 10:
                return Fr(5, 6)
            if a == 6 and b >= 10:
                return Fr(1, 2)
            if a == 6 and b == 6:
                return Fr(4, 3)
            return Fr(0)
        else:
            if a >= 11 and b >= 11:
                return Fr(1, 3)
            if a == 10 and b >= 10:
                return Fr(2, 5) if b >= 11 else Fr(1, 3)
            if a == 9 and b >= 11:
                return Fr(1, 2)
            if a == 5 and b >= 10:
                return Fr(5, 6)
            if a == 5 and b == 9:
                return Fr(1)
            if a == 6 and b == 9:
                return Fr(5, 6)
            if a == 6 and b >= 10:
                return Fr(1, 2)
            if a == 6 and b == 6:
                return Fr(4, 3)
            return Fr(0)
    elif h_sz == 5:
        if s < 7:
            return Fr(0)
        if h_prev_sz == 3 or h_next_sz == 3:
            return Fr(0)
        if s >= 10 and h_prev_sz == 6 and h_next_sz == 6:
            return Fr(2, 3)
        return Fr(1, 3)
    return Fr(0)

RUNPRUNE = False

def valid_cyclic_assignment(s, sz_tuple, unknown_mask):
    k = len(sz_tuple)
    for i in range(k):
        a = sz_tuple[i]
        b = sz_tuple[(i + 1) % k]
        if a == 3 and b == 3:
            return False
        if unknown_mask[i] or unknown_mask[(i + 1) % k]:
            if s == 7 and ((unknown_mask[i] and a == 3) or (unknown_mask[(i + 1) % k] and b == 3)):
                return False
            if s in (7, 10) and a == 5 and b == 5:
                return False
            if s == 9 and ((a == 5 and b == 6) or (a == 6 and b == 5)):
                return False
    if s == 7 and sum(1 for x in sz_tuple if x == 5) > 2:
        return False
    if RUNPRUNE:
        # union of f with m consecutive neighbours h1..hm (all explicit sizes <=13, none frozen/large):
        # shared edges = m (f-hi) + (m-1) (hi-h(i+1)), perimeter = s + sum - 2(2m-1); dyadic => impossible.
        for i in range(k):
            tot = 0
            for m in range(1, k):
                h = sz_tuple[(i + m - 1) % k]
                if h is None or h >= 14: break
                tot += h
                if m >= 2 and s + tot - 2 * (2 * m - 1) in (4, 8, 16, 32, 64):
                    return False
    return True

def solve_best_boundary_completion(s, raw_across, known_edge_recv, vrel_flags, known_vg, semi_ok_flags, known_semi_recv):
    k = len(raw_across)
    unknown_indices = [i for i, x in enumerate(raw_across) if x is None]
    unknown_mask = [x is None for x in raw_across]
    if s == 7:
        candidates = [5, 6, 9]
    elif s in (9, 10):
        candidates = [3, 5, 6, 9, 10]
    else:
        candidates = [3, 5, 6, 9]
    best_total_inflow = None
    for combo in itertools.product(candidates, repeat=len(unknown_indices)):
        sz_list = list(raw_across)
        valid = True
        for idx, val in zip(unknown_indices, combo):
            sz_list[idx] = val
        for i in range(k):
            if sz_list[i] == 3 and sz_list[(i + 1) % k] == 3:
                valid = False
                break
        if not valid:
            continue
        if not valid_cyclic_assignment(s, sz_list, unknown_mask):
            continue
        inflow = known_semi_recv
        for i in range(k):
            if known_edge_recv[i] is not None:
                inflow += known_edge_recv[i]
            else:
                h_sz = sz_list[i]
                h_prev = sz_list[(i - 1) % k]
                h_next = sz_list[(i + 1) % k]
                inflow += max_adj_given_size(s, h_sz, h_prev, h_next)
        for i in range(k):
            h_prev = sz_list[(i - 1) % k]
            h_curr = sz_list[i]
            if vrel_flags[i]:
                inflow += known_vg[i]
            else:
                inflow += max_vg_given_sizes(s, h_prev, h_curr)
            if semi_ok_flags[i]:
                inflow += max_semi_given_sizes(s, h_prev, h_curr)
        if best_total_inflow is None or inflow > best_total_inflow:
            best_total_inflow = inflow
    if best_total_inflow is None:
        return Fr(-999)
    return Fr(4 - s) + best_total_inflow

def analyse(lf, epsL=Fr(2, 3), epsL2=Fr(0)):
    rot = build(lf)
    g = G(rot)
    o = max(range(g.nf), key=lambda f: g.size[f])
    g.size[o] = 14
    bflag = {}
    B = lf['B']
    for t in range(len(B)):
        a = B[t][0]
        b = B[(t + 1) % len(B)][0]
        bflag[frozenset((a, b))] = B[t][1]
    del ub_leaf.LOG[:]
    ch, unc = ub_leaf.dis(g, False)
    S = g.size
    LOG = ub_leaf.LOG

    def dart_across_size(f, a, b):
        h = g.he[(b, a)]
        if h == o:
            return None if bflag.get(frozenset((a, b)), 0) == 0 else 14
        return S[h]

    def across_size(f):
        return [dart_across_size(f, a, b) for _, (a, b) in g.across(f)]

    known = {}
    for i, (s, d, c) in enumerate(lf['faces']):
        f = next(f for f in range(g.nf) if f != o and set(c) == g.verts[f])
        known[f] = (s, d)
    fully = {f: (None not in across_size(f)) for f in known}

    def vrel(v):
        if len(g.rot[v]) < 3:
            return False
        for h in g.inc[v]:
            if h == o:
                for w in g.rot[v]:
                    if frozenset((v, w)) in bflag and bflag[frozenset((v, w))] == 0:
                        return False
        return True

    out = {}
    tot = Fr(0)
    for f, (s, d) in known.items():
        if s in (3, 5):
            sent = sum(x for t in LOG if t[0] == 'f' and t[1] == f for x in [t[3]])
            vg = sum(t[3] for t in LOG if t[0] == 'v' and t[2] == f and vrel(t[1]))
            unrelv = sum(1 for v in g.faces[f] if not vrel(v))
            ub = Fr(4 - s) + vg + Fr(1, 3) * unrelv
            if fully[f]:
                ub -= sent
            ub = min(ub, ub_leaf.CAP[s])
            out[f] = (s, d, ub, 'rule' if fully[f] else 'cap')
            tot += ub
            continue
        if s == 6:
            out[f] = (s, d, Fr(0), '6')
            continue
        if fully[f]:
            recv = sum(t[3] for t in LOG if t[0] == 'f' and t[2] == f)
            recv += sum(t[3] for t in LOG if t[0] == 'v' and t[2] == f)
            ub = min(ub_leaf.CAP.get(s, Fr(4)), Fr(4 - s) + recv)
            out[f] = (s, d, ub, 'rule')
            tot += ub
            continue
        f_verts = g.faces[f]
        k_len = len(f_verts)
        raw_across = []
        known_edge_recv = []
        vrel_flags = []
        known_vg = []
        semi_unrel_flags = []
        for idx in range(k_len):
            v_curr = f_verts[idx]
            v_next = f_verts[(idx + 1) % k_len]
            h = g.he[(v_next, v_curr)]
            sz = dart_across_size(f, v_curr, v_next)
            raw_across.append(sz)
            if h != o and h in known and fully[h]:
                edge_in = sum(t[3] for t in LOG if t[0] == 'f' and t[1] == h and t[2] == f)
                known_edge_recv.append(edge_in)
            elif h != o and S[h] not in (3, 5):
                known_edge_recv.append(Fr(0))
            elif h == o and sz == 14:
                known_edge_recv.append(Fr(0))
            else:
                known_edge_recv.append(None)
            is_rel = vrel(v_curr)
            vrel_flags.append(is_rel)
            if is_rel:
                vg_val = sum(t[3] for t in LOG if t[0] == 'v' and t[1] == v_curr and t[2] == f)
                known_vg.append(vg_val)
            else:
                known_vg.append(None)
            sp = [w for w in g.rot[v_curr] if w not in g.verts[f]]
            semi_unrel = False
            if sp:
                w = sp[0]
                if len(g.rot[w]) < 3 or not vrel(w):
                    semi_unrel = True
                else:
                    for hw in g.inc[w]:
                        if hw != o and hw in known and not fully[hw] and S[hw] in (3, 5) and hw not in g.inc[v_curr]:
                            semi_unrel = True
            semi_unrel_flags.append(semi_unrel)
        known_semi_recv = sum(t[3] for t in LOG if t[0] == 'f' and t[2] == f and t[1] not in g.nbr[f])
        ub_local = solve_best_boundary_completion(
            s, raw_across, known_edge_recv, vrel_flags, known_vg, semi_unrel_flags, known_semi_recv
        )
        ub = min(ub_leaf.CAP.get(s, Fr(4)), ub_local)
        out[f] = (s, d, ub, 'tight')
        tot += ub
    nL2 = len(set((v[1]) for v in lf['B'] if v[1] >= 10))
    return tot + epsL + epsL2 * lf.get('nL2', nL2), out

if __name__ == "__main__":
    files = sorted(glob.glob(sys.argv[1])) if '*' in sys.argv[1] else [sys.argv[1]]
    for fn in files:
        leaves = parse(fn)
        for lf in leaves:
            t, out = analyse(lf)
            print(float(t), [(s, d, str(u), k) for (s, d, u, k) in out.values() if u != 0])
