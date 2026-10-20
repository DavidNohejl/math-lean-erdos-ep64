// cut3.h - prune partial patches that already force a 2-edge-cut (=> not 3-connected).
//
// Claim used: let S be a set of CLOSED vertices (degree 3 in the patch, so all their edges
// are already placed). Every completion has exactly the same edges leaving S as the patch
// has. If at most 2 edges leave S, and S is not the whole graph (the open vertices are
// outside S), the final cubic graph has an edge-cut of size <= 2, hence is not 3-connected
// (for cubic graphs vertex- and edge-connectivity agree).
//
// Incremental use: if the parent node passed the check, any new violating S must contain
// a vertex that just became closed, i.e. one of the two endpoints a, b of the new path.
// So check only those two. Max-flow from src to the "sink" (all open vertices merged)
// with unit capacities: S exists iff maxflow(src -> open vertices) <= 2.
//
// Include after the Patch definition (needs Patch, MAXV).
#pragma once

inline bool small_closed_cut(const Patch& p, int src) {
    if (p.deg[src] != 3) return false;
    static thread_local int head[MAXV + 2];
    static thread_local int nxt[6 * MAXV], to[6 * MAXV], cap[6 * MAXV];
    static thread_local int par_arc[MAXV + 2];
    static thread_local int q[MAXV + 2];
    const int T = p.n;  // merged sink node = all degree-2 (open) vertices
    for (int v = 0; v <= T; ++v) head[v] = -1;
    int na = 0;
    bool any_open = false;
    for (int u = 0; u < p.n; ++u) {
        if (p.deg[u] == 2) any_open = true;
        for (int i = 0; i < p.deg[u]; ++i) {
            int w = p.adj[u][i];
            if (u > w) continue;
            int U = (p.deg[u] == 2) ? T : u;
            int V = (p.deg[w] == 2) ? T : w;
            if (U == V) continue;  // edge between two open vertices
            to[na] = V; cap[na] = 1; nxt[na] = head[U]; head[U] = na++;
            to[na] = U; cap[na] = 1; nxt[na] = head[V]; head[V] = na++;
        }
    }
    if (!any_open) return false;  // closed graph: not a partial patch, leave to final checker

    for (int f = 0; f < 3; ++f) {
        for (int v = 0; v <= T; ++v) par_arc[v] = -2;
        int qh = 0, qt = 0;
        q[qt++] = src;
        par_arc[src] = -1;
        while (qh < qt && par_arc[T] == -2) {
            int v = q[qh++];
            for (int a = head[v]; a != -1; a = nxt[a]) {
                if (cap[a] > 0 && par_arc[to[a]] == -2) {
                    par_arc[to[a]] = a;
                    q[qt++] = to[a];
                }
            }
        }
        if (par_arc[T] == -2) return true;  // max flow <= 2: small cut around src
        for (int v = T; v != src; v = to[par_arc[v] ^ 1]) {
            cap[par_arc[v]]--;
            cap[par_arc[v] ^ 1]++;
        }
    }
    return false;  // 3 edge-disjoint paths from src to the open vertices
}
