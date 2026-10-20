// cut3.h - prune patches that already force a cut of <= 2 edges (=> not 3-connected).
//
// ---------------------------------------------------------------------------------------
// PARTIAL PATCH (some vertices still open, i.e. degree 2)
// ---------------------------------------------------------------------------------------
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
// ---------------------------------------------------------------------------------------
// CLOSED GRAPH (no open vertex left: the placement just completed a cubic graph)
// ---------------------------------------------------------------------------------------
// The incremental argument above does NOT cover this case on its own: a 2-edge-cut may
// have a on one side and b on the other, with the new edge a-b crossing it. Neither side
// avoids both endpoints, so the parent's check could not have seen it.
//   * A cut with a and b on the SAME side leaves the other side made of vertices that were
//     already closed in the parent => the parent's check already excluded it (induction).
//   * A cut separating a from b is exactly maxflow(a -> b) <= 2 in the final graph.
// So for a closed graph we run one flow from a to the real vertex b (passed as `sink`).
//
// Include after the Patch definition (needs Patch, MAXV).
#pragma once
#include <cassert>

// src  : an endpoint of the newly added path (must have degree 3, else nothing to check).
// sink : only used when the graph is closed; the other endpoint of the new path.
// Returns true iff the patch (or the closed graph) has a cut of <= 2 edges that every
// completion would keep, i.e. the branch can be discarded.
inline bool small_closed_cut(const Patch& p, int src, int sink = -1) {
    if (p.deg[src] != 3) return false;

    // Pre-scan: decide the mode BEFORE building the flow network, so the closed case
    // without a sink returns without paying for the O(n) network construction.
    bool any_open = false;
    for (int u = 0; u < p.n; ++u) {
        // Bookkeeping invariant: every vertex has degree 2 (open) or 3 (closed).
        assert(p.deg[u] == 2 || p.deg[u] == 3);
        if (p.deg[u] == 2) any_open = true;
    }
    if (!any_open) {
        // Closed graph: only meaningful with a real second endpoint.
        if (sink < 0 || sink == src || p.deg[sink] != 3) return false;
    }

    static thread_local int head[MAXV + 2];
    static thread_local int nxt[6 * MAXV], to[6 * MAXV], cap[6 * MAXV];
    static thread_local int par_arc[MAXV + 2];
    static thread_local int q[MAXV + 2];

    // Flow target: merged node for all open vertices (partial patch),
    // or the real vertex `sink` (closed graph).
    const int T = any_open ? p.n : sink;
    for (int v = 0; v <= p.n; ++v) head[v] = -1;
    int na = 0;
    for (int u = 0; u < p.n; ++u) {
        for (int i = 0; i < p.deg[u]; ++i) {
            int w = p.adj[u][i];
            if (u > w) continue;  // each undirected edge once
            // Merge open vertices into the sink node only when open vertices exist.
            int U = (any_open && p.deg[u] == 2) ? p.n : u;
            int V = (any_open && p.deg[w] == 2) ? p.n : w;
            if (U == V) continue;  // edge between two open vertices
            // Arc pairs (2k, 2k+1): a ^ 1 is always the reverse arc.
            to[na] = V; cap[na] = 1; nxt[na] = head[U]; head[U] = na++;
            to[na] = U; cap[na] = 1; nxt[na] = head[V]; head[V] = na++;
        }
    }

    // Up to 3 augmenting paths (unit capacities, BFS). Failing to find the 3rd or earlier
    // path means maxflow <= 2, i.e. a cut of <= 2 edges exists.
    for (int f = 0; f < 3; ++f) {
        for (int v = 0; v <= p.n; ++v) par_arc[v] = -2;
        int qh = 0, qt = 0;
        q[qt++] = src;
        par_arc[src] = -1;
        // The search stops as soon as T is reached, so T is never expanded.
        while (qh < qt && par_arc[T] == -2) {
            int v = q[qh++];
            for (int a = head[v]; a != -1; a = nxt[a]) {
                if (cap[a] > 0 && par_arc[to[a]] == -2) {
                    par_arc[to[a]] = a;
                    q[qt++] = to[a];
                }
            }
        }
        if (par_arc[T] == -2) return true;  // max flow <= 2: small cut found
        // Augment along the path (walk back via the tail of each arc).
        for (int v = T; v != src; v = to[par_arc[v] ^ 1]) {
            cap[par_arc[v]]--;
            cap[par_arc[v] ^ 1]++;
        }
    }
    return false;  // 3 edge-disjoint paths: no cut of <= 2 edges around src
}

// Convenience wrapper for the two endpoints a, b of a freshly placed path.
//  * partial patch: closed-set cut around a or around b (the `sink` argument is ignored);
//  * closed graph : one a->b flow; the second call returns false immediately
//                   (no open vertices and no sink given), so nothing is checked twice.
inline bool placement_creates_small_cut(const Patch& p, int a, int b) {
    return small_closed_cut(p, a, b) || small_closed_cut(p, b);
}