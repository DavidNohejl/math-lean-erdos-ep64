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
// Performance note: the flow network does not depend on `src`, so the two endpoint checks
// of one placement share ONE network build (capacities are restored from a snapshot
// between the two flows). Results are identical to building the network twice.
//
// Include after the Patch definition (needs Patch, MAXV).
#pragma once
#include <cassert>
#include <cstring>
 
namespace cut3_detail {
 
// All scratch memory in one thread-local block (no allocation per call).
struct Buf {
    int head[MAXV + 2];
    int nxt[6 * MAXV], to[6 * MAXV], cap[6 * MAXV], cap0[6 * MAXV];
    int par_arc[MAXV + 2];
    int q[MAXV + 2];
};
inline Buf& buf() { static thread_local Buf b; return b; }
 
// True if some vertex is open (degree 2). Debug-asserts the degree invariant 2 or 3.
inline bool any_open_vertex(const Patch& p) {
    bool any_open = false;
    for (int u = 0; u < p.n; ++u) {
        assert(p.deg[u] == 2 || p.deg[u] == 3);
        if (p.deg[u] == 2) any_open = true;
    }
    return any_open;
}
 
// Builds the unit-capacity undirected flow network. With merge_open, all open vertices
// are merged into node p.n (the sink); otherwise the graph is used as is.
// Returns the number of arcs. Arc pairs (2k, 2k+1): a ^ 1 is always the reverse arc.
inline int build(const Patch& p, bool merge_open, Buf& B) {
    for (int v = 0; v <= p.n; ++v) B.head[v] = -1;
    int na = 0;
    for (int u = 0; u < p.n; ++u) {
        for (int i = 0; i < p.deg[u]; ++i) {
            int w = p.adj[u][i];
            if (u > w) continue;  // each undirected edge once
            int U = (merge_open && p.deg[u] == 2) ? p.n : u;
            int V = (merge_open && p.deg[w] == 2) ? p.n : w;
            if (U == V) continue;  // edge between two open vertices
            B.to[na] = V; B.cap[na] = 1; B.nxt[na] = B.head[U]; B.head[U] = na++;
            B.to[na] = U; B.cap[na] = 1; B.nxt[na] = B.head[V]; B.head[V] = na++;
        }
    }
    return na;
}
 
// Up to 3 BFS augmentations src -> T. Failing to find one of them means maxflow <= 2,
// i.e. a cut of <= 2 edges exists. Modifies B.cap.
inline bool flow_cut(const Patch& p, Buf& B, int src, int T) {
    for (int f = 0; f < 3; ++f) {
        for (int v = 0; v <= p.n; ++v) B.par_arc[v] = -2;
        int qh = 0, qt = 0;
        B.q[qt++] = src;
        B.par_arc[src] = -1;
        // The search stops as soon as T is reached, so T is never expanded.
        while (qh < qt && B.par_arc[T] == -2) {
            int v = B.q[qh++];
            for (int a = B.head[v]; a != -1; a = B.nxt[a]) {
                if (B.cap[a] > 0 && B.par_arc[B.to[a]] == -2) {
                    B.par_arc[B.to[a]] = a;
                    B.q[qt++] = B.to[a];
                }
            }
        }
        if (B.par_arc[T] == -2) return true;  // max flow <= 2: small cut found
        // Augment along the path (walk back via the tail of each arc).
        for (int v = T; v != src; v = B.to[B.par_arc[v] ^ 1]) {
            B.cap[B.par_arc[v]]--;
            B.cap[B.par_arc[v] ^ 1]++;
        }
    }
    return false;  // 3 edge-disjoint paths: no cut of <= 2 edges around src
}
 
}  // namespace cut3_detail
 
// src  : an endpoint of the newly added path (must have degree 3, else nothing to check).
// sink : only used when the graph is closed; the other endpoint of the new path.
// Returns true iff the patch (or the closed graph) has a cut of <= 2 edges that every
// completion would keep, i.e. the branch can be discarded.
inline bool small_closed_cut(const Patch& p, int src, int sink = -1) {
    if (p.deg[src] != 3) return false;
    const bool any_open = cut3_detail::any_open_vertex(p);
    if (!any_open) {
        // Closed graph: only meaningful with a real second endpoint.
        if (sink < 0 || sink == src || p.deg[sink] != 3) return false;
    }
    cut3_detail::Buf& B = cut3_detail::buf();
    cut3_detail::build(p, any_open, B);
    // Flow target: merged node for all open vertices, or the real vertex `sink`.
    return cut3_detail::flow_cut(p, B, src, any_open ? p.n : sink);
}
 
// Both endpoints a, b of a freshly placed path.
//  * partial patch: closed-set cut around a or around b; ONE shared network build;
//  * closed graph : a single a->b flow (the b-only check has nothing to do).
// Equivalent to  small_closed_cut(p, a, b) || small_closed_cut(p, b).
inline bool placement_creates_small_cut(const Patch& p, int a, int b) {
    const bool any_open = cut3_detail::any_open_vertex(p);
    if (!any_open) return small_closed_cut(p, a, b);
 
    const bool da = (p.deg[a] == 3), db = (p.deg[b] == 3);
    if (!da && !db) return false;
 
    cut3_detail::Buf& B = cut3_detail::buf();
    const int na = cut3_detail::build(p, true, B);
    if (da && db) std::memcpy(B.cap0, B.cap, sizeof(int) * na);   // snapshot for the 2nd flow
    if (da && cut3_detail::flow_cut(p, B, a, p.n)) return true;
    if (!db) return false;
    if (da) std::memcpy(B.cap, B.cap0, sizeof(int) * na);         // undo the first flow
    return cut3_detail::flow_cut(p, B, b, p.n);
}