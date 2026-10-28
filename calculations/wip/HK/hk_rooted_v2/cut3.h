// cut3.h - prune patches that already force a cut of <= 2 edges (=> not 3-connected). (verbatim copy of project file, comments trimmed)
#pragma once
#include <cassert>
#include <cstring>

namespace cut3_detail {
struct Buf {
    int head[MAXV + 2];
    int nxt[6 * MAXV], to[6 * MAXV], cap[6 * MAXV], cap0[6 * MAXV];
    int par_arc[MAXV + 2];
    int q[MAXV + 2];
};
inline Buf& buf() { static thread_local Buf b; return b; }

inline bool any_open_vertex(const Patch& p) {
    bool any_open = false;
    for (int u = 0; u < p.n; ++u) {
        assert(p.deg[u] == 2 || p.deg[u] == 3);
        if (p.deg[u] == 2) any_open = true;
    }
    return any_open;
}

inline int build(const Patch& p, bool merge_open, Buf& B) {
    for (int v = 0; v <= p.n; ++v) B.head[v] = -1;
    int na = 0;
    for (int u = 0; u < p.n; ++u) {
        for (int i = 0; i < p.deg[u]; ++i) {
            int w = p.adj[u][i];
            if (u > w) continue;
            int U = (merge_open && p.deg[u] == 2) ? p.n : u;
            int V = (merge_open && p.deg[w] == 2) ? p.n : w;
            if (U == V) continue;
            B.to[na] = V; B.cap[na] = 1; B.nxt[na] = B.head[U]; B.head[U] = na++;
            B.to[na] = U; B.cap[na] = 1; B.nxt[na] = B.head[V]; B.head[V] = na++;
        }
    }
    return na;
}

inline bool flow_cut(const Patch& p, Buf& B, int src, int T) {
    for (int f = 0; f < 3; ++f) {
        for (int v = 0; v <= p.n; ++v) B.par_arc[v] = -2;
        int qh = 0, qt = 0;
        B.q[qt++] = src;
        B.par_arc[src] = -1;
        while (qh < qt && B.par_arc[T] == -2) {
            int v = B.q[qh++];
            for (int a = B.head[v]; a != -1; a = B.nxt[a]) {
                if (B.cap[a] > 0 && B.par_arc[B.to[a]] == -2) {
                    B.par_arc[B.to[a]] = a;
                    B.q[qt++] = B.to[a];
                }
            }
        }
        if (B.par_arc[T] == -2) return true;
        for (int v = T; v != src; v = B.to[B.par_arc[v] ^ 1]) {
            B.cap[B.par_arc[v]]--;
            B.cap[B.par_arc[v] ^ 1]++;
        }
    }
    return false;
}
}  // namespace cut3_detail

inline bool small_closed_cut(const Patch& p, int src, int sink = -1) {
    if (p.deg[src] != 3) return false;
    const bool any_open = cut3_detail::any_open_vertex(p);
    if (!any_open) {
        if (sink < 0 || sink == src || p.deg[sink] != 3) return false;
    }
    cut3_detail::Buf& B = cut3_detail::buf();
    cut3_detail::build(p, any_open, B);
    return cut3_detail::flow_cut(p, B, src, any_open ? p.n : sink);
}

inline bool placement_creates_small_cut(const Patch& p, int a, int b) {
    const bool any_open = cut3_detail::any_open_vertex(p);
    if (!any_open) return small_closed_cut(p, a, b);

    const bool da = (p.deg[a] == 3), db = (p.deg[b] == 3);
    if (!da && !db) return false;

    cut3_detail::Buf& B = cut3_detail::buf();
    const int na = cut3_detail::build(p, true, B);
    if (da && db) std::memcpy(B.cap0, B.cap, sizeof(int) * na);
    if (da && cut3_detail::flow_cut(p, B, a, p.n)) return true;
    if (!db) return false;
    if (da) std::memcpy(B.cap, B.cap0, sizeof(int) * na);
    return cut3_detail::flow_cut(p, B, b, p.n);
}
