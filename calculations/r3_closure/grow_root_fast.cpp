// grow_root.cpp - rooted enumeration around a degraded cluster (spec from mkspec / mkpatch).
// Same search tree, same leaves, same GR_PREFIX / GR_SPLIT indices as the previous build.
// Changes (each is a pure predicate reordering or storage reuse):
//  * chain_free(): exact dyadic test of the new chain on the OLD patch (see proof at chain_free);
//    called before place() in dfs().  cyc_free() remains for leaf() and GR_CHECKNEW.
//  * cyc_dfs(): rem==2 handled without the rem==1 recursion.
//  * mm_bwd(): branch-free intersection test.
//  * depth histogram removed; undo() swaps buffers; place() reuses scratch vectors;
//    Undo and bd[] are pooled per recursion depth (depth = CUR.size()).
//  * FACES maintained only when a dump is requested (MAXDUMP > 0).
//  * choice ci >= |SIZES| has size 4 << (ci - |SIZES|); no per-node choice vector.
//  * freeze: classify() guarantees all flags of the chosen run are 0, so restoring to 0 is exact.
// Usage: grow_root spec cap sizes MAXL [dump max_dump]
// Env: GR_PREFIX=a.b.c, GR_SPLIT=d, GR_SPLITFILE=f, GR_EAGER=n, GR_MITM_MIN=n (default 32),
//      GR_VERIFY=1 (MITM vs DFS), GR_CHECKNEW=1 (chain_free vs cyc_free on the new patch).
#include <iostream>
#include <fstream>
#include <vector>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <sstream>
#include <chrono>
#include <algorithm>

static const int MAXV = 2000;
static const int DY[] = {4, 8, 16, 32, 64};
static const int NUM_DY = 5;
static int E0A = -1, E0B = -1;
static inline bool is_e0(int u, int v) { return (u == E0A && v == E0B) || (u == E0B && v == E0A); }
static inline bool is_dyadic(int L) { for (int k = 0; k < NUM_DY; ++k) if (DY[k] == L) return true; return false; }

struct Patch {
    int n, nfaces; int deg[MAXV]; int adj[MAXV][3];
    std::vector<int> B, dep, fl;
    Patch() { n = 0; nfaces = 0; std::memset(deg, 0, sizeof(deg)); }
    void addEdge(int u, int v) { adj[u][deg[u]++] = v; adj[v][deg[v]++] = u; }
    void removeEdge(int u, int v) {
        for (int i = 0; i < deg[u]; ++i) if (adj[u][i] == v) { adj[u][i] = adj[u][--deg[u]]; break; }
        for (int i = 0; i < deg[v]; ++i) if (adj[v][i] == u) { adj[v][i] = adj[v][--deg[v]]; break; }
    }
    bool hasEdge(int u, int v) const { for (int i = 0; i < deg[u]; ++i) if (adj[u][i] == v) return true; return false; }
};
#include "cut3.h"

struct Bm {
    uint64_t w[(MAXV + 63) / 64];
    void clear(int n) { int k = (n + 63) >> 6; for (int i = 0; i < k; ++i) w[i] = 0; }
    void set(int b) { w[b >> 6] |= 1ULL << (b & 63); }
    void unset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
};

// Simple path search: cyc_dfs(v, rem, target, dist, vis) asks for a simple v-target path with exactly rem edges,
// avoiding e0, vertices in vis, and pruned by dist[] = distance to target.
static bool cyc_dfs(const Patch& p, int v, int rem, int target, const int dist[], Bm& vis) {
    if (rem == 1) {
        for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i]; if (w == target && !is_e0(v, w)) return true; }
        return false;
    }
    if (rem == 2) {
        // dist[w] == 1 <=> w is adjacent to target (non-e0) and w != target: the rem==1 call at w then succeeds.
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i];
            if (w != target && !vis.test(w) && !is_e0(v, w) && dist[w] == 1) return true;
        }
        return false;
    }
    for (int i = 0; i < p.deg[v]; ++i) {
        int w = p.adj[v][i];
        if (w == target || vis.test(w) || is_e0(v, w)) continue;
        int d = dist[w]; if (d < 0 || d > rem - 1) continue;
        vis.set(w); bool r = cyc_dfs(p, w, rem - 1, target, dist, vis); vis.unset(w); if (r) return true;
    }
    return false;
}

static void bfs_avoid_e0(const Patch& p, int src, int dist[]) {
    static int q[MAXV];
    std::memset(dist, -1, sizeof(int) * p.n);
    int h = 0, t = 0; dist[src] = 0; q[t++] = src;
    while (h < t) {
        int v = q[h++];
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i]; if (is_e0(v, w)) continue;
            if (dist[w] == -1) { dist[w] = dist[v] + 1; q[t++] = w; }
        }
    }
}

static void bfs_xy(const Patch& p, int src, int x, int y, int dist[]) {
    static int q[MAXV];
    std::memset(dist, -1, sizeof(int) * p.n);
    int h = 0, t = 0; dist[src] = 0; q[t++] = src;
    while (h < t) {
        int v = q[h++];
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i];
            if (is_e0(v, w) || (v == x && w == y) || (v == y && w == x)) continue;
            if (dist[w] == -1) { dist[w] = dist[v] + 1; q[t++] = w; }
        }
    }
}

// ---- meet-in-the-middle search for a simple x-y path with exactly E edges, avoiding e0 ----
// dx[], dy[] = distances to x and y (avoiding e0); used only for pruning.
static const int MW = 4;                       // supports patches with n <= 256 vertices
struct MaskT { uint64_t w[MW]; };
static std::vector<std::vector<MaskT>> MF;
static std::vector<int> MF_touched;
static int MM_x, MM_y, MM_E, MM_h, MM_r;
static const int* MM_dx; static const int* MM_dy;
static bool MM_found; static uint64_t MM_cnt;
static inline bool mt_test(const MaskT& m, int b) { return (m.w[b >> 6] >> (b & 63)) & 1ULL; }

static void mm_fwd(const Patch& p, int v, int d, MaskT& m) {
    if (d == MM_h) {
        if (MF[v].empty()) MF_touched.push_back(v);
        MF[v].push_back(m); MM_cnt++; return;
    }
    for (int i = 0; i < p.deg[v]; ++i) {
        int w = p.adj[v][i];
        if (w == MM_y || mt_test(m, w) || is_e0(v, w)) continue;
        int dd = MM_dy[w]; if (dd < 0 || dd > MM_E - (d + 1)) continue;
        m.w[w >> 6] |= 1ULL << (w & 63);
        mm_fwd(p, w, d + 1, m);
        m.w[w >> 6] &= ~(1ULL << (w & 63));
        if (MM_cnt > 4000000) return;
    }
}

static void mm_bwd(const Patch& p, int v, int d, MaskT& m) {
    if (MM_found) return;
    if (d == MM_r) {
        // m contains v (set by the caller). Forward masks contain v. Disjoint apart from v <=> intersection with m minus v is empty.
        const int wv = v >> 6; const uint64_t bit = 1ULL << (v & 63);
        m.w[wv] &= ~bit;
        for (const MaskT& f : MF[v]) {
            if (((f.w[0] & m.w[0]) | (f.w[1] & m.w[1]) | (f.w[2] & m.w[2]) | (f.w[3] & m.w[3])) == 0) { MM_found = true; break; }
        }
        m.w[wv] |= bit;
        return;
    }
    for (int i = 0; i < p.deg[v]; ++i) {
        int w = p.adj[v][i];
        if (w == MM_x || mt_test(m, w) || is_e0(v, w)) continue;
        int dd = MM_dx[w]; if (dd < 0 || dd > MM_E - (d + 1)) continue;
        m.w[w >> 6] |= 1ULL << (w & 63);
        mm_bwd(p, w, d + 1, m);
        m.w[w >> 6] &= ~(1ULL << (w & 63));
        if (MM_found) return;
    }
}

// returns 1 (path exists), 0 (none), -1 (gave up: caller falls back to DFS)
static int path_mitm(const Patch& p, int x, int y, int E, const int dx[], const int dy[]) {
    if (p.n > 64 * MW) return -1;
    if ((int)MF.size() < p.n) MF.resize(p.n);
    for (int v : MF_touched) MF[v].clear();
    MF_touched.clear();
    MM_x = x; MM_y = y; MM_E = E; MM_h = E / 2; MM_r = E - MM_h;
    MM_dx = dx; MM_dy = dy; MM_found = false; MM_cnt = 0;
    MaskT m; std::memset(&m, 0, sizeof(m)); m.w[x >> 6] |= 1ULL << (x & 63);
    mm_fwd(p, x, 0, m);
    if (MM_cnt > 4000000) return -1;
    std::memset(&m, 0, sizeof(m)); m.w[y >> 6] |= 1ULL << (y & 63);
    mm_bwd(p, y, 0, m);
    return MM_found ? 1 : 0;
}

static int EAGER_MAX = 64;
static int VERIFY = 0, MITM_MIN = 32;
static bool KEEP_FACES = false, CHECK_NEW = false;

// Cycle test on the NEW patch: does the edge x-y close a dyadic cycle of length in (lo, hi] avoiding e0?
// Used by leaf() (eager check) and by GR_CHECKNEW.
static bool cyc_free(const Patch& p, int x, int y, int lo = 0, int hi = 64) {
    static int dist[MAXV], distx[MAXV];
    bfs_xy(p, y, x, y, dist);
    if (dist[x] == -1) return true;
    bool needx = false;
    for (int k = 0; k < NUM_DY; ++k)
        if (DY[k] > lo && DY[k] <= hi && DY[k] >= MITM_MIN && DY[k] <= p.n && DY[k] - 1 > dist[x]) needx = true;
    if (needx) bfs_xy(p, x, x, y, distx);
    Bm vis; vis.clear(p.n); vis.set(x); vis.set(y);
    for (int k = 0; k < NUM_DY; ++k) {
        int L = DY[k];
        if (L <= lo || L > hi) continue;
        if (L > p.n || L - 1 < dist[x]) continue;
        if (L - 1 == dist[x]) return false;
        bool res;
        if (L >= MITM_MIN) {
            int r = path_mitm(p, x, y, L - 1, distx, dist);
            if (r < 0) res = cyc_dfs(p, x, L - 1, y, dist, vis); else res = (r == 1);
            if (VERIFY) {
                bool ref = cyc_dfs(p, x, L - 1, y, dist, vis);
                if (ref != res) { std::cerr << "MITM MISMATCH L=" << L << " ref=" << ref << " mitm=" << res << "\n"; std::abort(); }
            }
        } else res = cyc_dfs(p, x, L - 1, y, dist, vis);
        if (res) return false;
    }
    return true;
}

// Dyadic test for placing a chain of jn new edges from a to b (jn-1 new vertices of degree 2).
// PROOF: a simple cycle of the new patch through the new edge a-v1 contains every new vertex (their degree is 2),
// hence it equals the chain plus a simple a-b path of the OLD patch avoiding e0. Its length is jn + len(path).
// So a dyadic cycle of length L arises iff the old patch has a simple a-b path of length ell = L - jn avoiding e0.
// bd[v] = dist(v, b) in p avoiding e0 (computed by the caller for the current node).
static bool chain_free(const Patch& p, int a, int b, int jn, const int bd[], int lo, int hi) {
    const int da = bd[a];
    if (da < 0) return true;                   // no a-b path in the old patch
    static int bda[MAXV];                       // distances to a; used only inside this call (no recursion)
    bool have_bda = false;
    Bm vis; vis.clear(p.n); vis.set(a); vis.set(b);
    for (int k = 0; k < NUM_DY; ++k) {
        const int L = DY[k];
        if (L <= lo || L > hi) continue;
        const int ell = L - jn;
        if (ell < 1 || ell < da) continue;
        if (ell == da) return false;           // shortest a-b path of length ell
        bool res;
        if (ell >= MITM_MIN) {
            if (!have_bda) { bfs_avoid_e0(p, a, bda); have_bda = true; }
            int r = path_mitm(p, a, b, ell, bda, bd);
            if (r < 0) res = cyc_dfs(p, a, ell, b, bd, vis); else res = (r == 1);
            if (VERIFY) {
                bool ref = cyc_dfs(p, a, ell, b, bd, vis);
                if (ref != res) { std::cerr << "CHAIN MITM MISMATCH ell=" << ell << "\n"; std::abort(); }
            }
        } else res = cyc_dfs(p, a, ell, b, bd, vis);
        if (res) return false;
    }
    return true;
}

// Full-patch check used only by the debug mode and by the root.
static bool any_dyadic_cycle(const Patch& p) {
    for (int s = 0; s < p.n; ++s) {
        std::vector<char> vis(p.n, 0); vis[s] = 1;
        std::vector<std::pair<int, int>> st;
        st.push_back({s, 0});
        while (!st.empty()) {
            auto& tp = st.back(); int v = tp.first;
            if (tp.second >= p.deg[v]) { vis[v] = 0; st.pop_back(); continue; }
            int w = p.adj[v][tp.second++];
            if (is_e0(v, w)) continue;
            if (w == s && st.size() >= 3) { int len = (int)st.size(); if (is_dyadic(len)) return true; continue; }
            if (w <= s || vis[w]) continue;
            if ((int)st.size() >= 64) continue;
            vis[w] = 1; st.push_back({w, 0});
        }
    }
    return false;
}

struct Run { int d, i, j, l; bool contains_e0; };

static int classify(const Patch& p, int R, Run& r) {
    static thread_local std::vector<int> opens;
    opens.clear();
    int m = (int)p.B.size();
    for (int i = 0; i < m; ++i) if (p.deg[p.B[i]] == 2) opens.push_back(i);
    int no = (int)opens.size();
    if (no == 0) return 1;
    if (no == 1) return 0;
    bool have = false;
    for (int k = 0; k < no; ++k) {
        int i = opens[k], j = opens[(k + 1) % no];
        int l = (j - i) % m; if (l <= 0) l += m;
        int md = INT32_MAX; bool e0 = false, flag = false; int i1 = i;
        for (int t = 0; t < l; ++t) {
            int i2 = (i1 + 1 == m) ? 0 : i1 + 1;
            md = std::min(md, p.dep[i1]);
            if (p.fl[i1]) flag = true;
            if (is_e0(p.B[i1], p.B[i2])) e0 = true;
            i1 = i2;
        }
        if (flag) continue;                     // runs touching a large face are never expanded: all their fl are 0 otherwise
        Run c{md + 1, i, j, l, e0};
        if (!have || c.d < r.d) { r = c; have = true; }
    }
    if (!have) return 1;
    return (r.d > R) ? 1 : 2;
}

struct FaceRec { int size, depth; std::vector<int> cyc; };
static std::vector<FaceRec> FACES;

struct Undo { std::vector<int> oB, odep, ofl, newv; int on; std::vector<std::pair<int, int>> added; };
static std::vector<Undo*> UP;
static Undo* undo_at(int depth) { while ((int)UP.size() <= depth) UP.push_back(new Undo()); return UP[depth]; }
static std::vector<int*> BDP;
static int* bd_at(int depth) { while ((int)BDP.size() <= depth) BDP.push_back(new int[MAXV]); return BDP[depth]; }

static std::vector<int> S_SEQ, S_ED, S_FG, S_NEWV, S_OP;

static bool place(Patch& p, const Run& r, int s, Undo& U) {
    const int i = r.i, j = r.j, l = r.l, m = (int)p.B.size();
    const int a = p.B[i], b = p.B[j], jn = s - l;
    if (jn < 1) return false;
    S_NEWV.clear();
    if (jn == 1) { if (a == b || p.hasEdge(a, b)) return false; }
    else {
        if (p.n + jn - 1 > MAXV) { std::cerr << "MAXV exceeded\n"; std::exit(3); }
        for (int v = p.n; v < p.n + jn - 1; ++v) S_NEWV.push_back(v);
    }
    int span = (i - j) % m; if (span < 0) span += m;
    S_SEQ.clear(); S_ED.clear(); S_FG.clear();
    for (int t = 0; t <= span; ++t) S_SEQ.push_back(p.B[(j + t) % m]);
    for (int t = 0; t < span; ++t) { S_ED.push_back(p.dep[(j + t) % m]); S_FG.push_back(p.fl[(j + t) % m]); }
    for (int v : S_NEWV) S_SEQ.push_back(v);
    if (S_SEQ.size() < 3) return false;
    const int ad = r.contains_e0 ? 0 : r.d;
    const int prevflag = span > 0 ? p.fl[(j + span - 1) % m] : 0;
    const int nextflag = p.fl[j % m];
    for (int t = 0; t < jn; ++t) {
        S_ED.push_back(ad);
        int f = 0;
        if (jn == 1) f = std::max(prevflag, nextflag);
        else if (t == 0) f = prevflag;
        else if (t == jn - 1) f = nextflag;
        S_FG.push_back(f);
    }
    // commit: old arrays go to U, new ones are copied into p (capacity reused)
    U.oB.swap(p.B); U.odep.swap(p.dep); U.ofl.swap(p.fl); U.on = p.n;
    U.newv.swap(S_NEWV);
    U.added.clear();
    p.B.assign(S_SEQ.begin(), S_SEQ.end());
    p.dep.assign(S_ED.begin(), S_ED.end());
    p.fl.assign(S_FG.begin(), S_FG.end());
    int prev = a;
    for (int v : U.newv) { p.addEdge(prev, v); U.added.push_back({prev, v}); prev = v; }
    p.addEdge(prev, b); U.added.push_back({prev, b});
    p.n += (int)U.newv.size(); p.nfaces++;
    if (KEEP_FACES) {
        FaceRec fr; fr.size = s; fr.depth = ad;
        for (int t = 0; t <= l; ++t) fr.cyc.push_back(U.oB[(i + t) % m]);
        for (int t = (int)U.newv.size() - 1; t >= 0; --t) fr.cyc.push_back(U.newv[t]);
        FACES.push_back(fr);
    }
    // propagate flags over merged runs (a run with any flagged edge is flagged entirely)
    const int mm = (int)p.B.size();
    S_OP.clear();
    for (int t = 0; t < mm; ++t) if (p.deg[p.B[t]] == 2) S_OP.push_back(t);
    for (size_t k = 0; k < S_OP.size(); ++k) {
        int s0 = S_OP[k], e1 = S_OP[(k + 1) % S_OP.size()];
        int len = (e1 - s0) % mm; if (len <= 0) len += mm;
        int any = 0, t0 = s0;
        for (int t = 0; t < len; ++t) { any = std::max(any, p.fl[t0]); t0 = (t0 + 1 == mm) ? 0 : t0 + 1; }
        if (any) { t0 = s0; for (int t = 0; t < len; ++t) { p.fl[t0] = any; t0 = (t0 + 1 == mm) ? 0 : t0 + 1; } }
    }
    return true;
}

static void undo(Patch& p, Undo& U) {
    for (size_t t = U.added.size(); t-- > 0;) p.removeEdge(U.added[t].first, U.added[t].second);
    for (int v : U.newv) p.deg[v] = 0;
    p.B.swap(U.oB); p.dep.swap(U.odep); p.fl.swap(U.ofl);
    p.n = U.on; p.nfaces--;
    if (KEEP_FACES) FACES.pop_back();
}

static std::vector<int> SIZES; static int R;
static uint64_t CAP, nodes = 0, complete = 0, dumped = 0, MAXDUMP = 0;
static bool stopped = false;
static int MAXL = 0, nL = 0;
static std::ofstream DUMP;
static std::vector<uint64_t> BYNL(64, 0);
static std::vector<std::pair<int, int>> PLACED;
static uint64_t lazy_rejects = 0;
static std::vector<int> PFX, CUR;
static int SPLIT = 0; static std::ofstream SPL;

static void leaf(const Patch& p) {
    if (EAGER_MAX < 64) {
        for (auto& e : PLACED) if (!cyc_free(p, e.first, e.second, EAGER_MAX, 64)) { lazy_rejects++; return; }
    }
    complete++; BYNL[nL]++;
    if (dumped < MAXDUMP) {
        dumped++;
        DUMP << "LEAF nL=" << nL << " n=" << p.n << "\nFACES";
        for (auto& f : FACES) {
            DUMP << " [" << f.size << "," << f.depth << ":";
            for (size_t t = 0; t < f.cyc.size(); ++t) DUMP << (t ? "," : "") << f.cyc[t];
            DUMP << "]";
        }
        DUMP << "\nEDGES";
        for (int u = 0; u < p.n; ++u) for (int t = 0; t < p.deg[u]; ++t) if (u < p.adj[u][t]) DUMP << " " << u << "-" << p.adj[u][t];
        DUMP << "\nBOUNDARY";
        for (size_t t = 0; t < p.B.size(); ++t) DUMP << " " << p.B[t] << ":" << p.fl[t] << ":" << p.dep[t];
        DUMP << "\nEND\n";
    }
}

static void dfs(Patch& p) {
    if (stopped) return;
    nodes++;
    if (nodes > CAP) { stopped = true; return; }
    Run r;
    int c = classify(p, R, r);
    if (c == 1) { leaf(p); return; }
    if (c == 0) return;
    const int depth = (int)CUR.size();
    if (SPLIT > 0 && depth >= SPLIT) {
        for (int t = 0; t < depth; ++t) SPL << (t ? "." : "") << CUR[t];
        SPL << "\n";
        return;
    }
    int* bd = bd_at(depth);
    Undo* U = undo_at(depth);
    const int a = p.B[r.i], b = p.B[r.j];
    bfs_avoid_e0(p, b, bd);                    // distances to b in the OLD patch, avoiding e0
    const int dab = bd[a];
    const int nS = (int)SIZES.size();
    const int nch = nS + (r.contains_e0 ? 3 : 0);

    for (int ci = 0; ci < nch; ++ci) {
        const int s = (ci < nS) ? SIZES[ci] : (4 << (ci - nS));
        const int jn = s - r.l;
        if (jn < 1) continue;
        if (depth < (int)PFX.size() && PFX[depth] != ci) continue;
        if (dab >= 0 && is_dyadic(dab + jn)) continue;       // O(1): shortest-path case
        const bool cf = chain_free(p, a, b, jn, bd, 0, EAGER_MAX);
        if (!cf && !CHECK_NEW) continue;
        if (!place(p, r, s, *U)) continue;
        if (CHECK_NEW) {
            bool ref = cyc_free(p, U->added[0].first, U->added[0].second, 0, EAGER_MAX);
            if (ref != cf) {
                std::cerr << "CHECK_NEW MISMATCH: chain_free=" << cf << " cyc_free=" << ref << "\n";
                std::abort();
            }
        }
        if (!cf) { undo(p, *U); continue; }
        if (placement_creates_small_cut(p, U->added[0].first, U->added.back().second)) { undo(p, *U); continue; }
        PLACED.push_back(U->added[0]); CUR.push_back(ci);
        dfs(p);
        CUR.pop_back(); PLACED.pop_back();
        undo(p, *U);
        if (stopped) return;
    }

    // FREEZE: the face across run r is another large face L2 (never for a run containing e0).
    if (nL < MAXL && !r.contains_e0 && !(depth < (int)PFX.size() && PFX[depth] != nch)) {
        const int m = (int)p.B.size();
        int idx = r.i;
        for (int t = 0; t < r.l; ++t) { p.fl[idx] = 10 + r.d; idx = (idx + 1 == m) ? 0 : idx + 1; }
        nL++; CUR.push_back(nch);
        dfs(p);
        CUR.pop_back(); nL--;
        idx = r.i;
        for (int t = 0; t < r.l; ++t) { p.fl[idx] = 0; idx = (idx + 1 == m) ? 0 : idx + 1; }
    }
}

int main(int argc, char** argv) {
    if (argc < 5) { std::cerr << "usage: grow_root spec cap sizes MAXL [dump max_dump]\n"; return 1; }
    std::ifstream in(argv[1]);
    int nv, ne; in >> nv >> ne >> R;
    Patch root; root.n = nv;
    for (int e = 0; e < ne; ++e) { int a, b; in >> a >> b; root.addEdge(a, b); }
    int nb; in >> nb;
    root.B.resize(nb); root.dep.resize(nb); root.fl.resize(nb);
    for (auto& x : root.B) in >> x;
    for (auto& x : root.dep) in >> x;
    for (auto& x : root.fl) in >> x;
    in >> E0A >> E0B;
    int nf; in >> nf;
    for (int f = 0; f < nf; ++f) {
        FaceRec fr; in >> fr.size >> fr.depth; fr.cyc.resize(fr.size);
        for (auto& x : fr.cyc) in >> x;
        FACES.push_back(fr);
    }
    root.nfaces = nf;
    CAP = std::strtoull(argv[2], nullptr, 10);
    std::stringstream ss(argv[3]); std::string tok;
    while (std::getline(ss, tok, ',')) SIZES.push_back(std::atoi(tok.c_str()));
    MAXL = std::atoi(argv[4]);
    if (const char* e = getenv("GR_PREFIX")) {
        std::stringstream ps(e); std::string t;
        while (std::getline(ps, t, '.')) if (!t.empty() && t != "-") PFX.push_back(std::atoi(t.c_str()));
    }
    if (const char* e = getenv("GR_SPLIT")) { SPLIT = std::atoi(e); SPL.open(getenv("GR_SPLITFILE") ? getenv("GR_SPLITFILE") : "/dev/stdout"); }
    if (const char* e = getenv("GR_EAGER")) EAGER_MAX = std::atoi(e);
    if (const char* e = getenv("GR_VERIFY")) VERIFY = std::atoi(e);
    if (const char* e = getenv("GR_MITM_MIN")) MITM_MIN = std::atoi(e);
    if (const char* e = getenv("GR_CHECKNEW")) CHECK_NEW = std::atoi(e) != 0;
    if (argc > 6) { DUMP.open(argv[5]); MAXDUMP = std::strtoull(argv[6], nullptr, 10); }
    KEEP_FACES = MAXDUMP > 0;
    if (any_dyadic_cycle(root)) { std::cout << "INITIAL PATCH ALREADY HAS A DYADIC CYCLE AVOIDING e0: configuration impossible\n"; return 0; }
    auto t0 = std::chrono::steady_clock::now();
    dfs(root);
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "nodes=" << nodes << (stopped ? " (CAP HIT)" : "") << " complete_leaves=" << complete << " time=" << el << "s";
    std::cout << " lazy_rejects=" << lazy_rejects << "  leaves by #L2:";
    for (int k = 0; k < 64; ++k) if (BYNL[k]) std::cout << " " << k << ":" << BYNL[k];
    std::cout << "\n";
}