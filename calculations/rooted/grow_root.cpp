// grow_root.cpp - rooted enumeration around a degraded cluster (see mkpatch.py for the spec file).
//
// Patch = union of the cluster faces F_0..F_{m-1} (adjacent to the large face f along the path P).  f is NOT in the patch: the boundary edges
// of P carry flag=1 ("the face across is L, a large face >= 14, not enumerated").  e0 is a given edge of the patch.
// Faces are then placed across the open runs (min dual depth first) exactly as in grow_face.cpp, sizes from a list, except that
//   * runs with any flagged edge are never expanded (their outside face is a large face L),
//   * a new face placed next to a flagged run inherits the flag on the new edge that borders L,
//   * optional move "FREEZE": declare the face across a run to be another large face L2 (at most MAXL of them),
//   * a face placed across a run that contains e0 gets depth 0 (it contains e0, hence is a seed face) and may have size 4, 8 or 16.
// Prefix mode (grow4-style job splitting): env GR_SPLIT=D writes the branch-choice paths of length D (one per line, '.'-separated) to GR_SPLITFILE instead of searching below them (leaves above depth D are still dumped);
// GR_PREFIX=a.b.c searches only the subtree under that path. Choice index = position in the size list (+4,8,16 on the e0 run); index |list| = 'freeze an extra large face'.
// A branch is pruned when a dyadic cycle (4,8,16,32,64) avoiding e0 appears or a <=2-edge cut is forced (cut3.h).
// A COMPLETE leaf = no expandable run with dual depth <= R is left.
//
// Usage: grow_root spec R? (R is read from the spec) node_cap size_list MAXL [dump_file max_dump]
#include <iostream>
#include <fstream>
#include <vector>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <sstream>
#include <map>
#include <chrono>
#include <algorithm>
static const int MAXV = 2000;
static const int DY[] = {4, 8, 16, 32, 64};
static const int NUM_DY = 5;
static int E0A = -1, E0B = -1;
static inline bool is_e0(int u, int v) { return (u == E0A && v == E0B) || (u == E0B && v == E0A); }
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
struct Bm { uint64_t w[(MAXV + 63) / 64]; void clear() { for (auto& x : w) x = 0; } void set(int b) { w[b>>6] |= 1ULL << (b&63); }
    void unset(int b) { w[b>>6] &= ~(1ULL << (b&63)); } bool test(int b) const { return (w[b>>6] >> (b&63)) & 1ULL; } };
static bool cyc_dfs(const Patch& p, int v, int rem, int target, const int dist[], Bm& vis) {
    if (rem == 1) { for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i]; if (w == target && !is_e0(v, w)) return true; } return false; }
    for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i];
        if (w == target || vis.test(w) || is_e0(v, w)) continue;
        int d = dist[w]; if (d < 0 || d > rem - 1) continue;
        vis.set(w); bool r = cyc_dfs(p, w, rem - 1, target, dist, vis); vis.unset(w); if (r) return true; }
    return false;
}
static void bfs_avoid_e0(const Patch& p, int src, int dist[]) {
    static int q[MAXV]; std::memset(dist, -1, sizeof(int) * p.n); int h = 0, t = 0; dist[src] = 0; q[t++] = src;
    while (h < t) { int v = q[h++]; for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i]; if (is_e0(v, w)) continue;
        if (dist[w] == -1) { dist[w] = dist[v] + 1; q[t++] = w; } } }
}
 
// ---- meet-in-the-middle search for a simple x-y path with exactly E edges avoiding e0 and the edge xy ----
static const int MW = 4;                       // supports patches with n <= 256 vertices
struct MaskT { uint64_t w[MW]; };
static std::vector<std::vector<MaskT>> MF;     // forward results indexed by middle vertex
static std::vector<int> MF_touched;
static int MM_x, MM_y, MM_E, MM_h, MM_r; static const int* MM_dx; static const int* MM_dy; static bool MM_found; static uint64_t MM_cnt;
static inline bool mt_test(const MaskT& m, int b) { return (m.w[b>>6] >> (b&63)) & 1ULL; }
static void mm_fwd(const Patch& p, int v, int d, MaskT& m) {
    if (d == MM_h) { if (MF[v].empty()) MF_touched.push_back(v); MF[v].push_back(m); MM_cnt++; return; }
    for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i];
        if (w == MM_y || mt_test(m, w) || is_e0(v, w) || (v == MM_x && w == MM_y)) continue;
        int dd = MM_dy[w]; if (dd < 0 || dd > MM_E - (d + 1)) continue;
        m.w[w>>6] |= 1ULL << (w&63); mm_fwd(p, w, d + 1, m); m.w[w>>6] &= ~(1ULL << (w&63));
        if (MM_cnt > 4000000) return; }
}
static void mm_bwd(const Patch& p, int v, int d, MaskT& m) {
    if (MM_found) return;
    if (d == MM_r) { auto& L = MF[v]; for (auto& f : L) { bool ok = true; for (int k = 0; k < MW; ++k) { uint64_t inter = f.w[k] & m.w[k]; if (inter != ((v>>6)==k ? (1ULL << (v&63)) : 0ULL)) { ok = false; break; } } if (ok) { MM_found = true; return; } } return; }
    for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i];
        if (w == MM_x || mt_test(m, w) || is_e0(v, w) || (v == MM_y && w == MM_x)) continue;
        int dd = MM_dx[w]; if (dd < 0 || dd > MM_E - (d + 1)) continue;
        m.w[w>>6] |= 1ULL << (w&63); mm_bwd(p, w, d + 1, m); m.w[w>>6] &= ~(1ULL << (w&63)); if (MM_found) return; }
}
// returns 1 (path exists), 0 (none), -1 (gave up: caller must fall back)
static int path_mitm(const Patch& p, int x, int y, int E, const int dx[], const int dy[]) {
    if (p.n > 64 * MW) return -1;
    if ((int)MF.size() < p.n) MF.resize(p.n);
    for (int v : MF_touched) MF[v].clear(); MF_touched.clear();
    MM_x = x; MM_y = y; MM_E = E; MM_h = E / 2; MM_r = E - MM_h; MM_dx = dx; MM_dy = dy; MM_found = false; MM_cnt = 0;
    MaskT m; std::memset(&m, 0, sizeof(m)); m.w[x>>6] |= 1ULL << (x&63);
    mm_fwd(p, x, 0, m);
    if (MM_cnt > 4000000) return -1;
    std::memset(&m, 0, sizeof(m)); m.w[y>>6] |= 1ULL << (y&63);
    mm_bwd(p, y, 0, m);
    return MM_found ? 1 : 0;
}
// true iff the edge x-y closes NO dyadic cycle avoiding e0
static int EAGER_MAX = 64;
static int VERIFY = 0, MITM_MIN = 64;
static void bfs_xy(const Patch& p, int src, int x, int y, int dist[]) {
    static int q[MAXV]; std::memset(dist, -1, sizeof(int) * p.n); int h = 0, t = 0; dist[src] = 0; q[t++] = src;
    while (h < t) { int v = q[h++]; for (int i = 0; i < p.deg[v]; ++i) { int w = p.adj[v][i];
        if (is_e0(v, w) || (v==x&&w==y) || (v==y&&w==x)) continue;
        if (dist[w] == -1) { dist[w] = dist[v] + 1; q[t++] = w; } } }
}
static bool cyc_free(const Patch& p, int x, int y, int lo = 0, int hi = 64) {
    static int dist[MAXV], distx[MAXV];
    bfs_xy(p, y, x, y, dist);
    if (dist[x] == -1) return true;
    bool needx = false; for (int k = 0; k < NUM_DY; ++k) if (DY[k] > lo && DY[k] <= hi && DY[k] >= MITM_MIN && DY[k] <= p.n && DY[k] - 1 > dist[x]) needx = true;
    if (needx) bfs_xy(p, x, x, y, distx);
    Bm vis; vis.clear(); vis.set(x); vis.set(y);
    for (int k = 0; k < NUM_DY; ++k) { int L = DY[k]; if (L <= lo || L > hi) continue; if (L > p.n || L - 1 < dist[x]) continue; if (L - 1 == dist[x]) return false;
        bool res;
        if (L >= MITM_MIN) { int r = path_mitm(p, x, y, L - 1, distx, dist); if (r < 0) res = cyc_dfs(p, x, L - 1, y, dist, vis); else res = (r == 1);
            if (VERIFY) { bool ref = cyc_dfs(p, x, L - 1, y, dist, vis); if (ref != res) { std::cerr << "MITM MISMATCH L=" << L << " ref=" << ref << " mitm=" << res << "\n"; std::abort(); } } }
        else res = cyc_dfs(p, x, L - 1, y, dist, vis);
        if (res) return false; }
    return true;
}
// brute force: does the whole patch contain a dyadic cycle avoiding e0?  (used once on the small initial patch)
static bool any_dyadic_cycle(const Patch& p) {
    for (int s = 0; s < p.n; ++s) {
        // enumerate simple paths from s using vertices > s; close back to s
        std::vector<int> path{s}; std::vector<char> vis(p.n, 0); vis[s] = 1;
        std::vector<std::pair<int,int>> st; // iterative dfs: (vertex, next neighbour idx)
        st.push_back({s, 0});
        while (!st.empty()) {
            auto& tp = st.back(); int v = tp.first;
            if (tp.second >= p.deg[v]) { vis[v] = 0; st.pop_back(); continue; }
            int w = p.adj[v][tp.second++];
            if (is_e0(v, w)) continue;
            if (w == s && st.size() >= 3) { int len = st.size(); for (int k = 0; k < NUM_DY; ++k) if (DY[k] == len) return true; continue; }
            if (w <= s || vis[w]) continue;
            if ((int)st.size() >= 64) continue;
            vis[w] = 1; st.push_back({w, 0});
        }
    }
    return false;
}
struct Run { int d, i, j, l; bool contains_e0; };
static int R_GLOBAL;
static int classify(const Patch& p, int R, Run& r) {
    static thread_local std::vector<int> opens; opens.clear(); int m = p.B.size();
    for (int i = 0; i < m; ++i) if (p.deg[p.B[i]] == 2) opens.push_back(i);
    int no = opens.size(); if (no == 0) return 1; if (no == 1) return 0;
    bool have = false;
    for (int k = 0; k < no; ++k) { int i = opens[k], j = opens[(k+1)%no]; int l = (j - i) % m; if (l <= 0) l += m;
        int md = INT32_MAX; bool e0 = false, flag = false; int i1 = i;
        for (int t = 0; t < l; ++t) { int i2 = (i1+1==m)?0:i1+1; md = std::min(md, p.dep[i1]); if (p.fl[i1]) flag = true;
            if (is_e0(p.B[i1], p.B[i2])) e0 = true; i1 = i2; }
        if (flag) continue;
        Run c{md+1, i, j, l, e0}; if (!have || c.d < r.d) { r = c; have = true; } }
    if (!have) return 1;
    return (r.d > R) ? 1 : 2;
}
struct FaceRec { int size, depth; std::vector<int> cyc; };
static std::vector<FaceRec> FACES;                 // initial cluster faces + placed faces (in placement order)
struct Undo { std::vector<int> oB, odep, ofl, newv; int on; std::vector<std::pair<int,int>> added; };
static bool place(Patch& p, const Run& r, int s, Undo& U) {
    int i = r.i, j = r.j, l = r.l, m = p.B.size(), a = p.B[i], b = p.B[j], jn = s - l; if (jn < 1) return false;
    std::vector<int> newv;
    if (jn == 1) { if (a == b || p.hasEdge(a, b)) return false; }
    else { if (p.n + jn - 1 > MAXV) { std::cerr << "MAXV exceeded\n"; exit(3); } for (int v = p.n; v < p.n + jn - 1; ++v) newv.push_back(v); }
    int span = (i - j) % m; if (span < 0) span += m;
    std::vector<int> seq, ed, fg;
    for (int t = 0; t <= span; ++t) seq.push_back(p.B[(j+t)%m]);
    for (int t = 0; t < span; ++t) { ed.push_back(p.dep[(j+t)%m]); fg.push_back(p.fl[(j+t)%m]); }
    for (int v : newv) seq.push_back(v);
    int ad = r.contains_e0 ? 0 : r.d;
    int prevflag = span > 0 ? p.fl[(j + span - 1) % m] : 0;     // edge (B[i-1],B[i]) : outside face of the boundary just before a
    int nextflag = p.fl[j % m];                                  // edge (B[j],B[j+1]) : outside face just after b
    for (int t = 0; t < jn; ++t) {
        ed.push_back(ad);
        int f = 0;
        if (jn == 1) f = std::max(prevflag, nextflag); else if (t == 0) f = prevflag; else if (t == jn - 1) f = nextflag;
        fg.push_back(f);
    }
    if (seq.size() < 3) return false;
    U.oB.swap(p.B); U.odep.swap(p.dep); U.ofl.swap(p.fl); U.on = p.n; U.newv.swap(newv); U.added.clear();
    int prev = a; for (int v : U.newv) { p.addEdge(prev, v); U.added.push_back({prev, v}); prev = v; }
    p.addEdge(prev, b); U.added.push_back({prev, b});
    p.n += U.newv.size(); p.nfaces++; p.B = std::move(seq); p.dep = std::move(ed); p.fl = std::move(fg);
    // face record: run path a..b followed by the reversed new path
    FaceRec fr; fr.size = s; fr.depth = ad;
    for (int t = 0; t <= l; ++t) fr.cyc.push_back(U.oB[(i + t) % m]);
    for (int t = (int)U.newv.size() - 1; t >= 0; --t) fr.cyc.push_back(U.newv[t]);
    FACES.push_back(fr);
    // propagate flags along merged runs (runs = stretches between open vertices): a run with any flagged edge is flagged entirely
    int mm = p.B.size(); std::vector<int> op;
    for (int t = 0; t < mm; ++t) if (p.deg[p.B[t]] == 2) op.push_back(t);
    for (size_t k = 0; k < op.size(); ++k) {
        int s0 = op[k], e1 = op[(k + 1) % op.size()]; int len = (e1 - s0) % mm; if (len <= 0) len += mm;
        int any = 0; int t0 = s0; for (int t = 0; t < len; ++t) { any = std::max(any, p.fl[t0]); t0 = (t0 + 1 == mm) ? 0 : t0 + 1; }
        if (any) { t0 = s0; for (int t = 0; t < len; ++t) { p.fl[t0] = any; t0 = (t0 + 1 == mm) ? 0 : t0 + 1; } }
    }
    return true;
}
static void undo(Patch& p, const Undo& U) {
    for (size_t t = U.added.size(); t-- > 0;) p.removeEdge(U.added[t].first, U.added[t].second);
    for (int v : U.newv) p.deg[v] = 0; p.B = U.oB; p.dep = U.odep; p.fl = U.ofl; p.n = U.on; p.nfaces--; FACES.pop_back();
}
static std::vector<int> SIZES; static int R; static uint64_t CAP, nodes = 0, complete = 0, dumped = 0, MAXDUMP = 0; static bool stopped = false;
static int MAXL = 0, nL = 0; static std::ofstream DUMP; static int NINIT = 0;
static std::map<int, uint64_t> by_nL, depth_hist; static std::map<std::string, uint64_t> by_sig;
static std::vector<std::pair<int,int>> PLACED;
static uint64_t lazy_rejects = 0;
static std::vector<int> PFX, CUR; static int SPLIT = 0; static std::ofstream SPL;   // prefix replay / prefix listing (see header)
static void leaf(const Patch& p) {
    if (EAGER_MAX < 64) { for (auto& e : PLACED) if (!cyc_free(p, e.first, e.second, EAGER_MAX, 64)) { lazy_rejects++; return; } }
    complete++; by_nL[nL]++;
    if (dumped < MAXDUMP) {
        dumped++;
        DUMP << "LEAF nL=" << nL << " n=" << p.n << "\nFACES";
        for (auto& f : FACES) { DUMP << " [" << f.size << "," << f.depth << ":"; for (size_t t = 0; t < f.cyc.size(); ++t) DUMP << (t ? "," : "") << f.cyc[t]; DUMP << "]"; }
        DUMP << "\nEDGES"; for (int u = 0; u < p.n; ++u) for (int t = 0; t < p.deg[u]; ++t) if (u < p.adj[u][t]) DUMP << " " << u << "-" << p.adj[u][t];
        DUMP << "\nBOUNDARY"; for (size_t t = 0; t < p.B.size(); ++t) DUMP << " " << p.B[t] << ":" << p.fl[t] << ":" << p.dep[t];
        DUMP << "\nEND\n";
    }
}
static void dfs(Patch& p) {
    if (stopped) return; nodes++; if (nodes > CAP) { stopped = true; return; }
    Run r; int c = classify(p, R, r);
    if (c == 1) { leaf(p); return; }
    if (c == 0) return;
    if (SPLIT > 0 && (int)CUR.size() >= SPLIT) { for (size_t t = 0; t < CUR.size(); ++t) SPL << (t ? "." : "") << CUR[t]; SPL << "\n"; return; }
    depth_hist[p.nfaces]++;
    int bd[MAXV]; int a = p.B[r.i], b = p.B[r.j]; bfs_avoid_e0(p, b, bd); int dab = bd[a];
    std::vector<int> ch = SIZES; if (r.contains_e0) { ch.push_back(4); ch.push_back(8); ch.push_back(16); }
    Undo U;
    for (int ci = 0; ci < (int)ch.size(); ++ci) { int s = ch[ci]; int jn = s - r.l; if (jn < 1) continue;
        if (CUR.size() < PFX.size() && PFX[CUR.size()] != ci) continue;
        if (dab >= 0) { int cl = dab + jn; bool hit = false; for (int k = 0; k < NUM_DY; ++k) if (cl == DY[k]) hit = true; if (hit) continue; }
        if (!place(p, r, s, U)) continue;
        if (placement_creates_small_cut(p, U.added[0].first, U.added.back().second)) { undo(p, U); continue; }
        if (cyc_free(p, U.added[0].first, U.added[0].second, 0, EAGER_MAX)) { PLACED.push_back(U.added[0]); CUR.push_back(ci); dfs(p); CUR.pop_back(); PLACED.pop_back(); }
        undo(p, U); if (stopped) return; }
    if (nL < MAXL && !r.contains_e0 && !(CUR.size() < PFX.size() && PFX[CUR.size()] != (int)ch.size())) {                                   // the face across this run is another large face L2
        int m = p.B.size(); std::vector<int> saved; int idx = r.i;
        for (int t = 0; t < r.l; ++t) { saved.push_back(p.fl[idx]); p.fl[idx] = 10 + r.d; idx = (idx + 1 == m) ? 0 : idx + 1; }
        nL++; CUR.push_back((int)ch.size()); dfs(p); CUR.pop_back(); nL--;
        idx = r.i; for (int t = 0; t < r.l; ++t) { p.fl[idx] = saved[t]; idx = (idx + 1 == m) ? 0 : idx + 1; }
    }
}
int main(int argc, char** argv) {
    if (argc < 5) { std::cerr << "usage: grow_root spec cap sizes MAXL [dump max_dump]\n"; return 1; }
    std::ifstream in(argv[1]); int nv, ne; in >> nv >> ne >> R;
    Patch root; root.n = nv;
    for (int e = 0; e < ne; ++e) { int a, b; in >> a >> b; root.addEdge(a, b); }
    int nb; in >> nb; root.B.resize(nb); root.dep.resize(nb); root.fl.resize(nb);
    for (auto& x : root.B) in >> x; for (auto& x : root.dep) in >> x; for (auto& x : root.fl) in >> x;
    in >> E0A >> E0B; int nf; in >> nf;
    for (int f = 0; f < nf; ++f) { FaceRec fr; in >> fr.size >> fr.depth; fr.cyc.resize(fr.size); for (auto& x : fr.cyc) in >> x; FACES.push_back(fr); }
    NINIT = nf; root.nfaces = nf;
    CAP = strtoull(argv[2], 0, 10);
    std::stringstream ss(argv[3]); std::string tok; while (std::getline(ss, tok, ',')) SIZES.push_back(atoi(tok.c_str()));
    MAXL = atoi(argv[4]);
    if (const char* e = getenv("GR_PREFIX")) { std::stringstream ps(e); std::string t; while (std::getline(ps, t, '.')) if (!t.empty() && t != "-") PFX.push_back(atoi(t.c_str())); }
    if (const char* e = getenv("GR_SPLIT")) { SPLIT = atoi(e); SPL.open(getenv("GR_SPLITFILE") ? getenv("GR_SPLITFILE") : "/dev/stdout"); }
    if (const char* e = getenv("GR_EAGER")) EAGER_MAX = atoi(e);
    if (const char* e = getenv("GR_VERIFY")) VERIFY = atoi(e);
    if (const char* e = getenv("GR_MITM_MIN")) MITM_MIN = atoi(e);
    if (argc > 6) { DUMP.open(argv[5]); MAXDUMP = strtoull(argv[6], 0, 10); }
    if (any_dyadic_cycle(root)) { std::cout << "INITIAL PATCH ALREADY HAS A DYADIC CYCLE AVOIDING e0: configuration impossible\n"; return 0; }
    auto t0 = std::chrono::steady_clock::now(); dfs(root);
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "nodes=" << nodes << (stopped ? " (CAP HIT)" : "") << " complete_leaves=" << complete << " time=" << el << "s";
    std::cout << " lazy_rejects=" << lazy_rejects << "  leaves by #L2:"; for (auto& kv : by_nL) std::cout << " " << kv.first << ":" << kv.second; std::cout << "\n";
}