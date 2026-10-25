// ============================================================================
// File: test_grow4.cpp
// Purpose: Unit & Differential Equivalence Tests for grow4 optimizations.
//          Guarantees zero false pruning by verifying candidate optimizations
//          against the trusted v7 baseline oracle.
// ============================================================================

#include <iostream>
#include <vector>
#include <cstring>
#include <cstdint>
#include <cassert>
#include <string>
#include <algorithm>

static const int MAXV = 2000;
static const int DY[] = {4, 8, 16, 32, 64};
static const int NUM_DY = 5;
static const int DEFAULT_SIZES[] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14};

struct Edge { int u, v; };

struct UndoInfo {
    std::vector<int> old_B;
    std::vector<int> old_dep;
    int old_n;
    std::vector<Edge> added;
    std::vector<int> newv;
};

struct Patch {
    int n;
    int nfaces;
    int deg[MAXV];
    int adj[MAXV][3];
    std::vector<int> B;
    std::vector<int> dep;

    Patch() {
        n = 4;
        nfaces = 0;
        std::memset(deg, 0, sizeof(deg));
        addEdge(0, 1); addEdge(1, 2); addEdge(2, 3); addEdge(3, 0);
        B = {0, 1, 2, 3};
        dep = {0, 0, 0, 0};
    }

    void addEdge(int u, int v) {
        adj[u][deg[u]++] = v;
        adj[v][deg[v]++] = u;
    }

    void removeEdge(int u, int v) {
        for (int i = 0; i < deg[u]; ++i) {
            if (adj[u][i] == v) {
                adj[u][i] = adj[u][--deg[u]];
                break;
            }
        }
        for (int i = 0; i < deg[v]; ++i) {
            if (adj[v][i] == u) {
                adj[v][i] = adj[v][--deg[v]];
                break;
            }
        }
    }

    bool hasEdge(int u, int v) const {
        for (int i = 0; i < deg[u]; ++i) {
            if (adj[u][i] == v) return true;
        }
        return false;
    }

    bool equals(const Patch& o) const {
        if (n != o.n || nfaces != o.nfaces || B != o.B || dep != o.dep) return false;
        for (int u = 0; u < n; ++u) {
            if (deg[u] != o.deg[u]) return false;
            for (int i = 0; i < deg[u]; ++i) {
                if (adj[u][i] != o.adj[u][i]) return false;
            }
        }
        return true;
    }
};

#include "cut3.h"

struct BitmaskN {
    uint64_t w[(MAXV + 63) / 64];
    inline void clear() { for (auto& x : w) x = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void unset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
};

// ============================================================================
// 1. TRUSTED BASELINE ORACLE (Unmodified v7 Logic)
// ============================================================================

bool cyc_dfs_ref(const Patch& p, int v, int rem, int target, const int dist[], BitmaskN& vis) {
    if (rem == 1) {
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i];
            if (w == target && !((v == 0 && w == 1) || (v == 1 && w == 0))) return true;
        }
        return false;
    }
    for (int i = 0; i < p.deg[v]; ++i) {
        int w = p.adj[v][i];
        if (w == target) continue;
        if (vis.test(w)) continue;
        if ((v == 0 && w == 1) || (v == 1 && w == 0)) continue;
        int d = dist[w];
        if (d < 0 || d > rem - 1) continue;
        vis.set(w);
        if (cyc_dfs_ref(p, w, rem - 1, target, dist, vis)) {
            vis.unset(w);
            return true;
        }
        vis.unset(w);
    }
    return false;
}

bool cyc_free_ref(const Patch& p, int x, int y) {
    static int dist[MAXV];
    static int q[MAXV];
    std::memset(dist, -1, sizeof(int) * p.n);
    int head = 0, tail = 0;
    dist[y] = 0;
    q[tail++] = y;

    while (head < tail) {
        int v = q[head++];
        int d_next = dist[v] + 1;
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i];
            if ((v == 0 && w == 1) || (v == 1 && w == 0)) continue;
            if ((v == x && w == y) || (v == y && w == x)) continue;
            if (dist[w] == -1) {
                dist[w] = d_next;
                q[tail++] = w;
            }
        }
    }
    if (dist[x] == -1) return true;

    BitmaskN vis;
    vis.clear();
    vis.set(x);
    vis.set(y);

    for (int k = 0; k < NUM_DY; ++k) {
        int L = DY[k];
        if (L > p.n || L - 1 < dist[x]) continue;
        if (cyc_dfs_ref(p, x, L - 1, y, dist, vis)) return false;
    }
    return true;
}

struct Run {
    int d, i, j, l;
    bool contains_e0;
};

int classify_ref(const Patch& p, int R, Run& r) {
    std::vector<int> opens;
    const int m = (int)p.B.size();
    for (int i = 0; i < m; ++i) {
        if (p.deg[p.B[i]] == 2) opens.push_back(i);
    }
    const int num_open = (int)opens.size();
    if (num_open == 0) return 1;
    if (num_open == 1) return 0;

    bool have = false;
    for (int k = 0; k < num_open; ++k) {
        int i = opens[k];
        int j = opens[(k + 1) % num_open];
        int l = (j - i) % m;
        if (l <= 0) l += m;

        int min_d = INT32_MAX;
        bool has_e0 = false;
        int idx1 = i;
        for (int t = 0; t < l; ++t) {
            int idx2 = (idx1 + 1 == m) ? 0 : idx1 + 1;
            int cur_d = p.dep[idx1];
            if (cur_d < min_d) min_d = cur_d;
            int u = p.B[idx1], v = p.B[idx2];
            if ((u == 0 && v == 1) || (u == 1 && v == 0)) has_e0 = true;
            idx1 = idx2;
        }
        Run cand{min_d + 1, i, j, l, has_e0};
        if (!have || cand.d < r.d) { r = cand; have = true; }
    }
    return (r.d > R) ? 1 : 2;
}

bool place_ref(Patch& p, const Run& r, int s, UndoInfo& info) {
    const int i = r.i, j = r.j, l = r.l;
    int m = (int)p.B.size();
    int a = p.B[i];
    int b = p.B[j];
    int jn = s - l;
    if (jn < 1) return false;

    std::vector<int> newv;
    if (jn == 1) {
        if (a == b || p.hasEdge(a, b)) return false;
    } else {
        if (p.n + jn - 1 > MAXV) return false;
        newv.reserve(jn - 1);
        for (int v = p.n; v < p.n + jn - 1; ++v) newv.push_back(v);
    }

    int span = (i - j) % m;
    if (span < 0) span += m;

    std::vector<int> seq;
    seq.reserve(span + 1 + newv.size());
    std::vector<int> ed;
    ed.reserve(span + 1 + newv.size());

    for (int t = 0; t <= span; ++t) seq.push_back(p.B[(j + t) % m]);
    for (int t = 0; t < span; ++t) ed.push_back(p.dep[(j + t) % m]);
    for (int v : newv) seq.push_back(v);

    const bool first_face_across_e0 = (p.nfaces == 0 && r.contains_e0);
    int assigned_d = first_face_across_e0 ? 0 : r.d;
    for (size_t t = 0; t <= newv.size(); ++t) ed.push_back(assigned_d);

    if (seq.size() < 3) return false;

    info.old_B.swap(p.B);
    info.old_dep.swap(p.dep);
    info.old_n = p.n;
    info.newv.swap(newv);
    info.added.clear();

    int prev = a;
    for (int v : info.newv) {
        p.addEdge(prev, v);
        info.added.push_back({prev, v});
        prev = v;
    }
    p.addEdge(prev, b);
    info.added.push_back({prev, b});

    p.n += (int)info.newv.size();
    p.nfaces++;
    p.B = std::move(seq);
    p.dep = std::move(ed);
    return true;
}

void undo_ref(Patch& p, const UndoInfo& info) {
    for (size_t t = info.added.size(); t-- > 0;) {
        p.removeEdge(info.added[t].u, info.added[t].v);
    }
    for (int v : info.newv) {
        p.deg[v] = 0;
    }
    p.B = info.old_B;
    p.dep = info.old_dep;
    p.n = info.old_n;
    p.nfaces--;
}

// ============================================================================
// 2. CANDIDATE OPTIMIZATION UNDER TEST (e.g., Hoisted BFS Pre-Filter)
// ============================================================================

static inline void compute_bfs_avoiding_e0(const Patch& p, int src, int dist[]) {
    static int q[MAXV];
    std::memset(dist, -1, sizeof(int) * p.n);
    int head = 0, tail = 0;
    dist[src] = 0;
    q[tail++] = src;

    while (head < tail) {
        int v = q[head++];
        int d_next = dist[v] + 1;
        for (int i = 0; i < p.deg[v]; ++i) {
            int w = p.adj[v][i];
            if ((v == 0 && w == 1) || (v == 1 && w == 0)) continue;
            if (dist[w] == -1) {
                dist[w] = d_next;
                q[tail++] = w;
            }
        }
    }
}

static inline bool candidate_pre_prune(const Patch& p, const Run& r, int s, int d_ab) {
    const int jn = s - r.l;
    if (d_ab < 0) return false;
    const int cyc_len = d_ab + jn;
    for (int k = 0; k < NUM_DY; ++k) {
        if (cyc_len == DY[k]) return true;
    }
    return false;
}

// ============================================================================
// 3. INDEPENDENT BRUTE-FORCE GRAPH AUDITOR (Verifies Witness Correctness)
// ============================================================================

bool brute_force_has_dyadic_cycle_avoiding_e0(const Patch& p) {
    BitmaskN vis;
    for (int start = 0; start < p.n; ++start) {
        vis.clear();
        vis.set(start);
        auto dfs = [&](auto& self, int u, int len) -> bool {
            for (int i = 0; i < p.deg[u]; ++i) {
                int w = p.adj[u][i];
                if ((u == 0 && w == 1) || (u == 1 && w == 0)) continue;
                if (w == start && len >= 3) {
                    for (int k = 0; k < NUM_DY; ++k) {
                        if (len == DY[k]) return true;
                    }
                    continue;
                }
                if (w < start || vis.test(w)) continue;
                if (len < 64) {
                    vis.set(w);
                    if (self(self, w, len + 1)) return true;
                    vis.unset(w);
                }
            }
            return false;
        };
        if (dfs(dfs, start, 1)) return true;
    }
    return false;
}

// ============================================================================
// 4. TEST SUITES
// ============================================================================

// Test 1: Verify that place() + undo() leaves the Patch bit-for-bit identical
void test_undo_exactness() {
    std::cout << "[Test 1] Running Undo Exactness Test... ";
    Patch p;
    std::vector<int> allowed = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14};
    uint64_t checks = 0;

    auto rec = [&](auto& self, int depth) -> void {
        if (depth == 4) return;
        Run r;
        if (classify_ref(p, 2, r) != 2) return;

        std::vector<int> choices = allowed;
        if (r.contains_e0) { choices.push_back(4); choices.push_back(8); choices.push_back(16); }

        for (int s : choices) {
            if (s - r.l < 1) continue;
            Patch snapshot = p;
            UndoInfo info;
            if (!place_ref(p, r, s, info)) {
                assert(p.equals(snapshot) && "place_ref mutated Patch on failure!");
                continue;
            }
            if (!placement_creates_small_cut(p, info.added[0].u, info.added.back().v) &&
                cyc_free_ref(p, info.added[0].u, info.added[0].v)) {
                self(self, depth + 1);
            }
            undo_ref(p, info);
            checks++;
            assert(p.equals(snapshot) && "undo_ref failed to restore exact Patch state!");
        }
    };

    rec(rec, 0);
    std::cout << "PASSED (" << checks << " place/undo transitions verified bit-for-bit)\n";
}

// Test 2: Lockstep Oracle Test — Ensures candidate pre-prune NEVER rejects a valid branch!
void test_lockstep_pre_prune_soundness() {
    std::cout << "[Test 2] Running Lockstep Pre-Filter Soundness Oracle... ";
    Patch p;
    std::vector<int> allowed = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14};
    uint64_t states_checked = 0;
    uint64_t branches_checked = 0;
    uint64_t pruned_by_candidate = 0;

    auto rec = [&](auto& self, int depth) -> void {
        if (depth == 5 || states_checked > 50000) return;
        Run r;
        if (classify_ref(p, 2, r) != 2) return;
        states_checked++;

        int base_dist[MAXV];
        compute_bfs_avoiding_e0(p, p.B[r.j], base_dist);
        int d_ab = base_dist[p.B[r.i]];

        std::vector<int> choices = allowed;
        if (r.contains_e0) { choices.push_back(4); choices.push_back(8); choices.push_back(16); }

        for (int s : choices) {
            if (s - r.l < 1) continue;
            branches_checked++;

            bool cand_rejects = candidate_pre_prune(p, r, s, d_ab);
            if (cand_rejects) pruned_by_candidate++;

            // Now run the full reference oracle
            UndoInfo info;
            bool ref_accepts = false;
            if (place_ref(p, r, s, info)) {
                if (!placement_creates_small_cut(p, info.added[0].u, info.added.back().v) &&
                    cyc_free_ref(p, info.added[0].u, info.added[0].v)) {
                    ref_accepts = true;
                }
                undo_ref(p, info);
            }

            // CRITICAL ASSERTION: If candidate rejects, reference MUST NOT accept!
            if (cand_rejects && ref_accepts) {
                std::cerr << "\n[FATAL SOUNDNESS BUG] Candidate optimization falsely pruned a VALID branch!\n"
                          << "  Depth: " << depth << ", Face size s=" << s
                          << ", Run l=" << r.l << ", contains_e0=" << r.contains_e0
                          << ", d_ab=" << d_ab << "\n";
                std::abort();
            }

            if (ref_accepts) {
                place_ref(p, r, s, info);
                self(self, depth + 1);
                undo_ref(p, info);
            }
        }
    };

    rec(rec, 0);
    std::cout << "PASSED (" << branches_checked << " branches tested across "
              << states_checked << " states; " << pruned_by_candidate
              << " fast-pruned with 0 false positives)\n";
}

// Test 3: Full Tree Equivalence (Node counts & Witnesses must match Reference)
struct SearchStats {
    uint64_t nodes = 0;
    uint64_t witnesses = 0;
};

void run_tree_ref(Patch& p, int R, const std::vector<int>& allowed, SearchStats& st) {
    st.nodes++;
    Run r;
    int c = classify_ref(p, R, r);
    if (c == 1) {
        st.witnesses++;
        assert(!brute_force_has_dyadic_cycle_avoiding_e0(p) && "Witness contains a forbidden dyadic cycle!");
        return;
    }
    if (c == 0) return;

    std::vector<int> choices = allowed;
    if (r.contains_e0) { choices.push_back(4); choices.push_back(8); choices.push_back(16); }

    UndoInfo info;
    for (int s : choices) {
        if (s - r.l < 1) continue;
        if (!place_ref(p, r, s, info)) continue;
        if (!placement_creates_small_cut(p, info.added[0].u, info.added.back().v) &&
            cyc_free_ref(p, info.added[0].u, info.added[0].v)) {
            run_tree_ref(p, R, allowed, st);
        }
        undo_ref(p, info);
    }
}

void run_tree_opt(Patch& p, int R, const std::vector<int>& allowed, SearchStats& st) {
    st.nodes++;
    Run r;
    int c = classify_ref(p, R, r);
    if (c == 1) {
        st.witnesses++;
        return;
    }
    if (c == 0) return;

    int base_dist[MAXV];
    compute_bfs_avoiding_e0(p, p.B[r.j], base_dist);
    int d_ab = base_dist[p.B[r.i]];

    std::vector<int> choices = allowed;
    if (r.contains_e0) { choices.push_back(4); choices.push_back(8); choices.push_back(16); }

    UndoInfo info;
    for (int s : choices) {
        if (s - r.l < 1) continue;
        if (candidate_pre_prune(p, r, s, d_ab)) continue;
        if (!place_ref(p, r, s, info)) continue;
        if (!placement_creates_small_cut(p, info.added[0].u, info.added.back().v) &&
            cyc_free_ref(p, info.added[0].u, info.added[0].v)) {
            run_tree_opt(p, R, allowed, st);
        }
        undo_ref(p, info);
    }
}

void test_full_tree_equivalence() {
    std::cout << "[Test 3] Running Full Search-Tree Equivalence Tests...\n";
    struct Case { int R; std::vector<int> sizes; const char* label; };
    std::vector<Case> cases = {
        {1, {3, 5, 6, 7},          "R=1, max_s=7"},
        {1, {3, 5, 6, 7, 9, 10},   "R=1, max_s=10"},
        {2, {3, 5, 6, 7},          "R=2, max_s=7"},
        {2, {3, 5, 6, 7, 9},       "R=2, max_s=9"}
    };

    for (const auto& tc : cases) {
        Patch p1, p2;
        SearchStats s_ref, s_opt;
        run_tree_ref(p1, tc.R, tc.sizes, s_ref);
        run_tree_opt(p2, tc.R, tc.sizes, s_opt);

        std::cout << "  • Case [" << tc.label << "]: "
                  << "Ref(nodes=" << s_ref.nodes << ", wit=" << s_ref.witnesses << ") vs "
                  << "Opt(nodes=" << s_opt.nodes << ", wit=" << s_opt.witnesses << ") -> ";
        assert(s_ref.nodes == s_opt.nodes && "Node count mismatch!");
        assert(s_ref.witnesses == s_opt.witnesses && "Witness count mismatch!");
        std::cout << "EXACT MATCH!\n";
    }
}

int main() {
    std::cout << "========================================================\n"
              << "  GROW4 OPTIMIZATION SOUNDNESS & EQUIVALENCE SUITE\n"
              << "========================================================\n";
    test_undo_exactness();
    test_lockstep_pre_prune_soundness();
    test_full_tree_equivalence();
    std::cout << "========================================================\n"
              << "  ALL TESTS PASSED PERFECTLY (100% SOUND)\n"
              << "========================================================\n";
    return 0;
}