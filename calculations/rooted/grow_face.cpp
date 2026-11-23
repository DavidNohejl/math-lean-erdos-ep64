// ============================================================================
// File: grow_face.cpp
// Pipeline: Erdős–Gyárfás via exempt-edge Hypothesis E (Audit Zone Z)
//
// Purpose: Enumerate all possible placements of faces of allowed sizes on a patch
//         (planar graph with a single boundary cycle) while avoiding forbidden dyadic cycles
//          (lengths 4, 8, 16, 32, 64) in the graph G \ {e0} (the current patch minus the exempt edge).
//   1. Hoisted Per-Run BFS Pre-Filter (cycle-extension prune):
//      Before iterating over candidate face sizes `s` for the chosen run `r`
//      (with endpoints a = B[r.i], b = B[r.j]), we run a single BFS from `b`
//      in G \ {e0}.
//      * Any shortest path in G \ {e0} is a simple path avoiding e0.
//      * The new face adds a simple path of length (s - r.l) via brand-new
//        vertices between `a` and `b`.
//      * Therefore, if dist_G\e0(a, b) + (s - r.l) is in {4, 8, 16, 32, 64},
//        placing size `s` is mathematically guaranteed to form a simple dyadic
//        cycle in G \ {e0} and is rejected in O(1) BEFORE calling place() or
//        building the flow network.
//   2. Reuses the precomputed BFS distance table inside cyc_free():
//      When `s > r.l + 1` (at least one new vertex added), the existing graph G
//      between `a` and `b` is unchanged. We reuse the BFS distances from `b`
//      computed before the loop instead of re-running BFS for every face size!
// ============================================================================

#include <iostream>
#include <vector>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <atomic>
#include <omp.h>
#include <fstream>
#include <unordered_set>
#include <unordered_map>
#include <string>

// ---- global / per-job counters -------------------------------------------------------
static std::atomic<long> cap_hits(0);
static thread_local long job_cap_hits = 0;
static thread_local long job_witnesses = 0;
static thread_local int cur_job = -1;

static const int MAXV = 2000;
static const int DY[] = {4, 8, 16, 32, 64};
static const int NUM_DY = 5;

static const int DEFAULT_SIZES[] = {3, 5, 6, 7, 9, 10, 11, 12, 13};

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
    int nfaces;      // faces placed so far; 0 = only the root square exists
    int deg[MAXV];
    int adj[MAXV][3];
    std::vector<int> B;    // boundary cycle (vertex ids)
    std::vector<int> dep;  // dep[k] = depth of boundary edge B[k] -> B[k+1]

    Patch() { // starting face (5,fb)
        n = 5;
        nfaces = 0;
        std::memset(deg, 0, sizeof(deg));
        addEdge(0, 1); addEdge(1, 2); addEdge(2, 3); addEdge(3, 4); addEdge(4, 0);
        B = {0, 1, 2, 3, 4};
        dep = {0, 0, 0, 0, 0};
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
};

#include "cut3.h"

struct BitmaskN {
    uint64_t w[(MAXV + 63) / 64];
    inline void clear() { for (auto& x : w) x = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void unset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
};

// Depth-first simple path search with reachability and premature-target pruning.
bool cyc_dfs(const Patch& p, int v, int rem, int target, const int dist[], BitmaskN& vis) {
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
        if ((v == 0 && w == 1) || (v == 1 && w == 0)) continue; // avoid e0

        int d = dist[w];
        if (d < 0 || d > rem - 1) continue;

        vis.set(w);
        if (cyc_dfs(p, w, rem - 1, target, dist, vis)) {
            vis.unset(w);
            return true;
        }
        vis.unset(w);
    }
    return false;
}

// Computes BFS distances from `src` in G \ {e0} (before placing a new face).
static inline void compute_bfs_avoiding_e0(const Patch& p, int src, int dist[]) {
    static thread_local int q[MAXV];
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

// Exact pre-placement cycle-extension prune:
// If a shortest path of length `d = dist_from_b[a]` exists in G \ {e0}, it is a simple
// path in G \ {e0}. Adding a new path of length `jn = s - r.l` (whose internal vertices
// are brand-new) between `a` and `b` closes a simple cycle of length `d + jn` in G \ {e0}
// unless `jn == 1` and `(a, b) == e0` (which is impossible since 0-1 is already an edge).
static inline bool hits_shortest_path_dyadic_cycle(int d_ab, int jn) {
    if (d_ab < 0) return false;
    const int cyc_len = d_ab + jn;
    for (int k = 0; k < NUM_DY; ++k) {
        if (cyc_len == DY[k]) return true;
    }
    return false;
}

// Returns true iff the new edge x-y closes NO cycle of a forbidden length (DY) avoiding e0.
bool cyc_free(const Patch& p, int x, int y) {
    static thread_local int dist[MAXV];
    static thread_local int q[MAXV];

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
        if (L - 1 == dist[x]) return false; // O(1) exact shortest-path match

        if (cyc_dfs(p, x, L - 1, y, dist, vis)) {
            return false;
        }
    }
    return true;
}

struct Run {
    int d, i, j, l;
    bool contains_e0;
};

static int classify(const Patch& p, int R, Run& r) {
    static thread_local std::vector<int> opens;
    opens.clear();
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

bool place(Patch& p, const Run& r, int s, UndoInfo& info) {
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
        if (p.n + jn - 1 > MAXV) { cap_hits++; job_cap_hits++; return false; }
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

void undo(Patch& p, const UndoInfo& info) {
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

static std::atomic<long> witnesses_printed(0);
static std::atomic<long> witnesses_done(0);
static std::string g_witfile;
static std::unordered_set<std::string> g_witseen;

void print_witness(const Patch& p, const std::vector<std::pair<int,int>>& sizes_list, int thread_id) {
    witnesses_printed++;
    job_witnesses++;

    std::string edges = "[";
    bool first = true;
    for (int u = 0; u < p.n; ++u) {
        for (int i = 0; i < p.deg[u]; ++i) {
            int v = p.adj[u][i];
            if (u < v) {
                if (!first) edges += ", ";
                edges += "(" + std::to_string(u) + ", " + std::to_string(v) + ")";
                first = false;
            }
        }
    }
    edges += "]";

    std::string rep = "\n================= WITNESS REPORT (Worker " + std::to_string(thread_id) + ") ================\n";
    rep += "• Vertices: " + std::to_string(p.n) + "\n";
    rep += "• Faces Placed (" + std::to_string(sizes_list.size()) + "): ";
    for (const auto& pr : sizes_list)
        rep += "(" + std::to_string(pr.first) + "," + std::to_string(pr.second) + ") ";
    rep += "\n• Boundary B: [";
    for (size_t i = 0; i < p.B.size(); ++i)
        rep += std::to_string(p.B[i]) + (i + 1 < p.B.size() ? ", " : "");
    rep += "]\n• Edges for score_patch.py:\n" + edges;
    rep += "\n=========================================================\n";

    #pragma omp critical
    {
        if (g_witfile.empty()) {
            std::cout << rep;
        } else if (g_witseen.insert(edges).second) {
            std::ofstream out(g_witfile, std::ios::app);
            out << rep;
            std::cout << "[witness] job " << cur_job << ": " << p.n << " vertices, " << sizes_list.size()
                      << " faces -> saved to " << g_witfile << " (" << g_witseen.size() << " stored)\n";
        } else {
            std::cout << "[witness] job " << cur_job << ": duplicate of a stored witness (skipped)\n";
        }
    }
}

static void face_choices_for(const Run& r, const std::vector<int>& allowed, std::vector<int>& out) {
    out = allowed;
    if (r.contains_e0) {
        out.push_back(4);
        out.push_back(8);
        out.push_back(16);
    }
}

int dfs_search(Patch& p, int R, const std::vector<int>& allowed_sizes, uint64_t limit,
               uint64_t& job_nodes, std::vector<std::pair<int,int>>& sizes_list, int thread_id) {
    job_nodes++;
    if (job_nodes % 5000000 == 0) {
        #pragma omp critical
        {
            std::cout << "[Worker " << thread_id << " job " << cur_job << "] Visited " << job_nodes
                      << " nodes | Stack depth: " << sizes_list.size() << std::endl;
        }
    }
    if (job_nodes > limit) return -1;

    Run r;
    int c = classify(p, R, r);
    if (c == 1) {
        print_witness(p, sizes_list, thread_id);
        return 0;
    }
    if (c == 0) return 0;

    // Precompute shortest-path distance between endpoints a and b in G \ {e0} ONCE for this run
    int base_dist[MAXV];
    const int a = p.B[r.i];
    const int b = p.B[r.j];
    compute_bfs_avoiding_e0(p, b, base_dist);
    const int d_ab = base_dist[a];

    const int n_allowed = (int)allowed_sizes.size();
    const int n_choices = n_allowed + (r.contains_e0 ? 3 : 0);

    UndoInfo info;
    for (int ci = 0; ci < n_choices; ++ci) {
        const int s = (ci < n_allowed) ? allowed_sizes[ci] : (4 << (ci - n_allowed));
        if (p.nfaces == 0 && (s == 3 || s == 4)) continue;
        const int jn = s - r.l;
        if (jn < 1) continue;

        // 100% sound O(1) pre-filter: if shortest path in G \ {e0} + new path == dyadic, skip immediately!
        if (hits_shortest_path_dyadic_cycle(d_ab, jn)) {
            continue;
        }

        if (!place(p, r, s, info)) continue;

        if (placement_creates_small_cut(p, info.added[0].u, info.added.back().v)) {
            undo(p, info);
            continue;
        }
        if (cyc_free(p, info.added[0].u, info.added[0].v)) {
            sizes_list.push_back({r.d, s});
            int res = dfs_search(p, R, allowed_sizes, limit, job_nodes, sizes_list, thread_id);
            sizes_list.pop_back();
            if (res == -1) {
                undo(p, info);
                return -1;
            }
        }
        undo(p, info);
    }
    return 0;
}

static void enum_prefixes(Patch& p, int R, const std::vector<int>& allowed, int depth,
                          std::vector<int>& prefix, std::vector<std::vector<int>>& jobs,
                          const std::unordered_set<std::string>& done, size_t& skipped);

static std::string prefix_str(const std::vector<int>& v, size_t k) {
    if (k == 0) return "-";
    std::string s;
    for (size_t i = 0; i < k; ++i) { if (i) s += ','; s += std::to_string(v[i]); }
    return s;
}

static bool covered(const std::vector<int>& v, const std::unordered_set<std::string>& done) {
    for (size_t k = 0; k <= v.size(); ++k) if (done.count(prefix_str(v, k))) return true;
    return false;
}

static void enum_prefixes(Patch& p, int R, const std::vector<int>& allowed, int depth,
                          std::vector<int>& prefix, std::vector<std::vector<int>>& jobs,
                          const std::unordered_set<std::string>& done, size_t& skipped) {
    if (covered(prefix, done)) { skipped++; return; }
    Run r;
    int c = classify(p, R, r);
    if (c == 0) return;
    if (c == 1 || (int)prefix.size() == depth) { jobs.push_back(prefix); return; }

    int base_dist[MAXV];
    const int a = p.B[r.i];
    const int b = p.B[r.j];
    compute_bfs_avoiding_e0(p, b, base_dist);
    const int d_ab = base_dist[a];

    std::vector<int> choices;
    face_choices_for(r, allowed, choices);
    UndoInfo info;
    for (int s : choices) {
        const int jn = s - r.l;
        if (jn < 1) continue;
        if (p.nfaces == 0 && (s == 3 || s == 4)) continue;
        if (hits_shortest_path_dyadic_cycle(d_ab, jn)) {
            continue;
        }

        if (!place(p, r, s, info)) continue;
        if (placement_creates_small_cut(p, info.added[0].u, info.added.back().v)) {
            undo(p, info);
            continue;
        }
        if (cyc_free(p, info.added[0].u, info.added[0].v)) {
            prefix.push_back(s);
            enum_prefixes(p, R, allowed, depth, prefix, jobs, done, skipped);
            prefix.pop_back();
        }
        undo(p, info);
    }
}

static std::string config_tag() {
    std::string t = "MAXV" + std::to_string(MAXV) + ";DY=";
    for (int k = 0; k < NUM_DY; ++k) { if (k) t += ','; t += std::to_string(DY[k]); }
    t += ";SZ=";
    bool first = true;
    for (int s : DEFAULT_SIZES) { if (!first) t += ','; t += std::to_string(s); first = false; }
    t += ";root=5,fb;d0fix=explicit;cut=v2";
    return t;
}

int main(int argc, char* argv[]) {
    std::cout << std::unitbuf;
    setvbuf(stdout, nullptr, _IONBF, 0);
    if (argc < 3) {
        std::cout << "Usage: grow4_optimized9 <R> <cap_per_job> [max_face_size=13] [split_depth=4] [state_file]\n"
                  << "  cap_per_job: a job hitting it is left OPEN (not lost): rerun with a larger split_depth and the same state_file;\n"
                  << "               finished jobs are stored as prefixes (U = no witness, W = witnesses), so they are skipped at any depth.\n"
                  << "               A job that dropped branches at MAXV is also left open (raise MAXV; the header then changes).\n"
                  << "  state_file: first line '# R=.. size=.. mode=.. cfg=..' must match on resume; delete it when changing R, max_face_size or the code constants.\n";
        return 1;
    }
    int R = std::atoi(argv[1]);
    uint64_t limit_per_job = std::strtoull(argv[2], nullptr, 10);
    int max_s = (argc > 3) ? std::atoi(argv[3]) : 13;
    int depth = (argc > 4) ? std::atoi(argv[4]) : 4;
    std::string statefile = (argc > 5) ? argv[5] : "";

    std::vector<int> active_sizes;
    for (int s : DEFAULT_SIZES) if (s <= max_s) active_sizes.push_back(s);

    std::cout << "========================================================\n"
              << "  PARALLEL SEARCH v9 (Hoisted BFS Cycle Prune): R=" << R << ", max_size=" << max_s << ", split depth=" << depth << "\n"
              << "  Cap per job: " << limit_per_job << " nodes, MAXV=" << MAXV << ", 3-connectivity prune ON\n"
              << "  Threads available: " << omp_get_max_threads() << "\n"
              << "========================================================\n";

    std::unordered_set<std::string> done;
    long resumed_witnesses = 0;
    std::string header = "# R=" + std::to_string(R) + " size=" + std::to_string(max_s)
                       + " mode=audit_z cfg=" + config_tag();
    if (!statefile.empty()) {
        std::ifstream in(statefile);
        std::string line;
        bool first = true;
        while (std::getline(in, line)) {
            if (line.empty()) continue;
            if (first) {
                first = false;
                if (line != header) {
                    std::cout << "ERROR: state file header '" << line << "' does not match '" << header
                              << "'. Delete the file or use matching R, max_face_size and code configuration.\n";
                    return 2;
                }
                continue;
            }
            if (line.size() > 2 && line[0] == 'U' && line[1] == ' ') {
                done.insert(line.substr(2));
            } else if (line.size() > 2 && line[0] == 'W' && line[1] == ' ') {
                std::string rest = line.substr(2);
                size_t sp = rest.rfind(' ');
                if (sp != std::string::npos) {
                    std::string pre = rest.substr(0, sp);
                    long cnt = std::atol(rest.substr(sp + 1).c_str());
                    if (done.insert(pre).second) resumed_witnesses += cnt;
                }
            }
        }
        if (first) { std::ofstream out(statefile, std::ios::app); out << header << "\n"; }
        std::cout << "[*] State: " << done.size() << " finished prefixes loaded from " << statefile
                  << " (" << resumed_witnesses << " witnesses recorded in earlier passes)\n";
    }

    if (!statefile.empty()) {
        g_witfile = statefile + ".witnesses";
        std::ifstream win(g_witfile);
        std::string wl;
        while (std::getline(win, wl)) if (!wl.empty() && wl[0] == '[') g_witseen.insert(wl);
        std::cout << "[*] Witness file: " << g_witfile << " (" << g_witseen.size() << " witnesses already stored)\n";
    }

    Patch root;
    std::vector<std::vector<int>> jobs;
    std::vector<int> prefix;
    size_t skipped = 0;
    enum_prefixes(root, R, active_sizes, depth, prefix, jobs, done, skipped);
    std::cout << "[*] Jobs to run: " << jobs.size() << " (subtrees skipped as already finished: " << skipped << ")\n";

    std::atomic<uint64_t> total_nodes_all(0);
    std::atomic<int> jobs_unsat(0), jobs_witness(0), jobs_open(0), jobs_dropped(0), jobs_failed(0), jobs_finished(0);
    std::atomic<int> running(0);
    auto t0 = std::chrono::high_resolution_clock::now();
    std::string openfile = statefile.empty() ? "" : statefile + ".open";
    if (!openfile.empty()) { std::ofstream clr(openfile, std::ios::trunc); }

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        int tid = omp_get_thread_num();
        cur_job = ji;
        job_cap_hits = 0;
        job_witnesses = 0;
        running++;

        Patch p;
        std::vector<std::pair<int,int>> sizes_list;
        bool ok = true;
        for (int s : jobs[ji]) {
            Run r;
            if (classify(p, R, r) != 2) { ok = false; break; }
            UndoInfo tmp;
            if (!place(p, r, s, tmp)) { ok = false; break; }
            sizes_list.push_back({r.d, s});
        }
        if (!ok) {
            #pragma omp critical
            std::cout << "ERROR: replay failed for job " << ji << "\n";
            jobs_failed++; running--;
            continue;
        }

        uint64_t job_nodes = 0;
        int res = dfs_search(p, R, active_sizes, limit_per_job, job_nodes, sizes_list, tid);
        total_nodes_all += job_nodes;
        std::string ps = prefix_str(jobs[ji], jobs[ji].size());

        if (res == -1) {
            jobs_open++;
            #pragma omp critical
            {
                std::cout << "[open] job " << ji << " hit the cap (" << job_nodes << " nodes), prefix " << ps << "\n";
                if (!openfile.empty()) { std::ofstream out(openfile, std::ios::app); out << ps << "\n"; }
            }
        } else if (job_cap_hits > 0) {
            jobs_dropped++;
            #pragma omp critical
            {
                std::cout << "[incomplete] job " << ji << " dropped " << job_cap_hits
                          << " branches at MAXV, prefix " << ps << "\n";
                if (!openfile.empty()) { std::ofstream out(openfile, std::ios::app); out << ps << "\n"; }
            }
        } else {
            witnesses_done += job_witnesses;
            if (job_witnesses > 0) jobs_witness++; else jobs_unsat++;
            if (!statefile.empty()) {
                #pragma omp critical
                {
                    std::ofstream out(statefile, std::ios::app);
                    if (job_witnesses > 0) out << "W " << ps << " " << job_witnesses << "\n";
                    else                   out << "U " << ps << "\n";
                }
            }
        }
        running--;
        int fin = ++jobs_finished;
        if (fin % 25 == 0 || fin == (int)jobs.size()) {
            double el = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - t0).count();
            #pragma omp critical
            std::cout << "[progress] finished " << fin << "/" << jobs.size() << " | unsat " << jobs_unsat.load()
                      << " | with witnesses " << jobs_witness.load()
                      << " | open " << (jobs_open.load() + jobs_dropped.load()) << " | running " << running.load()
                      << " | total nodes " << total_nodes_all.load() << " | " << (int)el << " s\n";
        }
    }

    auto t1 = std::chrono::high_resolution_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();

    const bool complete = (jobs_open == 0 && jobs_failed == 0 && jobs_dropped == 0 && cap_hits == 0);
    const long total_witnesses = witnesses_done.load() + resumed_witnesses;

    std::cout << "\n=================== SEARCH COMPLETE ===================\n";
    std::cout << "(3-connectivity prune ON, MAXV=" << MAXV << ", R=" << R << ", max_size=" << max_s << ", split depth " << depth << ")\n";
    if (cap_hits > 0)
        std::cout << "WARNING: " << cap_hits.load() << " branches dropped at MAXV. UNSAT / COMPLETE claims are INCOMPLETE; raise MAXV.\n";
    if (!complete) {
        std::cout << "STATUS: INCONCLUSIVE (" << jobs_open << " jobs hit the node cap, " << jobs_dropped
                  << " dropped branches at MAXV, " << jobs_failed << " failed; " << jobs_unsat + jobs_witness
                  << " finished cleanly in this pass). Witnesses so far: " << total_witnesses
                  << " in finished jobs (" << witnesses_printed.load() << " printed in this pass).\n"
                  << "        Rerun with the SAME state_file and a larger split_depth"
                  << (openfile.empty() ? "" : " (open prefixes are in " + openfile + ")") << "\n";
    } else if (total_witnesses > 0) {
        std::cout << "STATUS: ENUMERATION COMPLETE (" << total_witnesses << " witness patches in total: "
                  << witnesses_done.load() << " from this pass, " << resumed_witnesses << " from earlier passes)\n";
    } else {
        std::cout << "STATUS: PROVEN UNSAT / IMPOSSIBLE (all " << jobs.size() << " jobs in this pass, plus " << skipped
                  << " subtrees finished earlier, no witnesses)\n";
    }
    std::cout << "Total Nodes Evaluated: " << total_nodes_all << " (excludes the prefix enumeration)\n";
    std::cout << "Wall-Clock Time:       " << elapsed << "s\n";
    std::cout << "=======================================================\n";
    return 0;
}