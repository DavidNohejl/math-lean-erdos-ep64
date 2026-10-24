// ============================================================================
// File: grow4_optimized7.cpp   (v6 search tree, unchanged; faster + quieter)
// v7 vs v6: IDENTICAL search tree, node counts, witnesses and state-file format/header
//   (a v6 state file can be resumed by v7). Only constant factors and output changed:
//   * place(): moves/swaps instead of copying B, dep, newv; no temporary path vector.
//   * dfs_search(): face sizes iterated in place (no per-node vector copy).
//   * classify(): no modulo in the inner loop.
//   * cut3.h: the two endpoint checks share one flow-network build.
//   * progress line every 5M nodes per worker (was 500k).
//   * witnesses go to <state_file>.witnesses (deduplicated by edge list, also against
//     earlier runs); the console gets one short line per witness. Without a state file
//     the full report is still printed to the console as before.
// Pipeline: Erdős–Gyárfás via exempt-edge Hypothesis E (Audit Zone Z)
// Config: root=(4,3) [fa=4, fb=3], depth-0 fix ENABLED (dep(fa)=0, dep(fb)=0)
// Mode: Exhaustive enumeration (continues on witness, counts all completions)
// Pruning: 3-connectivity (cut3.h) + dyadic cycle avoidance (4,8,16,32,64 avoiding e0)
//
// Changes vs v5 (soundness of the reported status):
//   * Per-job witness count and per-job MAXV-drop count. A job is recorded as
//       "U <prefix>"          : finished, no witness, nothing dropped
//       "W <prefix> <count>"  : finished, <count> witnesses, nothing dropped
//     A job that hit the node cap OR dropped a branch at MAXV is left OPEN.
//   * Final STATUS is only "PROVEN UNSAT" / "ENUMERATION COMPLETE" when nothing is open,
//     failed, or dropped; witness counts of earlier passes (W lines) are included.
//   * State-file header now also encodes MAXV, dyadic lengths, face-size table, root and
//     depth-0 rule, so incompatible runs cannot be resumed by accident.
//   * cut3.h: closed graphs are now checked too (flow a -> b).
//   * MAXV guard off-by-one fixed; depth-0 rule uses an explicit flag instead of n == 4;
//     undo() restores adjacency order exactly; cheaper run selection; dead code removed.
//
// State file header format:
//   # R=<R> size=<max_s> mode=audit_z cfg=<config tag>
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
// Branches dropped because MAXV was reached (all threads, including the serial prefix
// enumeration). Any non-zero value makes every UNSAT / COMPLETE claim incomplete.
static std::atomic<long> cap_hits(0);
// Same, but only for the job currently running on this thread (reset before each job).
static thread_local long job_cap_hits = 0;
// Witnesses found by the job currently running on this thread (reset before each job).
static thread_local long job_witnesses = 0;
// Index of the job running on this thread (only for log lines).
static thread_local int cur_job = -1;

static const int MAXV = 800;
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
    int nfaces;      // faces placed so far; 0 = only the root square exists
    int deg[MAXV];
    int adj[MAXV][3];
    std::vector<int> B;    // boundary cycle (vertex ids)
    std::vector<int> dep;  // dep[k] = depth of boundary edge B[k] -> B[k+1]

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

    // Swap-remove. If edges are removed in the reverse order of insertion (as undo() does),
    // each entry is the last one in its list, so adjacency order is restored exactly.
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
// Looks for a path of exactly `rem` more edges from v to `target` that avoids e0.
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

        // 1. Premature target entry prune: target y can ONLY be visited at rem == 1
        if (w == target) continue;

        if (vis.test(w)) continue;
        if ((v == 0 && w == 1) || (v == 1 && w == 0)) continue; // avoid e0

        int d = dist[w];
        // 2. Shortest-path distance bound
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

// Returns true iff the new edge x-y closes NO cycle of a forbidden length (DY) avoiding e0.
// Only the first edge of a newly placed path needs testing: new chain vertices have
// degree 2, so any new cycle must traverse the whole chain, including that first edge.
bool cyc_free(const Patch& p, int x, int y) {
    static thread_local int dist[MAXV];
    static thread_local int q[MAXV];

    std::memset(dist, -1, sizeof(int) * p.n);
    int head = 0, tail = 0;

    // BFS from y in the graph without e0 and without the edge x-y.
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
    // Mark target y as visited so path does not hit y until rem == 1
    vis.set(y);

    for (int k = 0; k < NUM_DY; ++k) {
        int L = DY[k];
        if (L > p.n || L - 1 < dist[x]) continue;

        if (cyc_dfs(p, x, L - 1, y, dist, vis)) {
            return false;
        }
    }
    return true;
}

// A "run" is a stretch of boundary between two consecutive open vertices.
struct Run {
    int d, i, j, l;
    bool contains_e0;
};

// Computes the run to expand next (smallest depth d; ties -> first in boundary order,
// which is exactly what the former stable_sort + rs[0] selected).
// Return value:
//   0 : dead end (exactly one open vertex => cannot be completed)
//   1 : leaf / witness (no open vertex, or the next run already has depth > R)
//   2 : expand `r`
// Open vertices are counted once here (v5 counted them twice per node).
static int classify(const Patch& p, int R, Run& r) {
    static thread_local std::vector<int> opens;  // reused buffer, no allocation per node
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
        int idx1 = i;  // walks i, i+1, ... (wrapping) without a modulo per step
        for (int t = 0; t < l; ++t) {
            int idx2 = (idx1 + 1 == m) ? 0 : idx1 + 1;
            int cur_d = p.dep[idx1];
            if (cur_d < min_d) min_d = cur_d;

            int u = p.B[idx1], v = p.B[idx2];
            if ((u == 0 && v == 1) || (u == 1 && v == 0)) has_e0 = true;
            idx1 = idx2;
        }
        Run cand{min_d + 1, i, j, l, has_e0};
        if (!have || cand.d < r.d) { r = cand; have = true; }  // strict <: first minimum wins
    }
    return (r.d > R) ? 1 : 2;
}

// Places a face of size s over run r: adds a path of (s - l) edges from B[r.i] to B[r.j].
// Returns false (with p and info untouched) if the placement is impossible.
bool place(Patch& p, const Run& r, int s, UndoInfo& info) {
    const int i = r.i, j = r.j, l = r.l;
    int m = (int)p.B.size();
    int a = p.B[i];
    int b = p.B[j];
    int jn = s - l;
    if (jn < 1) return false;

    std::vector<int> newv;
    if (jn == 1) {
        // Single new edge a-b: must not be a loop or a parallel edge.
        if (a == b || p.hasEdge(a, b)) return false;
    } else {
        // New vertex ids are p.n .. p.n + jn - 2, all must be < MAXV.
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

    // Depth-0 rule: the very first face, placed across e0 (the fb face), gets depth 0.
    // Explicit flag instead of the old `p.n == 4` proxy. (At the root the first run in
    // boundary order is the one containing e0, so behaviour is identical to v5.)
    const bool first_face_across_e0 = (p.nfaces == 0 && r.contains_e0);
    int assigned_d = first_face_across_e0 ? 0 : r.d;
    for (size_t t = 0; t <= newv.size(); ++t) ed.push_back(assigned_d);

    if (seq.size() < 3) return false;

    // --- from here on nothing can fail: fill the undo record and mutate the patch ---
    // Swap instead of copy: the old boundary goes into `info`, the stale buffers that come
    // back are overwritten right below. (Same resulting state as copying.)
    info.old_B.swap(p.B);
    info.old_dep.swap(p.dep);
    info.old_n = p.n;
    info.newv.swap(newv);
    info.added.clear();

    // Path a -> newv... -> b, edges added in this order (undo() removes them in reverse).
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
    // Reverse order of insertion: restores adjacency lists exactly (see removeEdge).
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

// witnesses_printed : every witness ever printed by this run, including those of jobs that
//                     later turn out to be open (those will be printed again on a rerun).
// witnesses_done    : witnesses of jobs that finished cleanly (the number that is stored
//                     in W lines and that the final status relies on).
static std::atomic<long> witnesses_printed(0);
static std::atomic<long> witnesses_done(0);

// Witness output. With a state file, witnesses are appended to g_witfile (one report block
// each, same format as the old console report; the edge list is the line starting with '[')
// and deduplicated by edge list (g_witseen, preloaded from the file at start-up, so a job
// that is re-run after hitting the cap does not store its witnesses twice). The console only
// gets a one-line note. Without a state file the full report goes to the console.
// The witness COUNTERS are unaffected by deduplication (they count every leaf reached).
static std::string g_witfile;                       // empty => console report
static std::unordered_set<std::string> g_witseen;   // edge lists already stored (guarded by omp critical)

void print_witness(const Patch& p, const std::vector<std::pair<int,int>>& sizes_list, int thread_id) {
    witnesses_printed++;
    job_witnesses++;

    // Edge list text (also the dedupe key).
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

// Candidate face sizes for a run; runs containing e0 may additionally use 4, 8, 16.
static void face_choices_for(const Run& r, const std::vector<int>& allowed, std::vector<int>& out) {
    out = allowed;
    if (r.contains_e0) {
        out.push_back(4);
        out.push_back(8);
        out.push_back(16);
    }
}

// Returns 0 when the subtree was searched completely, -1 when the node limit was hit.
// (Witnesses are counted in job_witnesses; they do not change the return value.)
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
    if (c == 1) {            // closed graph, or next run already deeper than R
        print_witness(p, sizes_list, thread_id);
        return 0;
    }
    if (c == 0) return 0;    // exactly one open vertex: dead end

    // Candidate sizes in the same order as face_choices_for(): allowed sizes, then 4, 8, 16
    // when the run contains e0 (iterated in place; no per-node vector copy).
    const int n_allowed = (int)allowed_sizes.size();
    const int n_choices = n_allowed + (r.contains_e0 ? 3 : 0);

    UndoInfo info;
    for (int ci = 0; ci < n_choices; ++ci) {
        const int s = (ci < n_allowed) ? allowed_sizes[ci] : (4 << (ci - n_allowed));  // 4, 8, 16
        if (s - r.l < 1) continue;
        if (!place(p, r, s, info)) continue;

        // 3-connectivity prune (also checks the closed-graph case, see cut3.h)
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


// ---- job split by prefix; state file stores PREFIXES, so it survives changing the split depth ----
static void enum_prefixes(Patch& p, int R, const std::vector<int>& allowed, int depth,
                          std::vector<int>& prefix, std::vector<std::vector<int>>& jobs,
                          const std::unordered_set<std::string>& done, size_t& skipped);

static std::string prefix_str(const std::vector<int>& v, size_t k) {
    if (k == 0) return "-";
    std::string s;
    for (size_t i = 0; i < k; ++i) { if (i) s += ','; s += std::to_string(v[i]); }
    return s;
}

// True if the prefix itself or any shorter prefix of it is already finished.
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
    std::vector<int> choices;
    face_choices_for(r, allowed, choices);
    UndoInfo info;
    for (int s : choices) {
        if (s - r.l < 1) continue;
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

// Everything that can change the search result but is not a command-line argument.
// Stored in the state-file header so incompatible runs cannot be resumed.
static std::string config_tag() {
    std::string t = "MAXV" + std::to_string(MAXV) + ";DY=";
    for (int k = 0; k < NUM_DY; ++k) { if (k) t += ','; t += std::to_string(DY[k]); }
    t += ";SZ=";
    bool first = true;
    for (int s : DEFAULT_SIZES) { if (!first) t += ','; t += std::to_string(s); first = false; }
    t += ";root=4,3;d0fix=explicit;cut=v2";   // bump `cut=` / `root=` when those rules change
    return t;
}

int main(int argc, char* argv[]) {
    std::cout << std::unitbuf;           // every line is flushed at once (fixes stale Tee-Object output)
    setvbuf(stdout, nullptr, _IONBF, 0);
    if (argc < 3) {
        std::cout << "Usage: grow4_optimized6 <R> <cap_per_job> [max_face_size=13] [split_depth=4] [state_file]\n"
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
              << "  PARALLEL SEARCH v6: R=" << R << ", max_size=" << max_s << ", split depth=" << depth << "\n"
              << "  Cap per job: " << limit_per_job << " nodes, MAXV=" << MAXV << ", 3-connectivity prune ON\n"
              << "  Threads available: " << omp_get_max_threads() << "\n"
              << "========================================================\n";

    // ---- load state ----
    // done: prefixes of finished subtrees (both U and W lines).
    // resumed_witnesses: sum of W counts, i.e. witnesses of subtrees finished in earlier passes.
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
                // "W <prefix> <count>"; only count a prefix once, even if the file lists it twice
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

    // ---- witness file: <state_file>.witnesses, preload the edge lists already stored ----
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
    // unsat   : finished, no witness      witness : finished, >= 1 witness
    // open    : node cap hit              dropped : finished searching but lost branches at MAXV
    std::atomic<int> jobs_unsat(0), jobs_witness(0), jobs_open(0), jobs_dropped(0), jobs_failed(0), jobs_finished(0);
    std::atomic<int> running(0);
    auto t0 = std::chrono::high_resolution_clock::now();
    std::string openfile = statefile.empty() ? "" : statefile + ".open";
    if (!openfile.empty()) { std::ofstream clr(openfile, std::ios::trunc); }

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        int tid = omp_get_thread_num();
        cur_job = ji;
        job_cap_hits = 0;      // per-job bookkeeping (thread_local, reset for every job)
        job_witnesses = 0;
        running++;

        // Replay the prefix to reach the job's root node.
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
            // node cap hit: not finished; any witnesses it printed will be printed again on rerun
            jobs_open++;
            #pragma omp critical
            {
                std::cout << "[open] job " << ji << " hit the cap (" << job_nodes << " nodes), prefix " << ps << "\n";
                if (!openfile.empty()) { std::ofstream out(openfile, std::ios::app); out << ps << "\n"; }
            }
        } else if (job_cap_hits > 0) {
            // search ended but branches were lost at MAXV: the job is NOT proven; never write U/W
            jobs_dropped++;
            #pragma omp critical
            {
                std::cout << "[incomplete] job " << ji << " dropped " << job_cap_hits
                          << " branches at MAXV, prefix " << ps << "\n";
                if (!openfile.empty()) { std::ofstream out(openfile, std::ios::app); out << ps << "\n"; }
            }
        } else {
            // clean finish: record as U (no witness) or W (with count)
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

    // A claim of completeness needs ALL of: no open job, no failed replay, no dropped branch
    // anywhere (including the serial prefix enumeration, which also counts in cap_hits).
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