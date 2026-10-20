// ============================================================================
// File: grow4_optimized5.cpp
// Pipeline: Erdős–Gyárfás via exempt-edge Hypothesis E (Audit Zone Z)
// Config: root=(4,3) [fa=4, fb=3], depth-0 fix ENABLED (dep(fa)=0, dep(fb)=0)
// Mode: Exhaustive enumeration (continues on witness, counts all completions)
// Pruning: 3-connectivity (cut3.h) + dyadic cycle avoidance (4,8,16,32,64 avoiding e0)
// State file header format: # R=<R> size=<max_s> mode=audit_z
// ============================================================================

#include <iostream>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <climits>
#include <atomic>
#include <omp.h>
#include <fstream>
#include <set>
#include <unordered_set>
#include <string>
static std::atomic<long> cap_hits(0);
static thread_local int cur_job = -1;  // branches dropped because MAXV was reached

static const int MAXV = 400;
static const int DY[] = {4, 8, 16, 32, 64};
static const int NUM_DY = 5;

static const int DEFAULT_SIZES[] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14};
static const int NUM_DEFAULT_SIZES = 10;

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
    int deg[MAXV];
    int adj[MAXV][3];
    std::vector<int> B;
    std::vector<int> dep;

    Patch() {
        n = 4;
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
};

#include "cut3.h"

struct BitmaskN {
    uint64_t w[(MAXV + 63) / 64];
    inline void clear() { for (auto& x : w) x = 0; }
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline void unset(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
};

// Depth-first simple path search with reachability, premature-target, and parity pruning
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

struct Run {
    int d, i, j, l;
    bool contains_e0;
    bool operator<(const Run& other) const {
        return d < other.d;
    }
};

std::vector<Run> get_runs(const Patch& p) {
    int m = (int)p.B.size();
    std::vector<int> opens;
    opens.reserve(m);
    for (int i = 0; i < m; ++i) {
        if (p.deg[p.B[i]] == 2) opens.push_back(i);
    }
    if (opens.size() <= 1) return {};

    std::vector<Run> out;
    out.reserve(opens.size());
    int num_open = (int)opens.size();

    for (int k = 0; k < num_open; ++k) {
        int i = opens[k];
        int j = opens[(k + 1) % num_open];
        int l = (j - i) % m;
        if (l <= 0) l += m;

        int min_d = INT32_MAX;
        bool has_e0 = false;
        for (int t = 0; t < l; ++t) {
            int idx1 = (i + t) % m;
            int idx2 = (i + t + 1) % m;
            int cur_d = p.dep[idx1];
            if (cur_d < min_d) min_d = cur_d;

            int u = p.B[idx1], v = p.B[idx2];
            if ((u == 0 && v == 1) || (u == 1 && v == 0)) {
                has_e0 = true;
            }
        }
        out.push_back({min_d + 1, i, j, l, has_e0});
    }
    return out;
}

bool place(Patch& p, int i, int j, int l, int s, int d, UndoInfo& info) {
    int m = (int)p.B.size();
    int a = p.B[i];
    int b = p.B[j];
    int jn = s - l;
    if (jn < 1) return false;

    std::vector<int> newv;
    if (jn == 1) {
        if (a == b || p.hasEdge(a, b)) return false;
    } else {
        if (p.n + jn - 1 >= MAXV) { cap_hits++; return false; }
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

    // At root / first face placement across e0 (fb), assign depth 0
    int assigned_d = (p.n == 4) ? 0 : d;
    for (size_t t = 0; t <= newv.size(); ++t) ed.push_back(assigned_d);

    if (seq.size() < 3) return false;

    info.old_B = p.B;
    info.old_dep = p.dep;
    info.old_n = p.n;
    info.newv = newv;
    info.added.clear();

    std::vector<int> path;
    path.reserve(newv.size() + 2);
    path.push_back(a);
    for (int v : newv) path.push_back(v);
    path.push_back(b);

    for (size_t t = 0; t + 1 < path.size(); ++t) {
        int u = path[t], w = path[t + 1];
        p.addEdge(u, w);
        info.added.push_back({u, w});
    }

    p.n += (int)newv.size();
    p.B = seq;
    p.dep = ed;
    return true;
}

void undo(Patch& p, const UndoInfo& info) {
    for (const auto& e : info.added) {
        p.removeEdge(e.u, e.v);
    }
    for (int v : info.newv) {
        p.deg[v] = 0;
    }
    p.B = info.old_B;
    p.dep = info.old_dep;
    p.n = info.old_n;
}

static std::atomic<long> witnesses_found(0);

void print_witness(const Patch& p, const std::vector<std::pair<int,int>>& sizes_list, int thread_id) {
    witness_found_count: witnesses_found++;
    #pragma omp critical
    {
        std::cout << "\n================= WITNESS REPORT (Worker " << thread_id << ") ================\n";
        std::cout << "• Vertices: " << p.n << "\n";
        std::cout << "• Faces Placed (" << sizes_list.size() << "): ";
        for (const auto& pr : sizes_list) {
            std::cout << "(" << pr.first << "," << pr.second << ") ";
        }
        std::cout << "\n• Boundary B: [";
        for (size_t i = 0; i < p.B.size(); ++i) {
            std::cout << p.B[i] << (i + 1 < p.B.size() ? ", " : "");
        }
        std::cout << "]\n• Edges for score_patch.py:\n[";
        bool first = true;
        for (int u = 0; u < p.n; ++u) {
            for (int i = 0; i < p.deg[u]; ++i) {
                int v = p.adj[u][i];
                if (u < v) {
                    if (!first) std::cout << ", ";
                    std::cout << "(" << u << ", " << v << ")";
                    first = false;
                }
            }
        }
        std::cout << "]\n=========================================================\n";
    }
}

int dfs_search(Patch& p, int R, const std::vector<int>& allowed_sizes, uint64_t limit,
               uint64_t& thread_nodes, std::vector<std::pair<int,int>>& sizes_list, int thread_id) {
    thread_nodes++;
    if (thread_nodes % 500000 == 0) {
        #pragma omp critical
        {
            std::cout << "[Worker " << thread_id << " job " << cur_job << "] Visited " << thread_nodes 
                      << " nodes | Stack depth: " << sizes_list.size() << std::endl;
        }
    }
    if (thread_nodes > limit) return -1;

    int open_count = 0;
    for (int v : p.B) {
        if (p.deg[v] == 2) open_count++;
    }

    if (open_count == 0) {
        print_witness(p, sizes_list, thread_id);
        return 0;
    }
    if (open_count == 1) return 0;

    std::vector<Run> rs = get_runs(p);
    if (rs.empty()) return 0;

    std::stable_sort(rs.begin(), rs.end());
    Run r = rs[0];

    if (r.d > R) {
        print_witness(p, sizes_list, thread_id);
        return 0;
    }

    std::vector<int> face_choices = allowed_sizes;
    if (r.contains_e0) {
        face_choices.push_back(4);
        face_choices.push_back(8);
        face_choices.push_back(16);
    }

    UndoInfo info;
    for (int s : face_choices) {
        if (s - r.l < 1) continue;
        if (!place(p, r.i, r.j, r.l, s, r.d, info)) continue;

        if (small_closed_cut(p, info.added[0].u) || small_closed_cut(p, info.added.back().v)) {
            undo(p, info);
            continue;
        }
        if (cyc_free(p, info.added[0].u, info.added[0].v)) {
            sizes_list.push_back({r.d, s});
            int res = dfs_search(p, R, allowed_sizes, limit, thread_nodes, sizes_list, thread_id);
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


// ---- job split by prefix; done-file stores PREFIXES, so it survives changing the split depth ----
static int classify(const Patch& p, int R, Run& r) {
    int open_count = 0;
    for (int v : p.B) if (p.deg[v] == 2) open_count++;
    if (open_count == 0) return 1;
    if (open_count == 1) return 0;
    std::vector<Run> rs = get_runs(p);
    if (rs.empty()) return 0;
    std::stable_sort(rs.begin(), rs.end());
    r = rs[0];
    if (r.d > R) return 1;
    return 2;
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
static std::vector<int> parse_prefix(const std::string& s) {
    std::vector<int> v;
    if (s == "-") return v;
    size_t i = 0;
    while (i < s.size()) {
        size_t j = s.find(',', i);
        if (j == std::string::npos) j = s.size();
        v.push_back(std::atoi(s.substr(i, j - i).c_str()));
        i = j + 1;
    }
    return v;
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
    std::vector<int> choices = allowed;
    if (r.contains_e0) { choices.push_back(4); choices.push_back(8); choices.push_back(16); }
    UndoInfo info;
    for (int s : choices) {
        if (s - r.l < 1) continue;
        if (!place(p, r.i, r.j, r.l, s, r.d, info)) continue;
        if (small_closed_cut(p, info.added[0].u) || small_closed_cut(p, info.added.back().v)) {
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

int main(int argc, char* argv[]) {
    std::cout << std::unitbuf;           // every line is flushed at once (fixes stale Tee-Object output)
    setvbuf(stdout, nullptr, _IONBF, 0);
    if (argc < 3) {
        std::cout << "Usage: grow4_optimized5 <R> <cap_per_job> [max_face_size=13] [split_depth=4] [state_file]\n"
                  << "  cap_per_job: a job hitting it is left OPEN (not lost): rerun with a larger split_depth and the same state_file;\n"
                  << "               finished (UNSAT) jobs are stored as prefixes, so they are skipped at any depth.\n"
                  << "  state_file: first line '# R=.. size=..' must match on resume; delete it when changing R or max_face_size.\n";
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
              << "  PARALLEL SEARCH v5: R=" << R << ", max_size=" << max_s << ", split depth=" << depth << "\n"
              << "  Cap per job: " << limit_per_job << " nodes, MAXV=" << MAXV << ", 3-connectivity prune ON\n"
              << "  Threads available: " << omp_get_max_threads() << "\n"
              << "========================================================\n";

    std::unordered_set<std::string> done;
    std::string header = "# R=" + std::to_string(R) + " size=" + std::to_string(max_s) + " mode=audit_z";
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
                              << "'. Delete the file or use matching R and max_face_size.\n";
                    return 2;
                }
                continue;
            }
            if (line.size() > 2 && line[0] == 'U' && line[1] == ' ') done.insert(line.substr(2));
        }
        if (first) { std::ofstream out(statefile, std::ios::app); out << header << "\n"; }
        std::cout << "[*] State: " << done.size() << " finished prefixes loaded from " << statefile << "\n";
    }

    Patch root;
    std::vector<std::vector<int>> jobs;
    std::vector<int> prefix;
    size_t skipped = 0;
    enum_prefixes(root, R, active_sizes, depth, prefix, jobs, done, skipped);
    std::cout << "[*] Jobs to run: " << jobs.size() << " (subtrees skipped as already finished: " << skipped << ")\n";

    std::atomic<uint64_t> total_nodes_all(0);
    std::atomic<int> jobs_unsat(0), jobs_open(0), jobs_failed(0), jobs_finished(0);
    std::atomic<int> running(0);
    auto t0 = std::chrono::high_resolution_clock::now();
    std::string openfile = statefile.empty() ? "" : statefile + ".open";
    if (!openfile.empty()) { std::ofstream clr(openfile, std::ios::trunc); }

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        int tid = omp_get_thread_num();
        cur_job = ji;
        running++;

        Patch p;
        std::vector<std::pair<int,int>> sizes_list;
        bool ok = true;
        for (int s : jobs[ji]) {
            Run r;
            if (classify(p, R, r) != 2) { ok = false; break; }
            UndoInfo tmp;
            if (!place(p, r.i, r.j, r.l, s, r.d, tmp)) { ok = false; break; }
            sizes_list.push_back({r.d, s});
        }
        if (!ok) {
            #pragma omp critical
            std::cout << "ERROR: replay failed for job " << ji << "\n";
            jobs_failed++; running--;
            continue;
        }

        uint64_t thread_nodes = 0;
        int res = dfs_search(p, R, active_sizes, limit_per_job, thread_nodes, sizes_list, tid);
        total_nodes_all += thread_nodes;
        std::string ps = prefix_str(jobs[ji], jobs[ji].size());
        if (res == 0) {
            jobs_unsat++;
            if (!statefile.empty()) {
                #pragma omp critical
                { std::ofstream out(statefile, std::ios::app); out << "U " << ps << "\n"; }
            }
        } else if (res == -1) {
            jobs_open++;
            #pragma omp critical
            {
                std::cout << "[open] job " << ji << " hit the cap (" << thread_nodes << " nodes), prefix " << ps << "\n";
                if (!openfile.empty()) { std::ofstream out(openfile, std::ios::app); out << ps << "\n"; }
            }
        }
        running--;
        int fin = ++jobs_finished;
        if (fin % 25 == 0 || fin == (int)jobs.size()) {
            double el = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - t0).count();
            #pragma omp critical
            std::cout << "[progress] finished " << fin << "/" << jobs.size() << " | unsat " << jobs_unsat.load()
                      << " | open " << jobs_open.load() << " | running " << running.load()
                      << " | total nodes " << total_nodes_all.load() << " | " << (int)el << " s\n";
        }
    }

    auto t1 = std::chrono::high_resolution_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "\n=================== SEARCH COMPLETE ===================\n";
    std::cout << "(3-connectivity prune ON, MAXV=" << MAXV << ", R=" << R << ", max_size=" << max_s << ", split depth " << depth << ")\n";
    if (cap_hits > 0)
        std::cout << "WARNING: " << cap_hits.load() << " branches dropped at MAXV. UNSAT claims are INCOMPLETE; raise MAXV.\n";
    if (witnesses_found.load() > 0) {
        std::cout << "STATUS: ENUMERATION COMPLETE (" << witnesses_found.load() << " witness patches found)\n";
    } else if (jobs_open == 0 && jobs_failed == 0) {
        std::cout << "STATUS: PROVEN UNSAT / IMPOSSIBLE (all " << jobs.size() << " jobs in this pass, plus " << skipped
                  << " subtrees finished earlier)\n";
    } else {
        std::cout << "STATUS: INCONCLUSIVE (" << jobs_open << " jobs hit the cap, " << jobs_failed << " failed, "
                  << jobs_unsat << " proven UNSAT). Rerun with the SAME state_file and a larger split_depth"
                  << (openfile.empty() ? "" : " (open prefixes are in " + openfile + ")") << "\n";
    }
    std::cout << "Total Nodes Evaluated: " << total_nodes_all << " (excludes the prefix enumeration)\n";
    std::cout << "Wall-Clock Time:       " << elapsed << "s\n";
    std::cout << "=======================================================\n";
    return 0;
}