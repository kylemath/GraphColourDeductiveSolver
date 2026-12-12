// Fast single-threaded C++17 search for K_5-free graphs G covered by k cliques (n = 4k)
// with maximum chromatic number chi(G), hunting for f(5) >= 4 (chi(G) >= k + 4)!
// Also tests n = 4k - 1, 4k - 2, 4k - 3 and general (unrestricted) K_5-free graphs on n=16, 20, 24!
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

struct Graph {
    int n;
    vector<uint64_t> adj;
    Graph(int n = 0) : n(n), adj(n, 0ULL) {}
    void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    void del_edge(int u, int v) {
        adj[u] &= ~(1ULL << v);
        adj[v] &= ~(1ULL << u);
    }
    bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
};

// Check if adding edge (u, v) creates a K_5 (i.e., N(u) & N(v) contains a K_3)
bool creates_k5(const Graph& g, int u, int v) {
    uint64_t cn = g.adj[u] & g.adj[v];
    if (popc(cn) < 3) return false;
    uint64_t m1 = cn;
    while (m1) {
        int a = ctz(m1);
        m1 &= m1 - 1;
        uint64_t ca = m1 & g.adj[a];
        if (popc(ca) < 2) continue;
        uint64_t m2 = ca;
        while (m2) {
            int b = ctz(m2);
            m2 &= m2 - 1;
            if (m2 & g.adj[b]) return true;
        }
    }
    return false;
}

bool has_k5_full(const Graph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint64_t m1 = g.adj[u] & (~((1ULL << (u + 1)) - 1));
        while (m1) {
            int v = ctz(m1);
            m1 &= m1 - 1;
            uint64_t m2 = m1 & g.adj[v];
            while (m2) {
                int w = ctz(m2);
                m2 &= m2 - 1;
                uint64_t m3 = m2 & g.adj[w];
                while (m3) {
                    int x = ctz(m3);
                    m3 &= m3 - 1;
                    if (m3 & g.adj[x]) return true;
                }
            }
        }
    }
    return false;
}

// Count K_5's containing edge (u,v) (for SA if allowing K_5 temporarily)
int count_k3_in_mask(const Graph& g, uint64_t mask) {
    int cnt = 0;
    uint64_t m1 = mask;
    while (m1) {
        int a = ctz(m1);
        m1 &= m1 - 1;
        uint64_t ca = m1 & g.adj[a];
        uint64_t m2 = ca;
        while (m2) {
            int b = ctz(m2);
            m2 &= m2 - 1;
            cnt += popc(m2 & g.adj[b]);
        }
    }
    return cnt;
}

// Count independent sets of size 3 and size 4!
pair<int, int> count_ind3_ind4(const Graph& g) {
    int n = g.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> comp(n);
    for (int i = 0; i < n; ++i) comp[i] = full ^ (1ULL << i) ^ g.adj[i];
    int c3 = 0, c4 = 0;
    for (int a = 0; a < n; ++a) {
        uint64_t m1 = comp[a] & (~((1ULL << (a + 1)) - 1));
        while (m1) {
            int b = ctz(m1);
            m1 &= m1 - 1;
            uint64_t m2 = m1 & comp[b];
            c3 += popc(m2);
            while (m2) {
                int c = ctz(m2);
                m2 &= m2 - 1;
                c4 += popc(m2 & comp[c]);
            }
        }
    }
    return {c3, c4};
}

// Exact DSATUR chromatic number (returns chi(G), or stops early if <= limit is found when stop_at_limit=true)
struct ColorSolver {
    const Graph& g;
    int best;
    int limit;
    bool stop_early;
    long long nodes;
    long long max_nodes;
    int col[64];
    int deg[64];
    uint64_t adj[64];
    int n;

    ColorSolver(const Graph& g, int init_best, int lim = 0, bool early = false, long long max_n = 5000000LL)
        : g(g), best(init_best), limit(lim), stop_early(early), nodes(0), max_nodes(max_n), n(g.n) {
        for (int i = 0; i < n; ++i) {
            col[i] = -1;
            adj[i] = g.adj[i];
            deg[i] = popc(adj[i]);
        }
    }

    void dfs(int colored, int used) {
        if (used >= best) return;
        if (stop_early && best <= limit) return;
        if (++nodes > max_nodes) return;
        if (colored == n) {
            best = used;
            return;
        }
        // Pick uncolored vertex with maximum saturation
        int bv = -1, bsat = -1, bdeg = -1;
        uint32_t bmask = 0;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            uint32_t mask = 0;
            uint64_t m = adj[v];
            while (m) {
                int u = ctz(m);
                m &= m - 1;
                if (col[u] != -1) mask |= (1U << col[u]);
            }
            int sat = __builtin_popcount(mask);
            if (sat > bsat || (sat == bsat && deg[v] > bdeg)) {
                bsat = sat;
                bdeg = deg[v];
                bv = v;
                bmask = mask;
            }
        }
        int v = bv;
        for (int c = 0; c < used; ++c) {
            if (!(bmask & (1U << c))) {
                col[v] = c;
                dfs(colored + 1, used);
                col[v] = -1;
                if (stop_early && best <= limit) return;
                if (nodes > max_nodes) return;
            }
        }
        if (used + 1 < best) {
            col[v] = used;
            dfs(colored + 1, used + 1);
            col[v] = -1;
        }
    }
};

// Exact chromatic number for small n (with fast greedy upper bound first)
int exact_chi(const Graph& g, int target_lower = 0, long long max_nodes = 3000000LL) {
    // Quick greedy DSATUR upper bound
    int n = g.n;
    int col[64];
    fill(col, col + n, -1);
    int used = 0;
    for (int step = 0; step < n; ++step) {
        int bv = -1, bsat = -1, bdeg = -1;
        uint32_t bmask = 0;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            uint32_t mask = 0;
            uint64_t m = g.adj[v];
            while (m) {
                int u = ctz(m);
                m &= m - 1;
                if (col[u] != -1) mask |= (1U << col[u]);
            }
            int sat = __builtin_popcount(mask);
            int d = popc(g.adj[v]);
            if (sat > bsat || (sat == bsat && d > bdeg)) {
                bsat = sat; bdeg = d; bv = v; bmask = mask;
            }
        }
        int c = 0;
        while (bmask & (1U << c)) ++c;
        col[bv] = c;
        if (c + 1 > used) used = c + 1;
    }
    if (target_lower > 0 && used < target_lower) return used;
    ColorSolver solver(g, used, target_lower - 1, target_lower > 0, max_nodes);
    solver.dfs(0, 0);
    if (solver.nodes > max_nodes) return -solver.best; // negative means timed out at bound best
    return solver.best;
}

// Search for high-chi K_5-free graph covered by k cliques (on n = 4k vertices, or general n)
void search_k_cliques(int k, int n, bool enforce_k_cliques, int target_chi, int restarts, int steps_per_restart, uint64_t seed) {
    mt19937_64 rng(seed);
    cout << "\n=== Searching n=" << n << ", k_cliques=" << (enforce_k_cliques ? to_string(k) : "FREE")
         << ", target chi>=" << target_chi << " ===" << endl;

    vector<pair<int, int>> movable_edges;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (enforce_k_cliques && (u / 4) == (v / 4)) continue; // fixed clique edge
            movable_edges.push_back({u, v});
        }
    }

    int best_chi_seen = 0;
    int min_c3_seen = 1e9, min_c4_seen = 1e9;
    Graph best_g(n);

    for (int r = 0; r < restarts; ++r) {
        Graph g(n);
        if (enforce_k_cliques) {
            for (int c = 0; c < k; ++c) {
                for (int i = 0; i < 4; ++i) {
                    for (int j = i + 1; j < 4; ++j) {
                        int u = 4 * c + i, v = 4 * c + j;
                        if (u < n && v < n) g.add_edge(u, v);
                    }
                }
            }
        }
        // Greedily add random K_5-free edges to reach maximal K_5-free graph!
        vector<int> perm(movable_edges.size());
        for (size_t i = 0; i < perm.size(); ++i) perm[i] = i;
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = movable_edges[idx];
            if (!creates_k5(g, u, v)) g.add_edge(u, v);
        }

        auto [c3, c4] = count_ind3_ind4(g);
        // Energy: strongly penalize I_4 (if n <= 24), then penalize I_3!
        auto energy = [&](int ic3, int ic4) -> long long {
            if (n <= 24) return 200LL * ic4 + ic3;
            return 20LL * ic4 + ic3;
        };
        long long cur_E = energy(c3, c4);

        // SA / swap moves: remove 1 random edge, greedily add K_5-free edges (or try adding a random missing edge and removing conflicting edges!)
        double T0 = (n <= 16) ? 8.0 : 20.0;
        for (int step = 0; step < steps_per_restart; ++step) {
            double T = T0 * (1.0 - (double)step / steps_per_restart) + 0.05;
            // Pick a random movable non-edge to force IN (removing minimum conflicting edges), OR remove a random movable edge and re-saturate!
            Graph ng = g;
            int idx = rng() % movable_edges.size();
            auto [u, v] = movable_edges[idx];
            if (!ng.has_edge(u, v)) {
                // Force (u,v) in, then delete random movable edges inside K_5's containing (u,v) until K_5-free
                ng.add_edge(u, v);
                bool ok = true;
                for (int iter = 0; iter < 15; ++iter) {
                    uint64_t cn = ng.adj[u] & ng.adj[v];
                    // find a triangle in cn
                    int ta = -1, tb = -1, tc = -1;
                    uint64_t m1 = cn;
                    while (m1 && ta == -1) {
                        int a = ctz(m1); m1 &= m1 - 1;
                        uint64_t ca = m1 & ng.adj[a];
                        uint64_t m2 = ca;
                        while (m2 && ta == -1) {
                            int b = ctz(m2); m2 &= m2 - 1;
                            uint64_t cb = m2 & ng.adj[b];
                            if (cb) { ta = a; tb = b; tc = ctz(cb); }
                        }
                    }
                    if (ta == -1) break;
                    // Collect movable edges among the 9 other edges of K_5 {u,v,ta,tb,tc}
                    int vs[5] = {u, v, ta, tb, tc};
                    vector<pair<int,int>> cand;
                    for (int i = 0; i < 5; ++i)
                        for (int j = i + 1; j < 5; ++j) {
                            int x = min(vs[i], vs[j]), y = max(vs[i], vs[j]);
                            if (x == u && y == v) continue;
                            if (enforce_k_cliques && (x / 4) == (y / 4)) continue;
                            cand.push_back({x, y});
                        }
                    if (cand.empty()) { ok = false; break; }
                    auto [dx, dy] = cand[rng() % cand.size()];
                    ng.del_edge(dx, dy);
                }
                if (!ok || creates_k5(ng, u, v)) {
                    // Check carefully: ng has (u,v), so check if N(u)&N(v) still has K_3
                    ng.del_edge(u, v);
                    continue;
                }
                // Re-saturate randomly (10 random checks)
                for (int t = 0; t < 15; ++t) {
                    auto [au, av] = movable_edges[rng() % movable_edges.size()];
                    if (!ng.has_edge(au, av) && !creates_k5(ng, au, av)) ng.add_edge(au, av);
                }
            } else {
                ng.del_edge(u, v);
                for (int t = 0; t < 20; ++t) {
                    auto [au, av] = movable_edges[rng() % movable_edges.size()];
                    if (!ng.has_edge(au, av) && !creates_k5(ng, au, av)) ng.add_edge(au, av);
                }
            }

            auto [nc3, nc4] = count_ind3_ind4(ng);
            long long new_E = energy(nc3, nc4);
            long long dE = new_E - cur_E;
            if (dE <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T)) {
                g = ng;
                c3 = nc3; c4 = nc4;
                cur_E = new_E;
                if (c4 < min_c4_seen || (c4 == min_c4_seen && c3 < min_c3_seen)) {
                    min_c4_seen = c4;
                    min_c3_seen = c3;
                }
            }
        }
        // Saturate completely at end of restart
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = movable_edges[idx];
            if (!g.has_edge(u, v) && !creates_k5(g, u, v)) g.add_edge(u, v);
        }
        if (has_k5_full(g)) {
            cerr << "BUG: K_5 detected!" << endl;
            exit(1);
        }
        auto [fc3, fc4] = count_ind3_ind4(g);
        int chi = exact_chi(g, target_chi, 500000LL);
        int abs_chi = abs(chi);
        if (abs_chi > best_chi_seen) {
            best_chi_seen = abs_chi;
            best_g = g;
            cout << "  [restart " << r << "] NEW BEST chi=" << chi
                 << " (I3=" << fc3 << ", I4=" << fc4 << ")" << endl;
        }
        if (chi >= target_chi) {
            cout << "  *** JACKPOT!! FOUND K_5-FREE GRAPH WITH chi=" << chi << " >= " << target_chi << "!! ***" << endl;
            // Print adjacency list!
            for (int i = 0; i < n; ++i) {
                cout << "  v" << i << ":";
                for (int j = 0; j < n; ++j) if (g.has_edge(i, j)) cout << " " << j;
                cout << "\n";
            }
            return;
        }
    }
    cout << "  Summary: best_chi=" << best_chi_seen << ", min (I4, I3)=(" << min_c4_seen << ", " << min_c3_seen << ")" << endl;
}

int main() {
    // 1. n=16 covered by 4 cliques (target chi=8 -> f(5) >= 4!)
    search_k_cliques(4, 16, true, 8, 80, 4000, 101);
    // 2. n=16 unrestricted K_5-free (is g(16) == 8 or 7?)
    search_k_cliques(4, 16, false, 8, 80, 4000, 102);
    // 3. n=20 covered by 5 cliques (target chi=9 -> f(5) >= 4!)
    search_k_cliques(5, 20, true, 9, 80, 5000, 103);
    // 4. n=20 unrestricted K_5-free (is g(20) == 9 or 8?)
    search_k_cliques(5, 20, false, 9, 60, 5000, 104);
    // 5. n=24 covered by 6 cliques (target chi=10 -> f(5) >= 4!)
    search_k_cliques(6, 24, true, 10, 60, 6000, 105);
    return 0;
}
