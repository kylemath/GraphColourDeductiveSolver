// Coloring-guided C++17 search for f(5) >= 4:
// Searches for K_5-free graphs G covered by k cliques (n = 4k) with chi(G) >= k + 4!
// Uses TWO mechanisms:
// (1) Drive I_4 -> 0 (for n <= 24) and minimize I_3 (and I_4 for n=28,32,36),
// (2) DIRECT coloring-killing moves: find a proper (target-1)-coloring c, pick a monochromatic
//     non-edge (u, v) with c(u) == c(v), force it in, and minimally repair K_5's!
//     Tracks the exact size of the coloring search tree (DSATUR nodes needed to find a (target-1)-coloring)
//     as a smooth proxy for chromatic hardness, and verifies ANY candidate with chi >= target EXACTLY!
#include <algorithm>
#include <cmath>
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

bool creates_k5(const Graph& g, int u, int v) {
    uint64_t cn = g.adj[u] & g.adj[v];
    if (popc(cn) < 3) return false;
    uint64_t m1 = cn;
    while (m1) {
        int a = ctz(m1); m1 &= m1 - 1;
        uint64_t ca = m1 & g.adj[a];
        if (popc(ca) < 2) continue;
        uint64_t m2 = ca;
        while (m2) {
            int b = ctz(m2); m2 &= m2 - 1;
            if (m2 & g.adj[b]) return true;
        }
    }
    return false;
}

bool has_k5_full(const Graph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint64_t m1 = g.adj[u] & (~((1ULL << (u + 1)) - 1));
        while (m1) {
            int v = ctz(m1); m1 &= m1 - 1;
            uint64_t m2 = m1 & g.adj[v];
            while (m2) {
                int w = ctz(m2); m2 &= m2 - 1;
                uint64_t m3 = m2 & g.adj[w];
                while (m3) {
                    int x = ctz(m3); m3 &= m3 - 1;
                    if (m3 & g.adj[x]) return true;
                }
            }
        }
    }
    return false;
}

// Fast check if G is k-colorable, returning (is_colorable, nodes_explored, coloring)
struct KColorChecker {
    int n, K;
    uint64_t adj[64];
    int deg[64];
    int col[64];
    int sol[64];
    bool found;
    long long nodes;
    long long max_nodes;

    bool run(const Graph& g, int k_colors, long long max_n) {
        n = g.n; K = k_colors;
        found = false; nodes = 0; max_nodes = max_n;
        for (int i = 0; i < n; ++i) {
            adj[i] = g.adj[i];
            deg[i] = popc(adj[i]);
            col[i] = -1;
        }
        // Seed first clique of size 4 if vertices 0,1,2,3 form a K_4!
        if (n >= 4 && g.has_edge(0,1) && g.has_edge(0,2) && g.has_edge(0,3)
                   && g.has_edge(1,2) && g.has_edge(1,3) && g.has_edge(2,3)) {
            col[0] = 0; col[1] = 1; col[2] = 2; col[3] = 3;
            dfs(4, 4);
        } else {
            dfs(0, 0);
        }
        return found;
    }

    void dfs(int colored, int used) {
        if (found || ++nodes > max_nodes) return;
        if (colored == n) {
            found = true;
            for (int i = 0; i < n; ++i) sol[i] = col[i];
            return;
        }
        int bv = -1, bsat = -1, bdeg = -1;
        uint32_t bmask = 0;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            uint32_t mask = 0;
            uint64_t m = adj[v];
            while (m) {
                int u = ctz(m); m &= m - 1;
                if (col[u] != -1) mask |= (1U << col[u]);
            }
            int sat = __builtin_popcount(mask);
            if (sat >= K) return; // dead end immediately!
            if (sat > bsat || (sat == bsat && deg[v] > bdeg)) {
                bsat = sat; bdeg = deg[v]; bv = v; bmask = mask;
                if (sat == K - 1) break; // forced color!
            }
        }
        int v = bv;
        for (int c = 0; c < used; ++c) {
            if (!(bmask & (1U << c))) {
                col[v] = c;
                dfs(colored + 1, used);
                col[v] = -1;
                if (found || nodes > max_nodes) return;
            }
        }
        if (used < K) {
            col[v] = used;
            dfs(colored + 1, used + 1);
            col[v] = -1;
        }
    }
};

// Count I_3 and I_4 (and I_5 if n >= 25)
pair<int, int> count_ind3_ind4(const Graph& g) {
    int n = g.n;
    uint64_t full = (1ULL << n) - 1;
    uint64_t comp[64];
    for (int i = 0; i < n; ++i) comp[i] = full ^ (1ULL << i) ^ g.adj[i];
    int c3 = 0, c4 = 0;
    for (int a = 0; a < n; ++a) {
        uint64_t m1 = comp[a] & (~((1ULL << (a + 1)) - 1));
        while (m1) {
            int b = ctz(m1); m1 &= m1 - 1;
            uint64_t m2 = m1 & comp[b];
            c3 += popc(m2);
            while (m2) {
                int c = ctz(m2); m2 &= m2 - 1;
                c4 += popc(m2 & comp[c]);
            }
        }
    }
    return {c3, c4};
}

// Force edge (u, v) into g and delete minimal movable edges to remove K_5's containing (u, v)
bool force_edge_repair(Graph& g, int u, int v, bool enforce_k_cliques, mt19937_64& rng) {
    g.add_edge(u, v);
    for (int iter = 0; iter < 25; ++iter) {
        uint64_t cn = g.adj[u] & g.adj[v];
        int ta = -1, tb = -1, tc = -1;
        uint64_t m1 = cn;
        while (m1 && ta == -1) {
            int a = ctz(m1); m1 &= m1 - 1;
            uint64_t ca = m1 & g.adj[a];
            uint64_t m2 = ca;
            while (m2 && ta == -1) {
                int b = ctz(m2); m2 &= m2 - 1;
                uint64_t cb = m2 & g.adj[b];
                if (cb) { ta = a; tb = b; tc = ctz(cb); }
            }
        }
        if (ta == -1) return true;
        int vs[5] = {u, v, ta, tb, tc};
        vector<pair<int,int>> cand;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) {
                int x = min(vs[i], vs[j]), y = max(vs[i], vs[j]);
                if (x == u && y == v) continue;
                if (enforce_k_cliques && (x / 4) == (y / 4)) continue;
                cand.push_back({x, y});
            }
        if (cand.empty()) return false;
        auto [dx, dy] = cand[rng() % cand.size()];
        g.del_edge(dx, dy);
    }
    return false;
}

void hunt_coloring_guided(int k, int n, int target_chi, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int test_k = target_chi - 1;
    cout << "\n=== Coloring-guided hunt: n=" << n << ", k_cliques=" << k
         << ", trying to KILL " << test_k << "-coloring (prove chi>=" << target_chi << ") ===" << endl;

    vector<pair<int,int>> movable;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if ((u / 4) != (v / 4)) movable.push_back({u, v});

    KColorChecker checker;
    long long best_nodes = 0;
    int best_c4 = 1e9, best_c3 = 1e9;
    Graph best_g(n);

    for (int r = 0; r < restarts; ++r) {
        Graph g(n);
        for (int c = 0; c < k; ++c)
            for (int i = 0; i < 4; ++i)
                for (int j = i + 1; j < 4; ++j)
                    if (4*c + j < n) g.add_edge(4*c + i, 4*c + j);

        // Random maximal K_5-free start
        vector<int> perm(movable.size());
        for (size_t i = 0; i < perm.size(); ++i) perm[i] = i;
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = movable[idx];
            if (!creates_k5(g, u, v)) g.add_edge(u, v);
        }

        // Phase A: fast I_4/I_3 minimization warm-up
        auto [c3, c4] = count_ind3_ind4(g);
        long long cur_E = (n <= 24) ? (300LL * c4 + c3) : (40LL * c4 + c3);
        int warmup = steps / 2;
        for (int s = 0; s < warmup; ++s) {
            double T = 10.0 * (1.0 - (double)s / warmup) + 0.05;
            Graph ng = g;
            auto [u, v] = movable[rng() % movable.size()];
            if (!ng.has_edge(u, v)) {
                if (!force_edge_repair(ng, u, v, true, rng)) continue;
            } else {
                ng.del_edge(u, v);
            }
            for (int t = 0; t < 15; ++t) {
                auto [au, av] = movable[rng() % movable.size()];
                if (!ng.has_edge(au, av) && !creates_k5(ng, au, av)) ng.add_edge(au, av);
            }
            auto [nc3, nc4] = count_ind3_ind4(ng);
            long long new_E = (n <= 24) ? (300LL * nc4 + nc3) : (40LL * nc4 + nc3);
            if (new_E <= cur_E || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(new_E - cur_E) / T)) {
                g = ng; c3 = nc3; c4 = nc4; cur_E = new_E;
            }
        }
        // Saturate
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = movable[idx];
            if (!g.has_edge(u, v) && !creates_k5(g, u, v)) g.add_edge(u, v);
        }

        // Phase B: coloring-guided hill-climbing!
        long long budget = (n <= 20) ? 50000LL : 150000LL;
        bool col_ok = checker.run(g, test_k, budget);
        long long cur_nodes = checker.nodes;
        vector<int> cur_col(checker.sol, checker.sol + n);

        int phase_b_steps = (n <= 20) ? 400 : 250;
        for (int s = 0; s < phase_b_steps; ++s) {
            if (!col_ok && checker.nodes <= budget) {
                // UNSAT!! Verify with huge budget!
                cout << "  *** CANDIDATE UNSAT for " << test_k << "-coloring!! Verifying strictly... ***" << endl;
                if (has_k5_full(g)) { cout << "  BUG: has K5!\n"; exit(1); }
                bool recheck = checker.run(g, test_k, 50000000LL);
                if (!recheck && checker.nodes <= 50000000LL) {
                    cout << "  *** VERIFIED JACKPOT!! n=" << n << ", k=" << k << ", chi >= " << target_chi
                         << " (nodes=" << checker.nodes << ") ***" << endl;
                    for (int i = 0; i < n; ++i) {
                        cout << "  v" << i << ":";
                        for (int j = 0; j < n; ++j) if (g.has_edge(i, j)) cout << " " << j;
                        cout << "\n";
                    }
                    return;
                }
            }
            // Collect monochromatic non-edges under cur_col!
            vector<pair<int,int>> mono;
            for (auto [u, v] : movable) {
                if (!g.has_edge(u, v) && cur_col[u] == cur_col[v]) mono.push_back({u, v});
            }
            if (mono.empty()) break;

            // Try 6 candidate monochromatic edge forces and pick the one with highest DSATUR hardness (or UNSAT)!
            Graph best_cand = g;
            long long best_cand_nodes = -1;
            bool best_cand_sat = true;
            vector<int> best_cand_col = cur_col;

            for (int tries = 0; tries < 6; ++tries) {
                Graph ng = g;
                auto [u, v] = mono[rng() % mono.size()];
                if (!force_edge_repair(ng, u, v, true, rng)) continue;
                // Re-saturate randomly
                for (int t = 0; t < 20; ++t) {
                    auto [au, av] = movable[rng() % movable.size()];
                    if (!ng.has_edge(au, av) && !creates_k5(ng, au, av)) ng.add_edge(au, av);
                }
                bool sat = checker.run(ng, test_k, budget);
                if (!sat && checker.nodes <= budget) {
                    best_cand = ng;
                    best_cand_sat = false;
                    best_cand_nodes = checker.nodes;
                    break;
                }
                // Score: combine log(nodes) and low I_4/I_3
                long long sc = checker.nodes;
                if (!sat) sc = budget + 1000000LL; // timed out -> very hard!
                if (sc > best_cand_nodes) {
                    best_cand_nodes = sc;
                    best_cand = ng;
                    best_cand_sat = sat;
                    if (sat) best_cand_col.assign(checker.sol, checker.sol + n);
                }
            }
            if (!best_cand_sat) {
                g = best_cand;
                col_ok = false;
                checker.nodes = best_cand_nodes;
                // verify immediately on next iter or now!
                if (best_cand_nodes > budget) {
                    // timed out at budget, test with bigger budget!
                    bool recheck = checker.run(g, test_k, 10000000LL);
                    if (!recheck && checker.nodes <= 10000000LL) {
                        cout << "  *** VERIFIED JACKPOT!! n=" << n << ", k=" << k << ", chi >= " << target_chi
                             << " (nodes=" << checker.nodes << ") ***" << endl;
                        for (int i = 0; i < n; ++i) {
                            cout << "  v" << i << ":";
                            for (int j = 0; j < n; ++j) if (g.has_edge(i, j)) cout << " " << j;
                            cout << "\n";
                        }
                        return;
                    } else if (recheck) {
                        col_ok = true;
                        cur_col.assign(checker.sol, checker.sol + n);
                        cur_nodes = checker.nodes;
                    }
                }
                continue;
            }
            if (best_cand_nodes >= cur_nodes || (rng() % 5 == 0)) {
                g = best_cand;
                cur_nodes = best_cand_nodes;
                cur_col = best_cand_col;
            }
            if (cur_nodes > best_nodes) {
                best_nodes = cur_nodes;
                best_g = g;
                auto [bc3, bc4] = count_ind3_ind4(g);
                best_c3 = bc3; best_c4 = bc4;
            }
        }
    }
    cout << "  No UNSAT found. Hardest " << test_k << "-coloring needed " << best_nodes
         << " DSATUR nodes (I4=" << best_c4 << ", I3=" << best_c3 << ")." << endl;
}

int main() {
    hunt_coloring_guided(4, 16, 8, 30, 3000, 201);
    hunt_coloring_guided(5, 20, 9, 30, 4000, 202);
    hunt_coloring_guided(6, 24, 10, 25, 5000, 203);
    hunt_coloring_guided(7, 28, 11, 12, 4000, 204);
    return 0;
}
