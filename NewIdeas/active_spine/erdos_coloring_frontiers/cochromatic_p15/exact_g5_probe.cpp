// Exact chromatic number hunter for K_5-free graphs on n = 15..24!
// Answers: what is the MAXIMUM chromatic number g_5(n) of a K_5-free graph on n vertices?
// Specifically tests:
//   - Can n=16, 17, 18, 19, 20, 21 achieve chi >= 8?
//   - Can n=20, 21, 22, 23, 24 achieve chi >= 9?
//   - Can n=24 (with I4=0, true (5,4)-Ramsey!) achieve chi >= 10?
// Zero-bug exact DSATUR verification: NEVER returns an unverified upper bound as chi!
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
    void add_edge(int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
    void del_edge(int u, int v) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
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

// Returns: 1 = k-colorable (SAT), 0 = NOT k-colorable (EXACT UNSAT), -1 = timeout
struct KCol {
    int n, K;
    uint64_t adj[64];
    int deg[64], col[64], sol[64];
    bool found;
    long long nodes, max_nodes;

    int check(const Graph& g, int k, long long budget) {
        n = g.n; K = k; found = false; nodes = 0; max_nodes = budget;
        for (int i = 0; i < n; ++i) { adj[i] = g.adj[i]; deg[i] = popc(adj[i]); col[i] = -1; }
        // Find a K_4 to break symmetry!
        int q[4] = {-1,-1,-1,-1};
        for (int a = 0; a < n && q[0] == -1; ++a) {
            uint64_t m1 = adj[a] & (~((1ULL << (a + 1)) - 1));
            while (m1 && q[0] == -1) {
                int b = ctz(m1); m1 &= m1 - 1;
                uint64_t m2 = m1 & adj[b];
                while (m2 && q[0] == -1) {
                    int c = ctz(m2); m2 &= m2 - 1;
                    uint64_t m3 = m2 & adj[c];
                    if (m3) { q[0] = a; q[1] = b; q[2] = c; q[3] = ctz(m3); }
                }
            }
        }
        if (q[0] != -1) {
            if (K < 4) return 0;
            col[q[0]] = 0; col[q[1]] = 1; col[q[2]] = 2; col[q[3]] = 3;
            dfs(4, 4);
        } else {
            dfs(0, 0);
        }
        if (found) return 1;
        if (nodes > max_nodes) return -1;
        return 0;
    }

    void dfs(int colored, int used) {
        if (found || ++nodes > max_nodes) return;
        if (colored == n) { found = true; for (int i = 0; i < n; ++i) sol[i] = col[i]; return; }
        int bv = -1, bsat = -1, bdeg = -1;
        uint32_t bmask = 0;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            uint32_t mask = 0;
            uint64_t m = adj[v];
            while (m) { int u = ctz(m); m &= m - 1; if (col[u] != -1) mask |= (1U << col[u]); }
            int sat = __builtin_popcount(mask);
            if (sat >= K) return;
            if (sat > bsat || (sat == bsat && deg[v] > bdeg)) {
                bsat = sat; bdeg = deg[v]; bv = v; bmask = mask;
                if (sat == K - 1) break;
            }
        }
        for (int c = 0; c < used; ++c) {
            if (!(bmask & (1U << c))) {
                col[bv] = c; dfs(colored + 1, used); col[bv] = -1;
                if (found || nodes > max_nodes) return;
            }
        }
        if (used < K) {
            col[bv] = used; dfs(colored + 1, used + 1); col[bv] = -1;
        }
    }
};

// Exact chromatic number by testing k = 4, 5, 6, ...
int true_chi(const Graph& g, long long budget = 5000000LL) {
    KCol kc;
    for (int k = 4; k <= g.n; ++k) {
        int res = kc.check(g, k, budget);
        if (res == 1) return k;
        if (res == -1) return -k; // unknown >= k (timed out)
    }
    return g.n;
}

bool force_edge_repair(Graph& g, int u, int v, mt19937_64& rng) {
    g.add_edge(u, v);
    for (int iter = 0; iter < 25; ++iter) {
        uint64_t cn = g.adj[u] & g.adj[v];
        int ta = -1, tb = -1, tc = -1;
        uint64_t m1 = cn;
        while (m1 && ta == -1) {
            int a = ctz(m1); m1 &= m1 - 1;
            uint64_t m2 = m1 & g.adj[a];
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
                cand.push_back({x, y});
            }
        auto [dx, dy] = cand[rng() % cand.size()];
        g.del_edge(dx, dy);
    }
    return false;
}

void probe_n(int n, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
    vector<int> perm(pairs.size());
    for (size_t i = 0; i < perm.size(); ++i) perm[i] = i;

    int max_chi = 0;
    int best_c4 = 1e9, best_c3 = 1e9;
    int best_theta_at_max = 999;

    for (int r = 0; r < restarts; ++r) {
        Graph g(n);
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = pairs[idx];
            if (!creates_k5(g, u, v)) g.add_edge(u, v);
        }
        auto [c3, c4] = count_ind3_ind4(g);
        long long cur_E = 500LL * c4 + c3;
        for (int s = 0; s < steps; ++s) {
            double T = 12.0 * (1.0 - (double)s / steps) + 0.05;
            Graph ng = g;
            auto [u, v] = pairs[rng() % pairs.size()];
            if (!ng.has_edge(u, v)) {
                if (!force_edge_repair(ng, u, v, rng)) continue;
            } else {
                ng.del_edge(u, v);
            }
            for (int t = 0; t < 15; ++t) {
                auto [au, av] = pairs[rng() % pairs.size()];
                if (!ng.has_edge(au, av) && !creates_k5(ng, au, av)) ng.add_edge(au, av);
            }
            auto [nc3, nc4] = count_ind3_ind4(ng);
            long long new_E = 500LL * nc4 + nc3;
            if (new_E <= cur_E || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(new_E - cur_E) / T)) {
                g = ng; c3 = nc3; c4 = nc4; cur_E = new_E;
            }
        }
        shuffle(perm.begin(), perm.end(), rng);
        for (int idx : perm) {
            auto [u, v] = pairs[idx];
            if (!g.has_edge(u, v) && !creates_k5(g, u, v)) g.add_edge(u, v);
        }
        if (has_k5_full(g)) { cerr << "BUG K5!\n"; exit(1); }
        auto [fc3, fc4] = count_ind3_ind4(g);
        if (fc4 < best_c4 || (fc4 == best_c4 && fc3 < best_c3)) { best_c4 = fc4; best_c3 = fc3; }

        int chi = true_chi(g, 1500000LL);
        // Also compute theta(G) = chi(comp(G)) if chi is interesting!
        if (abs(chi) >= max_chi) {
            Graph cg(n);
            uint64_t full = (1ULL << n) - 1;
            for (int i = 0; i < n; ++i) cg.adj[i] = full ^ (1ULL << i) ^ g.adj[i];
            int theta = true_chi(cg, 1000000LL);
            if (chi > max_chi) {
                max_chi = chi;
                best_theta_at_max = theta;
                cout << "  n=" << n << " [r=" << r << "] NEW max_chi=" << chi
                     << ", theta=" << theta << ", gap=" << (chi - theta)
                     << " (I4=" << fc4 << ", I3=" << fc3 << ")" << endl;
            } else if (chi == max_chi && theta > 0 && theta < best_theta_at_max) {
                best_theta_at_max = theta;
                cout << "  n=" << n << " [r=" << r << "] max_chi=" << chi
                     << ", BETTER theta=" << theta << ", gap=" << (chi - theta)
                     << " (I4=" << fc4 << ", I3=" << fc3 << ")" << endl;
            } else if (chi < 0) {
                cout << "  n=" << n << " [r=" << r << "] TIMEOUT at chi>=" << (-chi)
                     << " (I4=" << fc4 << ", I3=" << fc3 << ")" << endl;
            }
        }
    }
    cout << "SUMMARY n=" << n << ": max_chi=" << max_chi << " (best theta=" << best_theta_at_max
         << ", gap=" << (max_chi - best_theta_at_max) << "), min (I4,I3)=(" << best_c4 << "," << best_c3 << ")" << endl;
}

int main() {
    for (int n : {16, 17, 18, 19, 20, 21, 22, 24}) {
        int restarts = (n <= 20) ? 40 : 25;
        int steps = (n <= 20) ? 5000 : 12000;
        probe_n(n, restarts, steps, 1000 + n);
    }
    return 0;
}
