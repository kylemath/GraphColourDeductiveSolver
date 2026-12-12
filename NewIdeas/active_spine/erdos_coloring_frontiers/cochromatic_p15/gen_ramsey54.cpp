// Fast C++17 SA to generate TRUE (5,4)-Ramsey graphs (K_5-free AND I_4-free) on n=21, 22, 23, 24
// BOTH unrestricted AND covered by k=6 cliques (on n=24)!
// Saves all found graphs to a file so Python+PySAT (CaDiCaL) can compute EXACT chi(G) and theta(G)!
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

// Count K_5s and I_4s incrementally when flipping edge (u, v)!
struct RamseySA {
    int n;
    uint64_t adj[32];
    uint64_t comp[32];
    uint64_t full;

    RamseySA(int n) : n(n), full((1ULL << n) - 1) {
        for (int i = 0; i < n; ++i) {
            adj[i] = 0ULL;
            comp[i] = full ^ (1ULL << i);
        }
    }

    // Number of K_3 in mask using adj
    int count_k3(uint64_t mask) const {
        int cnt = 0;
        uint64_t m1 = mask;
        while (m1) {
            int a = ctz(m1); m1 &= m1 - 1;
            uint64_t m2 = m1 & adj[a];
            while (m2) {
                int b = ctz(m2); m2 &= m2 - 1;
                cnt += popc(m2 & adj[b]);
            }
        }
        return cnt;
    }

    // Number of edges in mask using comp (= I_2 in mask -> with (u,v) non-edge forms I_4)
    int count_comp_edges(uint64_t mask) const {
        int cnt = 0;
        uint64_t m1 = mask;
        while (m1) {
            int a = ctz(m1); m1 &= m1 - 1;
            cnt += popc(m1 & comp[a]);
        }
        return cnt;
    }

    int total_k5() const {
        int cnt = 0;
        for (int a = 0; a < n; ++a) {
            uint64_t m1 = adj[a] & (~((1ULL << (a + 1)) - 1));
            while (m1) {
                int b = ctz(m1); m1 &= m1 - 1;
                uint64_t m2 = m1 & adj[b];
                while (m2) {
                    int c = ctz(m2); m2 &= m2 - 1;
                    uint64_t m3 = m2 & adj[c];
                    while (m3) {
                        int d = ctz(m3); m3 &= m3 - 1;
                        cnt += popc(m3 & adj[d]);
                    }
                }
            }
        }
        return cnt;
    }

    int total_i4() const {
        int cnt = 0;
        for (int a = 0; a < n; ++a) {
            uint64_t m1 = comp[a] & (~((1ULL << (a + 1)) - 1));
            while (m1) {
                int b = ctz(m1); m1 &= m1 - 1;
                uint64_t m2 = m1 & comp[b];
                while (m2) {
                    int c = ctz(m2); m2 &= m2 - 1;
                    cnt += popc(m2 & comp[c]);
                }
            }
        }
        return cnt;
    }

    void flip(int u, int v) {
        adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
        comp[u] ^= (1ULL << v); comp[v] ^= (1ULL << u);
    }

    bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }

    // Delta in (k5 + i4) if we flip (u, v)
    pair<int, int> delta_flip(int u, int v) const {
        int dk5 = count_k3(adj[u] & adj[v]);
        int di4 = count_comp_edges(comp[u] & comp[v]);
        if (has_edge(u, v)) {
            // removing edge: loses dk5 K_5's, gains di4 I_4's
            return {-dk5, +di4};
        } else {
            // adding edge: gains dk5 K_5's, loses di4 I_4's
            return {+dk5, -di4};
        }
    }
};

void find_ramsey54(int n, bool lock_cliques, int target_count, int max_restarts, uint64_t seed, ofstream& fout) {
    mt19937_64 rng(seed);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (!lock_cliques || (i / 4) != (j / 4)) pairs.push_back({i, j});

    int found = 0;
    for (int r = 0; r < max_restarts && found < target_count; ++r) {
        RamseySA g(n);
        if (lock_cliques) {
            for (int c = 0; c < n / 4; ++c)
                for (int i = 0; i < 4; ++i)
                    for (int j = i + 1; j < 4; ++j)
                        g.flip(4*c + i, 4*c + j);
        }
        // Random init with p ~ 0.54 (optimal density for R(5,4)!)
        for (auto [u, v] : pairs) {
            if (uniform_real_distribution<double>(0.0, 1.0)(rng) < 0.54) g.flip(u, v);
        }
        int k5 = g.total_k5();
        int i4 = g.total_i4();
        int E = k5 + i4;

        int steps = (n == 24) ? 250000 : 100000;
        double T0 = 2.0, T1 = 0.08;
        for (int s = 0; s < steps && E > 0; ++s) {
            double frac = (double)s / steps;
            double T = T0 * pow(T1 / T0, frac);
            auto [u, v] = pairs[rng() % pairs.size()];
            auto [dk5, di4] = g.delta_flip(u, v);
            int dE = dk5 + di4;
            if (dE <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-dE / T)) {
                g.flip(u, v);
                k5 += dk5;
                i4 += di4;
                E += dE;
            }
        }
        if (E == 0) {
            // Double check exact!
            if (g.total_k5() == 0 && g.total_i4() == 0) {
                ++found;
                fout << n << " " << (lock_cliques ? 1 : 0);
                for (int i = 0; i < n; ++i) fout << " " << g.adj[i];
                fout << "\n";
            }
        }
    }
    cout << "n=" << n << " lock_cliques=" << lock_cliques << ": found " << found
         << " true (5,4)-Ramsey graphs in <= " << max_restarts << " restarts." << endl;
}

int main() {
    ofstream fout("/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/erdos_coloring_frontiers/cochromatic_p15/ramsey54_graphs.txt");
    find_ramsey54(24, true, 15, 120, 4201, fout);
    find_ramsey54(24, false, 15, 80, 4202, fout);
    find_ramsey54(23, false, 10, 40, 4203, fout);
    find_ramsey54(22, false, 10, 30, 4204, fout);
    find_ramsey54(20, true, 15, 30, 4205, fout);
    fout.close();
    return 0;
}
