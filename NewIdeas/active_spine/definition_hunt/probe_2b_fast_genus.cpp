// Ultra-fast multi-threaded C++ calculator for the exact signed ribbon-genus polynomial
//   Q_G(t) = sum_{A subset V} (-1)^|A| t^{g(sigma_A)}
// and cumulative sublevel Euler characteristic
//   R_G(t) = Q_G(t) / (1 - t) = sum_{g >= 0} r_g(G) t^g,
//   r_g(G) = #{even A : g(sigma_A) <= g} - #{odd A : g(sigma_A) <= g}.
// Reads graphs from stdin: "<name> <V> <u0> <u1> <u2> ..." (rot[0..V-1]), prints Q and R!
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

struct Graph {
    std::string name;
    int n;
    std::vector<std::array<int, 3>> rot;
};

static void eval_graph(const Graph& G, int n_threads) {
    int n = G.n;
    int m_e = (3 * n) / 2;
    int D = 3 * n;
    std::vector<int> opp(D, -1);
    for (int v = 0; v < n; ++v) {
        for (int j = 0; j < 3; ++j) {
            int u = G.rot[v][j];
            int ju = -1;
            for (int k = 0; k < 3; ++k) if (G.rot[u][k] == v) ju = k;
            opp[3 * v + j] = 3 * u + ju;
        }
    }
    // Precompute next_ccw[d] (unflipped at tv) and next_cw[d] (flipped at tv)
    std::vector<int> nxt0(D), nxt1(D), tv_arr(D);
    for (int d = 0; d < D; ++d) {
        int od = opp[d];
        int tv = od / 3, tj = od % 3;
        tv_arr[d] = tv;
        nxt0[d] = 3 * tv + ((tj + 2) % 3);
        nxt1[d] = 3 * tv + ((tj + 1) % 3);
    }

    uint64_t half = 1ULL << (n - 1);
    int max_g_bound = (n / 2) + 2;
    std::vector<std::vector<int64_t>> loc(n_threads, std::vector<int64_t>(max_g_bound, 0));

    auto worker = [&](int tid) {
        uint64_t lo = (half * tid) / n_threads;
        uint64_t hi = (half * (tid + 1)) / n_threads;
        uint8_t vis[96];
        auto& cnt = loc[tid];
        for (uint64_t mask = lo; mask < hi; ++mask) {
            for (int d = 0; d < D; ++d) vis[d] = 0;
            int nf = 0;
            for (int d = 0; d < D; ++d) {
                if (vis[d]) continue;
                nf++;
                int cur = d;
                while (!vis[cur]) {
                    vis[cur] = 1;
                    int tv = tv_arr[cur];
                    cur = ((mask >> tv) & 1ULL) ? nxt1[cur] : nxt0[cur];
                }
            }
            int g = (2 - (n - m_e + nf)) / 2;
            int64_t sgn = (__builtin_popcountll(mask) & 1) ? -2 : 2;
            cnt[g] += sgn;
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& t : ths) t.join();

    std::vector<int64_t> Q(max_g_bound, 0);
    for (int t = 0; t < n_threads; ++t)
        for (int g = 0; g < max_g_bound; ++g) Q[g] += loc[t][g];
    int last_nz = 0;
    for (int g = 0; g < max_g_bound; ++g) if (Q[g] != 0) last_nz = g;

    // R(t) = Q(t) / (1 - t): r_g = sum_{k=0..g} Q[k]
    std::vector<int64_t> R(last_nz, 0);
    int64_t acc = 0;
    bool neg_r = false;
    int64_t min_r = 0;
    for (int g = 0; g < last_nz; ++g) {
        acc += Q[g];
        R[g] = acc;
        if (acc < 0) neg_r = true;
        if (g == 0 || acc < min_r) min_r = acc;
    }
    int64_t sum_Q = acc + Q[last_nz];
    // Evaluate 4 * Q(1/4) = #Tait(G) when planar!
    // Wait: compute exact numerator / 4^last_nz
    std::cout << G.name << " V=" << n << " sumQ=" << sum_Q
              << " negR=" << (neg_r ? "YES!!!" : "no")
              << " minR=" << min_r << " Q=[";
    for (int g = 0; g <= last_nz; ++g) std::cout << (g ? "," : "") << Q[g];
    std::cout << "] R=[";
    for (int g = 0; g < last_nz; ++g) std::cout << (g ? "," : "") << R[g];
    std::cout << "]\n";
}

int main() {
    std::string name;
    int n;
    while (std::cin >> name >> n) {
        Graph G; G.name = name; G.n = n; G.rot.resize(n);
        for (int v = 0; v < n; ++v) std::cin >> G.rot[v][0] >> G.rot[v][1] >> G.rot[v][2];
        eval_graph(G, 14);
    }
    return 0;
}
