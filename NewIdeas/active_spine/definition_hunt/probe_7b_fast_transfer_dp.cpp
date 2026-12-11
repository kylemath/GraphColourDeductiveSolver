// Fast C++ Frontier Transfer-Matrix DP for the Exact Signed Ribbon-Genus Polynomial Q_G(t)
// and exact BigInt / __int128 Bernstein [0, 1/4] Positivity Check!
// Computes T30_Dual (V=56), Buckyball_C60 (V=60), V19_Dual (V=34), and hundreds of V=26..44
// planar bridgeless cubic graphs in ~1 second!
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

using i128 = __int128_t;

static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + int(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

struct Graph {
    std::string name;
    int n;
    std::vector<std::array<int, 3>> rot;
};

// Pack permutation of length k <= 16 into a single uint64_t (4 bits per entry!)
static inline uint64_t pack_perm(const int* p, int k) {
    uint64_t key = 0;
    for (int i = 0; i < k; ++i) key |= (uint64_t(p[i]) << (4 * i));
    return key;
}

static std::pair<std::vector<int>, int> greedy_order(const Graph& G) {
    int n = G.n;
    std::vector<int> best_ord;
    int best_cw = 1e9;
    for (int start = 0; start < n; ++start) {
        std::vector<uint8_t> in_S(n, 0);
        std::vector<int> in_deg(n, 0);
        in_S[start] = 1;
        std::vector<int> ord = {start};
        for (int nb : G.rot[start]) in_deg[nb]++;
        int cur_cut = 3, max_cut = 3;
        for (int step = 1; step < n; ++step) {
            int best_u = -1;
            int best_d = -1, best_sec = -1;
            for (int u = 0; u < n; ++u) {
                if (in_S[u] || in_deg[u] == 0) continue;
                int sec = 0;
                for (int w : G.rot[u]) if (!in_S[w]) sec += in_deg[w];
                if (in_deg[u] > best_d || (in_deg[u] == best_d && sec > best_sec)) {
                    best_d = in_deg[u];
                    best_sec = sec;
                    best_u = u;
                }
            }
            if (best_u == -1) {
                for (int u = 0; u < n; ++u) if (!in_S[u]) { best_u = u; break; }
            }
            in_S[best_u] = 1;
            ord.push_back(best_u);
            cur_cut += 3 - 2 * in_deg[best_u];
            if (cur_cut > max_cut) {
                max_cut = cur_cut;
                if (max_cut >= best_cw) break;
            }
            for (int nb : G.rot[best_u]) if (!in_S[nb]) in_deg[nb]++;
        }
        if (max_cut < best_cw) {
            best_cw = max_cut;
            best_ord = ord;
        }
    }
    return {best_ord, best_cw};
}

static void solve_graph(const Graph& G, bool verbose_poly) {
    auto t0 = std::chrono::steady_clock::now();
    int n = G.n;
    int m_e = (3 * n) / 2;
    int max_faces = n / 2 + 3;

    // Assign canonical edge IDs
    std::vector<std::pair<int, int>> edges;
    for (int u = 0; u < n; ++u)
        for (int v : G.rot[u])
            if (u < v) edges.push_back({u, v});
    std::sort(edges.begin(), edges.end());
    auto get_eid = [&](int u, int v) {
        std::pair<int, int> p = {std::min(u, v), std::max(u, v)};
        return int(std::lower_bound(edges.begin(), edges.end(), p) - edges.begin());
    };
    std::vector<std::array<int, 3>> ve(n);
    for (int v = 0; v < n; ++v)
        for (int j = 0; j < 3; ++j) ve[v][j] = get_eid(v, G.rot[v][j]);

    auto [order, max_cw] = greedy_order(G);
    if (max_cw > 15) {
        std::cout << G.name << " V=" << n << " SKIPPED (cw=" << max_cw << " > 15)\n";
        return;
    }

    std::vector<int> frontier;
    std::unordered_map<uint64_t, std::vector<i128>> states;
    states.reserve(4096);
    {
        std::vector<i128> init(max_faces, 0);
        init[0] = 1;
        states[0ULL] = std::move(init);
    }
    size_t peak_states = 1;

    std::vector<int> old_pos(m_e, -1), new_pos(m_e, -1);
    std::vector<uint8_t> is_f(m_e, 0), is_close(m_e, 0);

    for (int step = 0; step < n; ++step) {
        int v = order[step];
        int e0 = ve[v][0], e1 = ve[v][1], e2 = ve[v][2];
        for (int i = 0; i < int(frontier.size()); ++i) {
            is_f[frontier[i]] = 1;
            old_pos[frontier[i]] = i;
        }
        std::vector<int> closing, opening;
        for (int e : {e0, e1, e2}) {
            if (is_f[e]) { closing.push_back(e); is_close[e] = 1; }
            else opening.push_back(e);
        }
        std::vector<int> new_frontier;
        for (int e : frontier) if (!is_close[e]) new_frontier.push_back(e);
        for (int e : opening) new_frontier.push_back(e);
        std::sort(new_frontier.begin(), new_frontier.end());
        int k_old = int(frontier.size());
        int k_new = int(new_frontier.size());
        for (int i = 0; i < k_new; ++i) new_pos[new_frontier[i]] = i;

        int n_modes = (step < n - 1) ? 2 : 1;
        std::unordered_map<uint64_t, std::vector<i128>> next_states;
        next_states.reserve(states.size() * 2 + 16);

        int perm_arr[16], new_perm[16];
        for (const auto& kv : states) {
            uint64_t pkey = kv.first;
            const auto& poly = kv.second;
            bool all_z = true;
            int min_f = max_faces, max_f = -1;
            for (int f = 0; f < max_faces; ++f) {
                if (poly[f] != 0) {
                    all_z = false;
                    if (f < min_f) min_f = f;
                    if (f > max_f) max_f = f;
                }
            }
            if (all_z) continue;

            for (int i = 0; i < k_old; ++i) perm_arr[i] = int((pkey >> (4 * i)) & 15ULL);

            for (int mode = 0; mode < n_modes; ++mode) {
                i128 sgn = (step == n - 1) ? 2 : (mode == 0 ? 1 : -1);
                auto v_turn = [&](int ein) -> int {
                    if (mode == 0) {
                        if (ein == e0) return e2;
                        if (ein == e1) return e0;
                        return e1;
                    } else {
                        if (ein == e0) return e1;
                        if (ein == e1) return e2;
                        return e0;
                    }
                };

                uint8_t used_c[3] = {0, 0, 0};
                auto mark_c = [&](int ce) {
                    for (int ci = 0; ci < int(closing.size()); ++ci)
                        if (closing[ci] == ce) used_c[ci] = 1;
                };
                auto is_marked_c = [&](int ce) {
                    for (int ci = 0; ci < int(closing.size()); ++ci)
                        if (closing[ci] == ce) return used_c[ci] != 0;
                    return true;
                };

                auto follow_v = [&](int e_enter_v) -> int {
                    int cur = v_turn(e_enter_v);
                    while (is_close[cur]) {
                        int ex = frontier[perm_arr[old_pos[cur]]];
                        if (is_close[ex]) {
                            mark_c(ex);
                            cur = v_turn(ex);
                        } else {
                            return ex;
                        }
                    }
                    return cur;
                };

                for (int j = 0; j < k_new; ++j) {
                    int e_in = new_frontier[j];
                    int e_out;
                    if (is_f[e_in]) {
                        int ex = frontier[perm_arr[old_pos[e_in]]];
                        if (is_close[ex]) {
                            mark_c(ex);
                            e_out = follow_v(ex);
                        } else {
                            e_out = ex;
                        }
                    } else {
                        e_out = follow_v(e_in);
                    }
                    new_perm[j] = new_pos[e_out];
                }

                int add_f = 0;
                for (int ci = 0; ci < int(closing.size()); ++ci) {
                    int ce = closing[ci];
                    if (!used_c[ci]) {
                        add_f++;
                        int cur = ce;
                        while (!is_marked_c(cur)) {
                            mark_c(cur);
                            int nxt = v_turn(cur);
                            cur = frontier[perm_arr[old_pos[nxt]]];
                        }
                    }
                }

                uint64_t nkey = pack_perm(new_perm, k_new);
                auto& dest = next_states[nkey];
                if (dest.empty()) dest.assign(max_faces, 0);
                for (int f = min_f; f <= max_f; ++f) {
                    if (poly[f] != 0) dest[f + add_f] += poly[f] * sgn;
                }
            }
        }

        for (int e : frontier) { is_f[e] = 0; old_pos[e] = -1; }
        for (int e : closing) is_close[e] = 0;
        for (int e : new_frontier) new_pos[e] = -1;

        states = std::move(next_states);
        frontier = std::move(new_frontier);
        if (states.size() > peak_states) peak_states = states.size();
    }

    const auto& fp = states[0ULL];
    int max_g_b = n / 2 + 2;
    std::vector<i128> Q(max_g_b, 0);
    int last_nz = 0;
    for (int nf = 0; nf < max_faces; ++nf) {
        if (fp[nf] == 0) continue;
        int g = (2 - (n - m_e + nf)) / 2;
        Q[g] += fp[nf];
    }
    for (int g = 0; g < max_g_b; ++g) if (Q[g] != 0) last_nz = g;

    i128 sumQ = 0;
    std::vector<i128> R;
    i128 acc = 0;
    for (int g = 0; g < last_nz; ++g) {
        acc += Q[g];
        R.push_back(acc);
        sumQ += Q[g];
    }
    sumQ += Q[last_nz];
    assert(sumQ == 0);
    while (R.size() > 1 && R.back() == 0) R.pop_back();

    // Exact Bernstein coefficients on [0, 1/4]: B(u) = sum_{g=0}^d R[g] u^g (1 + 4u)^{d - g}
    int d = int(R.size()) - 1;
    std::vector<i128> b(d + 1, 0);
    for (int g = 0; g <= d; ++g) {
        int m = d - g;
        i128 binom = 1;
        i128 pow4 = 1;
        for (int j = 0; j <= m; ++j) {
            if (j > 0) {
                binom = (binom * (m - j + 1)) / j;
                pow4 *= 4;
            }
            b[g + j] += R[g] * binom * pow4;
        }
    }
    bool bern_ok = true;
    for (int k = 0; k <= d; ++k) if (b[k] < 0) bern_ok = false;

    // Exact #Tait = 3 * b[d] / 4^d (check divisibility!)
    // Since b[d] = 4^d * R(1/4) = 4^d * (#Tait / 3), 3 * b[d] == #Tait * 4^d!
    i128 num_tait = 3 * b[d];
    for (int k = 0; k < d; ++k) {
        assert(num_tait % 4 == 0);
        num_tait /= 4;
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << G.name << " V=" << n << " cw=" << max_cw << " peak=" << peak_states
              << " #Tait=" << i128_to_str(num_tait)
              << " Bern>=0:" << (bern_ok ? "YES" : "NO!!!")
              << " [" << dt << "s]";
    if (verbose_poly || !bern_ok) {
        std::cout << "\n  R=[";
        for (int g = 0; g <= d; ++g) std::cout << (g ? "," : "") << i128_to_str(R[g]);
        std::cout << "]\n  b=[";
        for (int k = 0; k <= d; ++k) std::cout << (k ? "," : "") << i128_to_str(b[k]);
        std::cout << "]";
    }
    std::cout << "\n";
}

int main(int argc, char** argv) {
    bool verbose = (argc > 1 && std::string(argv[1]) == "-v");
    std::string name;
    int n;
    while (std::cin >> name >> n) {
        Graph G; G.name = name; G.n = n; G.rot.resize(n);
        for (int v = 0; v < n; ++v) std::cin >> G.rot[v][0] >> G.rot[v][1] >> G.rot[v][2];
        solve_graph(G, verbose);
    }
    return 0;
}
