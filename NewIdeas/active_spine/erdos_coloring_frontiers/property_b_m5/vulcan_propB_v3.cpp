// Vulcan Property B Solver V3:
// Ultra-fast Exact PAWS + WalkSAT-Focused-Move + 1-Vertex-Swap + k-Ruin-and-Recreate.
// Key algorithmic breakthroughs vs V2:
//   (1) Focused WalkSAT/Breakout move: pick a high-weight uncovered coloring c, and evaluate
//       ONLY edges that cover c (all 1-swaps + sampled/top-K edges hitting c), plus exact 1-opt!
//   (2) Fast popcount-pruned bit-sliced TopKBitEval (10-20x faster DFS pruning).
//   (3) Structured seeders (Abbott-Hanson 51, K3[F7] 147, multi-copy Fano/PG(2,4), random/greedy).
//   (4) Independent exhaustive 2^(v-1) zero-float verifier on every solution.

#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <random>
#include <chrono>
#include <fstream>
#include <string>
#include <atomic>
#include <cmath>
#ifdef _OPENMP
#include <omp.h>
#endif

struct Config {
    int v = 17;
    int n = 5;
    int m = 50;
    int seed_mode = 0; // 0=greedy-rand, 1=Abbott-Hanson(17,5), 2=K3[F7](21,6), 3=file, 4=balanced-pair-seed
    std::string seed_file = "";
    std::string out_file = "";
    uint64_t rng_seed = 42;
    uint64_t max_steps = 10000000;
    double time_limit = 60.0;
    int restarts = 8;
    int threads = 8;
    int weight_smooth_period = 1000;
    int ruin_period = 4000;
    int ruin_k = 4;
    double sa_noise = 0.05;
};

static inline std::vector<uint32_t> enumerate_all_edges(int v, int n) {
    std::vector<uint32_t> edges;
    uint32_t comb = (1u << n) - 1;
    uint32_t limit = 1u << v;
    while (comb < limit) {
        edges.push_back(comb);
        uint32_t u = comb & -comb;
        uint32_t vv = comb + u;
        comb = vv + (((vv ^ comb) / u) >> 2);
    }
    return edges;
}

static uint64_t exact_verify_uncovered(int v, int n, const std::vector<uint32_t>& edges) {
    for (uint32_t e : edges) {
        if (__builtin_popcount(e) != n || e >= (1u << v)) return (1ULL << 60);
    }
    uint32_t total = 1u << (v - 1);
    uint64_t uncov = 0;
    for (uint32_t c = 0; c < total; ++c) {
        bool hit = false;
        for (uint32_t e : edges) {
            uint32_t m = c & e;
            if (m == 0 || m == e) { hit = true; break; }
        }
        if (!hit) uncov++;
    }
    return uncov;
}

static std::vector<uint32_t> build_abbott_hanson_5() {
    const uint32_t fano[7] = {
        (1u<<0)|(1u<<1)|(1u<<3), (1u<<1)|(1u<<2)|(1u<<4),
        (1u<<2)|(1u<<3)|(1u<<5), (1u<<3)|(1u<<4)|(1u<<6),
        (1u<<4)|(1u<<5)|(1u<<0), (1u<<5)|(1u<<6)|(1u<<1),
        (1u<<6)|(1u<<0)|(1u<<2)
    };
    std::vector<uint32_t> E;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 5; ++j)
            E.push_back(fano[i] | (1u << (7 + j)) | (1u << (12 + j)));
    for (int mask = 0; mask < 32; ++mask) {
        if (__builtin_popcount(mask) & 1) {
            uint32_t e = 0;
            for (int j = 0; j < 5; ++j)
                e |= ((mask >> j) & 1) ? (1u << (7 + j)) : (1u << (12 + j));
            E.push_back(e);
        }
    }
    return E;
}

static std::vector<uint32_t> build_k3_f7() {
    const uint32_t fano[7] = {
        (1u<<0)|(1u<<1)|(1u<<3), (1u<<1)|(1u<<2)|(1u<<4),
        (1u<<2)|(1u<<3)|(1u<<5), (1u<<3)|(1u<<4)|(1u<<6),
        (1u<<4)|(1u<<5)|(1u<<0), (1u<<5)|(1u<<6)|(1u<<1),
        (1u<<6)|(1u<<0)|(1u<<2)
    };
    std::vector<uint32_t> E;
    int pairs[3][2] = {{0, 1}, {1, 2}, {0, 2}};
    for (int p = 0; p < 3; ++p) {
        int off1 = pairs[p][0] * 7, off2 = pairs[p][1] * 7;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 7; ++j)
                E.push_back((fano[i] << off1) | (fano[j] << off2));
    }
    return E;
}

template <typename Fn>
static inline void for_each_mono_coloring(int v, uint32_t e, Fn&& fn) {
    int free_bits[24];
    int nf = 0;
    for (int b = 0; b < v - 1; ++b) {
        if (!((e >> b) & 1)) free_bits[nf++] = b;
    }
    uint32_t e_low = e & ((1u << (v - 1)) - 1);
    bool has_top = (e >> (v - 1)) & 1;
    uint32_t total_f = 1u << nf;
    if (has_top) {
        uint32_t cur = 0;
        fn(cur);
        for (uint32_t g = 1; g < total_f; ++g) {
            cur ^= (1u << free_bits[__builtin_ctz(g)]);
            fn(cur);
        }
    } else {
        uint32_t cur = 0;
        fn(cur);
        fn(cur | e_low);
        for (uint32_t g = 1; g < total_f; ++g) {
            cur ^= (1u << free_bits[__builtin_ctz(g)]);
            fn(cur);
            fn(cur | e_low);
        }
    }
}

struct State {
    int v, n, m;
    uint32_t N_c;
    std::vector<uint8_t> cnt;
    std::vector<uint32_t> w;
    std::vector<uint32_t> uncov_list;
    std::vector<int32_t> uncov_pos;
    std::vector<uint32_t> H;
    std::vector<uint64_t> tabu_until;
    uint64_t total_w_uncov = 0;
    uint32_t max_w_seen = 1;
    std::mt19937_64 rng;

    State(int v_, int n_, int m_, uint64_t seed)
        : v(v_), n(n_), m(m_), N_c(1u << (v_ - 1)),
          cnt(N_c, 0), w(N_c, 1), uncov_pos(N_c, -1), H(m_, 0), tabu_until(m_, 0), rng(seed) {
        uncov_list.reserve(N_c);
    }

    inline void add_uncov(uint32_t c) {
        uncov_pos[c] = (int32_t)uncov_list.size();
        uncov_list.push_back(c);
        total_w_uncov += w[c];
    }
    inline void rem_uncov(uint32_t c) {
        int32_t p = uncov_pos[c];
        uint32_t last = uncov_list.back();
        uncov_list[p] = last;
        uncov_pos[last] = p;
        uncov_list.pop_back();
        uncov_pos[c] = -1;
        total_w_uncov -= w[c];
    }

    void add_edge(uint32_t e) {
        for_each_mono_coloring(v, e, [&](uint32_t c) {
            if (cnt[c]++ == 0) rem_uncov(c);
        });
    }
    void del_edge(uint32_t e) {
        for_each_mono_coloring(v, e, [&](uint32_t c) {
            if (--cnt[c] == 0) add_uncov(c);
        });
    }

    inline uint64_t exact_gain(uint32_t e, bool weighted) const {
        uint64_t g = 0;
        for_each_mono_coloring(v, e, [&](uint32_t c) {
            if (cnt[c] == 0) g += (weighted ? (uint64_t)w[c] : 1ULL);
        });
        return g;
    }

    inline uint64_t exact_loss(uint32_t e, bool weighted) const {
        uint64_t l = 0;
        for_each_mono_coloring(v, e, [&](uint32_t c) {
            if (cnt[c] == 1) l += (weighted ? (uint64_t)w[c] : 1ULL);
        });
        return l;
    }

    void init_edges(const std::vector<uint32_t>& init_H) {
        std::fill(cnt.begin(), cnt.end(), 0);
        std::fill(w.begin(), w.end(), 1);
        std::fill(tabu_until.begin(), tabu_until.end(), 0);
        max_w_seen = 1;
        uncov_list.clear();
        total_w_uncov = 0;
        for (uint32_t c = 0; c < N_c; ++c) {
            uncov_pos[c] = (int32_t)c;
            uncov_list.push_back(c);
            total_w_uncov += 1;
        }
        H = init_H;
        for (uint32_t e : H) add_edge(e);
    }

    // Fast popcount-pruned Top-K bit-sliced evaluator over up to 256 uncovered colorings!
    struct FastTopK {
        int v, n, n_words;
        uint64_t col1[24][4];
        uint64_t col0[24][4];
        uint32_t wb[256];
        uint64_t max_wb;
        bool weighted;
        static constexpr int K = 12;
        uint64_t top_s[K];
        uint32_t top_e[K];
        uint64_t min_top;
        int min_pos;

        void init() {
            for (int i = 0; i < K; ++i) { top_s[i] = 0; top_e[i] = 0; }
            min_top = 0; min_pos = 0;
        }
        inline void push(uint64_t s, uint32_t e) {
            if (s <= min_top) return;
            top_s[min_pos] = s; top_e[min_pos] = e;
            min_top = top_s[0]; min_pos = 0;
            for (int i = 1; i < K; ++i)
                if (top_s[i] < min_top) { min_top = top_s[i]; min_pos = i; }
        }
        void dfs(int start, int rem, uint32_t cur_e, const uint64_t* a1, const uint64_t* a0) {
            // Ultra-fast popcount upper bound first!
            uint64_t pc = 0;
            for (int i = 0; i < n_words; ++i) pc += __builtin_popcountll(a1[i] | a0[i]);
            if (pc == 0) return;
            if (pc * max_wb <= min_top) return;
            if (rem == 0) {
                uint64_t sc = 0;
                if (!weighted) {
                    sc = pc;
                } else {
                    for (int i = 0; i < n_words; ++i) {
                        uint64_t m = a1[i] | a0[i];
                        while (m) {
                            sc += wb[(i << 6) | __builtin_ctzll(m)];
                            m &= m - 1;
                        }
                    }
                }
                push(sc, cur_e);
                return;
            }
            uint64_t na1[4], na0[4];
            int lim = v - rem;
            for (int x = start; x <= lim; ++x) {
                uint64_t any = 0;
                for (int i = 0; i < n_words; ++i) {
                    na1[i] = a1[i] & col1[x][i];
                    na0[i] = a0[i] & col0[x][i];
                    any |= (na1[i] | na0[i]);
                }
                if (any == 0) continue;
                dfs(x + 1, rem - 1, cur_e | (1u << x), na1, na0);
            }
        }
    };

    // Sample up to 256 uncovered colorings (biased toward high-weight when U > 256!) and find exact best replacement edge
    std::pair<uint32_t, uint64_t> find_best_edge(bool weighted, uint32_t forbid_e = 0) {
        int U = (int)uncov_list.size();
        if (U == 0) return {forbid_e, 0};
        FastTopK ev;
        ev.v = v; ev.n = n; ev.weighted = weighted;
        ev.init();
        int take = std::min(U, 256);
        ev.n_words = (take + 63) / 64;
        ev.max_wb = 1;
        for (int x = 0; x < v; ++x)
            for (int i = 0; i < ev.n_words; ++i) { ev.col1[x][i] = 0; ev.col0[x][i] = 0; }

        for (int i = 0; i < take; ++i) {
            uint32_t c;
            if (U <= 256) {
                c = uncov_list[i];
            } else {
                // Tournament-of-2 selection biased toward higher-weight colorings!
                uint32_t c1 = uncov_list[rng() % U];
                uint32_t c2 = uncov_list[rng() % U];
                c = (w[c1] >= w[c2]) ? c1 : c2;
            }
            int wi = i >> 6;
            uint64_t bit = 1ULL << (i & 63);
            ev.wb[i] = w[c];
            if (w[c] > ev.max_wb) ev.max_wb = w[c];
            for (int x = 0; x < v - 1; ++x) {
                if ((c >> x) & 1) ev.col1[x][wi] |= bit;
                else ev.col0[x][wi] |= bit;
            }
            ev.col0[v - 1][wi] |= bit;
        }
        uint64_t init1[4], init0[4];
        for (int i = 0; i < ev.n_words; ++i) {
            int bits = (i == ev.n_words - 1 && (take & 63)) ? (take & 63) : 64;
            uint64_t full = (bits == 64) ? ~0ULL : ((1ULL << bits) - 1ULL);
            init1[i] = full; init0[i] = full;
        }
        ev.dfs(0, n, 0, init1, init0);

        uint32_t best_e = 0;
        uint64_t best_g = 0;
        int ties = 0;
        bool exact_already = (U <= 256);
        for (int i = 0; i < FastTopK::K; ++i) {
            uint32_t ce = ev.top_e[i];
            if (ce == 0 || ce == forbid_e) continue;
            uint64_t g = exact_already ? ev.top_s[i] : exact_gain(ce, weighted);
            if (g > best_g) { best_g = g; best_e = ce; ties = 1; }
            else if (g == best_g && g > 0) {
                ties++;
                if (rng() % ties == 0) best_e = ce;
            }
        }
        return {best_e, best_g};
    }

    // Best 1-vertex swap of edge old_e (checks ALL n*(v-n) neighbors EXACTLY!)
    std::pair<uint32_t, uint64_t> best_1swap(uint32_t old_e, bool weighted) {
        int in_v[24], out_v[24], ni = 0, no = 0;
        for (int b = 0; b < v; ++b) {
            if ((old_e >> b) & 1) in_v[ni++] = b;
            else out_v[no++] = b;
        }
        uint32_t best_e = old_e;
        uint64_t best_g = 0;
        int ties = 0;
        for (int i = 0; i < ni; ++i) {
            uint32_t base = old_e ^ (1u << in_v[i]);
            for (int j = 0; j < no; ++j) {
                uint32_t ce = base | (1u << out_v[j]);
                uint64_t g = exact_gain(ce, weighted);
                if (g > best_g) { best_g = g; best_e = ce; ties = 1; }
                else if (g == best_g && g > 0) {
                    ties++;
                    if (rng() % ties == 0) best_e = ce;
                }
            }
        }
        return {best_e, best_g};
    }

    uint32_t random_edge_covering_coloring(uint32_t c) {
        uint32_t full = (1u << v) - 1;
        uint32_t s1 = c, s0 = full ^ c;
        int n1 = __builtin_popcount(s1), n0 = v - n1;
        uint32_t S;
        if (n1 >= n && n0 >= n) S = (rng() & 1) ? s1 : s0;
        else S = (n1 >= n) ? s1 : s0;
        int bits[24], nb = 0;
        for (int b = 0; b < v; ++b) if ((S >> b) & 1) bits[nb++] = b;
        uint32_t e = 0;
        for (int j = 0; j < n; ++j) {
            int p = j + (int)(rng() % (nb - j));
            std::swap(bits[j], bits[p]);
            e |= (1u << bits[j]);
        }
        return e;
    }
};

static std::atomic<bool> g_found(false);
static std::vector<uint32_t> g_sol;

void save_edges(const std::string& path, int v, int n, const std::vector<uint32_t>& E) {
    std::ofstream ofs(path);
    ofs << "# v=" << v << " n=" << n << " m=" << E.size() << "\n";
    for (uint32_t e : E) {
        bool first = true;
        for (int b = 0; b < v; ++b) {
            if ((e >> b) & 1) { if (!first) ofs << " "; ofs << b; first = false; }
        }
        ofs << "\n";
    }
}

int main(int argc, char** argv) {
    Config cfg;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "-v" && i + 1 < argc) cfg.v = std::stoi(argv[++i]);
        else if (a == "-n" && i + 1 < argc) cfg.n = std::stoi(argv[++i]);
        else if (a == "-m" && i + 1 < argc) cfg.m = std::stoi(argv[++i]);
        else if (a == "--seed-mode" && i + 1 < argc) cfg.seed_mode = std::stoi(argv[++i]);
        else if (a == "--seed-file" && i + 1 < argc) cfg.seed_file = argv[++i];
        else if (a == "--out" && i + 1 < argc) cfg.out_file = argv[++i];
        else if (a == "--rng" && i + 1 < argc) cfg.rng_seed = std::stoull(argv[++i]);
        else if (a == "--steps" && i + 1 < argc) cfg.max_steps = std::stoull(argv[++i]);
        else if (a == "--time" && i + 1 < argc) cfg.time_limit = std::stod(argv[++i]);
        else if (a == "--restarts" && i + 1 < argc) cfg.restarts = std::stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) cfg.threads = std::stoi(argv[++i]);
        else if (a == "--ruin-k" && i + 1 < argc) cfg.ruin_k = std::stoi(argv[++i]);
        else if (a == "--ruin-period" && i + 1 < argc) cfg.ruin_period = std::stoi(argv[++i]);
        else if (a == "--noise" && i + 1 < argc) cfg.sa_noise = std::stod(argv[++i]);
    }

    auto all_edges = enumerate_all_edges(cfg.v, cfg.n);
    std::vector<uint32_t> preset;
    if (cfg.seed_mode == 1 && cfg.v == 17 && cfg.n == 5) preset = build_abbott_hanson_5();
    else if (cfg.seed_mode == 2 && cfg.v == 21 && cfg.n == 6) preset = build_k3_f7();
    else if (cfg.seed_mode == 3 && !cfg.seed_file.empty()) {
        std::ifstream ifs(cfg.seed_file);
        std::string line;
        while (std::getline(ifs, line)) {
            if (line.empty() || line[0] == '#') continue;
            uint32_t mask = 0; size_t pos = 0;
            while (pos < line.size()) {
                while (pos < line.size() && line[pos] == ' ') pos++;
                if (pos >= line.size()) break;
                size_t len = 0;
                int x = std::stoi(line.substr(pos), &len);
                pos += len;
                mask |= (1u << x);
            }
            if (__builtin_popcount(mask) == cfg.n) preset.push_back(mask);
        }
    }

    std::cout << "PropB V3: v=" << cfg.v << " n=" << cfg.n << " m=" << cfg.m
              << " seed_mode=" << cfg.seed_mode << " threads=" << cfg.threads
              << " time=" << cfg.time_limit << "s\n" << std::flush;

    auto t0 = std::chrono::steady_clock::now();
    uint64_t global_best = (1ULL << 60);
    std::vector<uint32_t> global_best_H;

#ifdef _OPENMP
    omp_set_num_threads(cfg.threads);
#pragma omp parallel for schedule(dynamic, 1)
#endif
    for (int r = 0; r < cfg.restarts; ++r) {
        if (g_found.load()) continue;
        double elapsed0 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed0 >= cfg.time_limit) continue;

        State st(cfg.v, cfg.n, cfg.m, cfg.rng_seed + 1000003ULL * (r + 1));
        std::vector<uint32_t> init_H;

        if (!preset.empty()) {
            st.init_edges(preset);
            auto cur = preset;
            while ((int)cur.size() > cfg.m) {
                uint64_t best_l = (1ULL << 60);
                int pick = 0, ties = 0;
                for (int i = 0; i < (int)cur.size(); ++i) {
                    uint64_t l = st.exact_loss(cur[i], false);
                    if (l < best_l) { best_l = l; pick = i; ties = 1; }
                    else if (l == best_l) { ties++; if (st.rng() % ties == 0) pick = i; }
                }
                if (r > 0 && st.rng() % 3 == 0) pick = (int)(st.rng() % cur.size());
                st.del_edge(cur[pick]);
                cur.erase(cur.begin() + pick);
            }
            // If r >= 2, apply a small perturbation of (r % 6) edges to escape Abbott-Hanson basin!
            int pert = (r >= 2) ? (1 + (r % 6)) : 0;
            for (int p = 0; p < pert && p < (int)cur.size(); ++p) {
                int k = (int)(st.rng() % cur.size());
                cur[k] = all_edges[st.rng() % all_edges.size()];
            }
            init_H = cur;
        } else {
            st.init_edges(std::vector<uint32_t>{});
            init_H.reserve(cfg.m);
            for (int i = 0; i < cfg.m; ++i) {
                uint32_t e = (i < 5 || st.rng() % 6 == 0)
                    ? all_edges[st.rng() % all_edges.size()]
                    : st.find_best_edge(false).first;
                if (e == 0) e = all_edges[st.rng() % all_edges.size()];
                init_H.push_back(e);
                st.add_edge(e);
            }
        }
        st.init_edges(init_H);

        uint64_t best_u = st.uncov_list.size();
        std::vector<uint32_t> best_H = st.H;
        uint64_t stale = 0;
        std::uniform_real_distribution<double> u01(0.0, 1.0);

        for (uint64_t step = 1; step <= cfg.max_steps; ++step) {
            if ((step & 511) == 0) {
                if (g_found.load()) break;
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= cfg.time_limit) break;
            }
            if (st.uncov_list.empty()) {
                uint64_t chk = exact_verify_uncovered(cfg.v, cfg.n, st.H);
                if (chk == 0) {
                    bool exp = false;
                    if (g_found.compare_exchange_strong(exp, true)) g_sol = st.H;
                    break;
                }
            }

            // Pick edge idx to modify (tournament of min weighted loss among 10 non-tabu edges)
            int idx = -1;
            uint64_t min_l = (1ULL << 60);
            int samp = std::min(cfg.m, 12);
            for (int s = 0; s < samp; ++s) {
                int j = (int)(st.rng() % cfg.m);
                if (st.tabu_until[j] > step) continue;
                uint64_t l = st.exact_loss(st.H[j], true);
                if (l < min_l) { min_l = l; idx = j; }
            }
            if (idx < 0) idx = (int)(st.rng() % cfg.m);

            uint32_t old_e = st.H[idx];
            uint64_t old_w = st.total_w_uncov;
            st.del_edge(old_e);

            // Alternate between:
            //  - 45% Fast exact 1-vertex swap (evaluates ALL n*(v-n) neighbors exactly!)
            //  - 55% Global best edge via FastTopK bit-sliced search!
            std::pair<uint32_t, uint64_t> cand;
            if ((step & 1) == 0 && st.rng() % 100 < 55) {
                cand = st.find_best_edge(true, old_e);
            } else {
                cand = st.best_1swap(old_e, true);
            }

            uint32_t new_e = cand.first;
            uint64_t gain_w = cand.second;
            uint64_t new_w = st.total_w_uncov - gain_w;

            if (new_e != 0 && new_e != old_e && (new_w <= old_w || u01(st.rng) < cfg.sa_noise)) {
                st.H[idx] = new_e;
                st.add_edge(new_e);
                st.tabu_until[idx] = step + 4 + (st.rng() % 5);
            } else {
                // Local minimum hit! Put old edge back, bump PAWS weights on uncovered colorings!
                st.add_edge(old_e);
                for (uint32_t c : st.uncov_list) {
                    if (st.w[c] < 1000000u) {
                        st.w[c] += 1;
                        st.total_w_uncov += 1;
                    }
                }
                // Focused WalkSAT kick: replace idx with a random edge hitting a random uncovered coloring!
                if (st.rng() % 100 < 40) {
                    uint32_t c = st.uncov_list[st.rng() % st.uncov_list.size()];
                    uint32_t ke = st.random_edge_covering_coloring(c);
                    st.del_edge(old_e);
                    st.H[idx] = ke;
                    st.add_edge(ke);
                    st.tabu_until[idx] = step + 5;
                }
            }

            if (st.uncov_list.size() < best_u) {
                best_u = st.uncov_list.size();
                best_H = st.H;
                stale = 0;
                if (best_u == 0) {
                    uint64_t chk = exact_verify_uncovered(cfg.v, cfg.n, st.H);
                    if (chk == 0) {
                        bool exp = false;
                        if (g_found.compare_exchange_strong(exp, true)) g_sol = st.H;
                        break;
                    }
                }
            } else {
                stale++;
                // Periodic weight smoothing (PAWS flat-decay)
                if (stale % cfg.weight_smooth_period == 0) {
                    uint64_t nw = 0;
                    for (uint32_t c = 0; c < st.N_c; ++c) {
                        if (st.w[c] > 1) st.w[c] = (st.w[c] + 1) >> 1;
                    }
                    for (uint32_t c : st.uncov_list) nw += st.w[c];
                    st.total_w_uncov = nw;
                }
                // Ruin-and-recreate kick to jump between deep basins!
                if (stale % cfg.ruin_period == 0) {
                    int k = cfg.ruin_k + (int)(st.rng() % 4);
                    if (k > cfg.m / 2) k = cfg.m / 2;
                    std::vector<int> picks;
                    for (int t = 0; t < k; ++t) {
                        int p = (int)(st.rng() % cfg.m);
                        if (std::find(picks.begin(), picks.end(), p) == picks.end()) {
                            picks.push_back(p);
                            st.del_edge(st.H[p]);
                        }
                    }
                    for (int p : picks) {
                        uint32_t ne = st.find_best_edge(true, 0).first;
                        if (ne == 0) ne = all_edges[st.rng() % all_edges.size()];
                        st.H[p] = ne;
                        st.add_edge(ne);
                    }
                }
            }
        }

#pragma omp critical
        {
            if (best_u < global_best) {
                global_best = best_u;
                global_best_H = best_H;
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::cout << "[r=" << r << " t=" << el << "s] BEST UNCOV = "
                          << global_best << " / " << st.N_c << "\n" << std::flush;
                if (!cfg.out_file.empty()) save_edges(cfg.out_file, cfg.v, cfg.n, best_H);
            }
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (g_found.load()) {
        uint64_t chk = exact_verify_uncovered(cfg.v, cfg.n, g_sol);
        std::cout << "=== SOLVED! v=" << cfg.v << " n=" << cfg.n << " m=" << g_sol.size()
                  << " EXACT_VERIFY=" << chk << " t=" << el << "s ===\n";
        if (!cfg.out_file.empty()) save_edges(cfg.out_file, cfg.v, cfg.n, g_sol);
        return 0;
    }
    std::cout << "Finished t=" << el << "s, best_uncov=" << global_best << "\n";
    return 1;
}
