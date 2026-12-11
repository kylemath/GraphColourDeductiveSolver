// Blazing-fast, 100%-exact, zero-float Bit-Parallel C++17 Multi-Cut B&B + Exact cp5 + Hyperedge Killer Tracker
// for Steinberger All-Degree (d = 5..inf) r <= 14 Pure-D Unavoidability!
//
// Zero floating-point arithmetic anywhere (`int64_t` weights + `uint8_t` 5-bit domain masks only).
// Exact 1-for-1 semantics with referee_kit/generate_from_first_principles.py (`_make_sym_fitter` + `verify_emb_pure`).
//
// Modes:
//   ./fast_hb_bnb eval <bank.txt> <rules.txt> <words.txt> <scale> <n_threads> <max_wits> [dump_hyperedges=0]
//   ./fast_hb_bnb cp5  <rules.txt> <scale>
//
// Rules file format:
//   N_RULES
//   For each rule:
//     nU w_int
//     For j in 0..nU-1: sp_lo sp_hi hat_lo hat_hi nf [f_lo f_hi]*nf
//
// Words file format (one per line):
//   wid d lk_0 ... lk_{d-1} q_shift_int
//
// Output (eval mode):
//   O <wid> <q_eff_int> <nv> <vc0> <g0> ... <vc_{nv-1}> <g_{nv-1}>
//   (if dump_hyperedges=1, for each used pruning clause:)
//   H <wid> <ncids> <cid_0> ... <cid_{ncids-1}>
//   SUMMARY total=<N> open_words=<M> open_wits=<W>

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <pthread.h>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

// ============================================================================
// 1. Exact B2Host & Pure-D Config Embedding Matcher (bit-exact with b2_emb_matcher)
// ============================================================================

struct Slot {
    bool is_r;
    int v;
};

struct Config {
    int id;
    int r;
    int m;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rows;
    std::vector<std::vector<int>> rev_slot;
};

struct Anchor {
    int cid_idx;  // index in CFGS
    int cfg_id;   // real config id
    int a0;
    int sh0;
    int sigma;
    int req_d;
    std::vector<std::pair<int, int>> extra;
};

static std::vector<Config> CFGS;
static std::array<std::vector<Anchor>, 100> BUCKETS_FULL;
static std::array<std::vector<Anchor>, 100> BUCKETS_249;

static inline int bkt_idx(int Lp, int Lc, int Ln) {
    return (Lp - 5) * 20 + (Lc - 5) * 5 + (Ln - 5);
}

static inline int mod_pos(int x, int m) {
    int r = x % m;
    return r < 0 ? r + m : r;
}

static void load_bank(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Failed to open bank: " << path << "\n";
        std::exit(1);
    }
    int N = 0;
    in >> N;
    CFGS.reserve(N);
    for (int idx = 0; idx < N; ++idx) {
        Config c;
        in >> c.id >> c.r >> c.m;
        c.deg.resize(c.m);
        c.rows.resize(c.m);
        c.rev_slot.assign(c.m, std::vector<int>(c.m, -1));
        for (int a = 0; a < c.m; ++a) {
            int g;
            in >> g;
            c.deg[a] = g;
            c.rows[a].resize(g);
            for (int k = 0; k < g; ++k) {
                int ir, v;
                in >> ir >> v;
                c.rows[a][k] = {ir != 0, v};
                if (ir == 0) c.rev_slot[a][v] = k;
            }
        }
        CFGS.push_back(std::move(c));
    }
}

static void build_anchor_index() {
    for (int ci = 0; ci < (int)CFGS.size(); ++ci) {
        const auto& cfg = CFGS[ci];
        int m = cfg.m;
        int ring = cfg.r;
        const auto& deg = cfg.deg;
        const auto& rows = cfg.rows;
        bool is249 = (cfg.id < 249);

        // Case A: interior c0 maps to hub 0
        for (int c0 = 0; c0 < m; ++c0) {
            int d0 = deg[c0];
            if (d0 < 5 || d0 > 14) continue;
            int k_c0 = -1;
            for (int k = 0; k < d0; ++k) {
                if (!rows[c0][k].is_r) { k_c0 = k; break; }
            }
            if (k_c0 < 0) continue;
            int b0 = rows[c0][k_c0].v;
            int gb = deg[b0];
            if (gb < 5 || gb > 8) continue;
            int kb = cfg.rev_slot[b0][c0];
            for (int sigma : {-1, 1}) {
                int sh_b = mod_pos(-sigma * kb, gb);
                std::vector<std::pair<int, int>> spoke_reqs;
                bool valid_a = true;
                int req_prev = -1, req_next = -1;
                for (int off = 1; off < d0; ++off) {
                    auto sl = rows[c0][(k_c0 + off) % d0];
                    if (!sl.is_r) {
                        int dgb = deg[sl.v];
                        if (dgb < 5 || dgb > 8) { valid_a = false; break; }
                        int soff = mod_pos(sigma * off, d0);
                        if (soff == d0 - 1) req_prev = dgb;
                        else if (soff == 1) req_next = dgb;
                        else spoke_reqs.push_back({soff, dgb});
                    }
                }
                if (!valid_a) continue;
                int lp_lo = (req_prev >= 0) ? req_prev : 5, lp_hi = (req_prev >= 0) ? req_prev : 9;
                int ln_lo = (req_next >= 0) ? req_next : 5, ln_hi = (req_next >= 0) ? req_next : 9;
                for (int Lp = lp_lo; Lp <= lp_hi; ++Lp) {
                    for (int Ln = ln_lo; Ln <= ln_hi; ++Ln) {
                        Anchor anc{ci, cfg.id, b0, sh_b, sigma, d0, spoke_reqs};
                        BUCKETS_FULL[bkt_idx(Lp, gb, Ln)].push_back(anc);
                        if (is249) BUCKETS_249[bkt_idx(Lp, gb, Ln)].push_back(std::move(anc));
                    }
                }
            }
        }

        // Case B: ring vertex t0 maps to hub 0
        for (int t0 = 0; t0 < ring; ++t0) {
            int a0 = -1, k0 = -1;
            for (int a = 0; a < m && a0 < 0; ++a) {
                for (int k = 0; k < deg[a]; ++k) {
                    if (rows[a][k].is_r && rows[a][k].v == t0) { a0 = a; k0 = k; break; }
                }
            }
            if (a0 < 0) continue;
            int g0 = deg[a0];
            if (g0 < 5 || g0 > 8) continue;
            for (int sigma : {-1, 1}) {
                int sh0 = mod_pos(-sigma * k0, g0);
                int kp = mod_pos(k0 + sigma, g0);
                int kn = mod_pos(k0 - sigma, g0);
                auto slp = rows[a0][kp];
                auto sln = rows[a0][kn];
                if (!slp.is_r && (deg[slp.v] < 5 || deg[slp.v] > 8)) continue;
                if (!sln.is_r && (deg[sln.v] < 5 || deg[sln.v] > 8)) continue;

                std::vector<std::pair<int, int>> extra_b;
                bool valid_b = true;
                int u_cur = a0, k_zero = k0;
                for (int step = 1; step < m; ++step) {
                    int gu = deg[u_cur];
                    auto sl = rows[u_cur][mod_pos(k_zero - sigma, gu)];
                    if (sl.is_r) break;
                    int b_nxt = sl.v;
                    if (deg[b_nxt] < 5 || deg[b_nxt] > 8) { valid_b = false; break; }
                    int kb_prev = cfg.rev_slot[b_nxt][u_cur];
                    k_zero = mod_pos(kb_prev - sigma, deg[b_nxt]);
                    if (!rows[b_nxt][k_zero].is_r) { valid_b = false; break; }
                    if (step >= 2) extra_b.push_back({step, deg[b_nxt]});
                    u_cur = b_nxt;
                }
                u_cur = a0; k_zero = k0;
                for (int step = 1; step < m && valid_b; ++step) {
                    int gu = deg[u_cur];
                    auto sl = rows[u_cur][mod_pos(k_zero + sigma, gu)];
                    if (sl.is_r) break;
                    int b_prv = sl.v;
                    if (deg[b_prv] < 5 || deg[b_prv] > 8) { valid_b = false; break; }
                    int kb_nxt = cfg.rev_slot[b_prv][u_cur];
                    k_zero = mod_pos(kb_nxt + sigma, deg[b_prv]);
                    if (!rows[b_prv][k_zero].is_r) { valid_b = false; break; }
                    if (step >= 2) extra_b.push_back({-step, deg[b_prv]});
                    u_cur = b_prv;
                }
                if (!valid_b) continue;
                int lp_lo = slp.is_r ? 5 : deg[slp.v], lp_hi = slp.is_r ? 9 : deg[slp.v];
                int ln_lo = sln.is_r ? 5 : deg[sln.v], ln_hi = sln.is_r ? 9 : deg[sln.v];
                for (int Lp = lp_lo; Lp <= lp_hi; ++Lp) {
                    for (int Ln = ln_lo; Ln <= ln_hi; ++Ln) {
                        Anchor anc{ci, cfg.id, a0, sh0, sigma, 0, extra_b};
                        BUCKETS_FULL[bkt_idx(Lp, g0, Ln)].push_back(anc);
                        if (is249) BUCKETS_249[bkt_idx(Lp, g0, Ln)].push_back(std::move(anc));
                    }
                }
            }
        }
    }
}

struct B2Host {
    int d;
    std::array<int, 16> link;
    int Z[100];
    int M;
    int z_idx[100];

    void init(int d_, const std::array<int, 16>& link_) {
        d = d_;
        link = link_;
        M = 0;
        for (int i = 0; i < 100; ++i) z_idx[i] = -1;
        for (int i = 0; i < d; ++i) {
            int L = link[i];
            if (L == 6) {
                Z[M++] = 1 + 2 * d + 3 * i;
            } else if (L == 7) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 1;
            } else if (L == 8) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 1;
                Z[M++] = 1 + 2 * d + 3 * i + 2;
            } else if (L >= 9) {
                Z[M++] = 1 + 2 * d + 3 * i;
                Z[M++] = 1 + 2 * d + 3 * i + 2;
            }
            Z[M++] = 1 + d + i;
        }
        for (int t = 0; t < M; ++t) z_idx[Z[t]] = t;
    }

    inline int base_row(int hv, int g, int* buf) const {
        if (hv == 0) {
            if (d != g) return -1;
            for (int i = 0; i < d; ++i) buf[i] = 1 + i;
            return d;
        }
        if (1 <= hv && hv <= d) {
            int i = hv - 1;
            int L = link[i];
            if (L > 8 || L != g) return -1;
            int p = 0;
            buf[p++] = 0;
            buf[p++] = 1 + (i + d - 1) % d;
            buf[p++] = 1 + d + (i + d - 1) % d;
            for (int j0 = 0; j0 < L - 5; ++j0) buf[p++] = 1 + 2 * d + 3 * i + j0;
            buf[p++] = 1 + d + i;
            buf[p++] = 1 + (i + 1) % d;
            return p;
        }
        if (1 + d <= hv && hv < 1 + 2 * d) {
            if (g < 5 || g > 8 || z_idx[hv] < 0) return -1;
            int i = hv - 1 - d;
            int t = z_idx[hv];
            int p = 0;
            buf[p++] = Z[(t + 1) % M];
            buf[p++] = 1 + (i + 1) % d;
            buf[p++] = 1 + i;
            buf[p++] = Z[(t + M - 1) % M];
            for (int k = 0; k < g - 4; ++k) buf[p++] = 2000;
            return p;
        }
        if (1 + 2 * d <= hv && hv < 1 + 5 * d) {
            if (g < 5 || g > 8 || z_idx[hv] < 0) return -1;
            int q = hv - 1 - 2 * d;
            int i = q / 3, j = (q % 3) + 1;
            if (link[i] >= 9 && j == 2) return -1;
            int t = z_idx[hv];
            int p = 0;
            buf[p++] = Z[(t + 1) % M];
            buf[p++] = 1 + i;
            buf[p++] = Z[(t + M - 1) % M];
            for (int k = 0; k < g - 3; ++k) buf[p++] = 2000;
            return p;
        }
        return -1;
    }

    bool verify_emb_pure(const Config& cfg, const int* phi, int sigma, const int* shifts,
                         std::vector<std::pair<int, int>>& out_reqs) const {
        int m = cfg.m;
        int ring = cfg.r;
        const auto& deg = cfg.deg;
        const auto& rows = cfg.rows;

        uint8_t in_phi[100] = {0};
        uint8_t is_pinch_hv[100] = {0};
        for (int a = 0; a < m; ++a) {
            int hv = phi[a];
            if (hv < 0 || hv >= 100 || in_phi[hv]) return false;
            in_phi[hv] = 1;
            if (deg[a] == 5 && 1 + d <= hv && hv < 1 + 2 * d) is_pinch_hv[hv] = 1;
        }
        uint8_t is_pinch[100] = {0};
        for (int t = 0; t < M; ++t) is_pinch[t] = is_pinch_hv[Z[t]];

        int rep[100];
        for (int u = 0; u < M; ++u) {
            int cur = u;
            for (int step = 0; step < M; ++step) {
                int u1 = (cur + 1) % M;
                if (is_pinch[u1]) cur = u1;
                else break;
            }
            rep[u] = cur;
        }
        for (int u = 0; u < M; ++u) {
            if (is_pinch[(u + 1) % M] && rep[u] != rep[(u + 1) % M]) return false;
        }

        int rf_rows[32][16];
        for (int a = 0; a < m; ++a) {
            int hv = phi[a];
            int g = deg[a];
            int p = 0;
            if (hv == 0) {
                if (d != g) return false;
                for (int i = 0; i < d; ++i) rf_rows[a][p++] = 1 + i;
            } else if (1 <= hv && hv <= d) {
                int i = hv - 1;
                int L = link[i];
                if (L > 8 || L != g) return false;
                rf_rows[a][p++] = 0;
                rf_rows[a][p++] = 1 + (i + d - 1) % d;
                rf_rows[a][p++] = 1 + d + (i + d - 1) % d;
                for (int j0 = 0; j0 < L - 5; ++j0) rf_rows[a][p++] = 1 + 2 * d + 3 * i + j0;
                rf_rows[a][p++] = 1 + d + i;
                rf_rows[a][p++] = 1 + (i + 1) % d;
            } else if (1 + d <= hv && hv < 1 + 2 * d) {
                if (g < 5 || g > 8 || z_idx[hv] < 0) return false;
                int i = hv - 1 - d;
                int t = z_idx[hv];
                rf_rows[a][p++] = Z[(t + 1) % M];
                rf_rows[a][p++] = 1 + (i + 1) % d;
                rf_rows[a][p++] = 1 + i;
                rf_rows[a][p++] = Z[(t + M - 1) % M];
                rf_rows[a][p++] = 2000 + rep[(t + M - 1) % M];
                if (g > 5) {
                    for (int s = 0; s < g - 6; ++s) rf_rows[a][p++] = 3000 + 10 * a + s;
                    rf_rows[a][p++] = 2000 + rep[t];
                }
            } else if (1 + 2 * d <= hv && hv < 1 + 5 * d) {
                if (g < 5 || g > 8 || z_idx[hv] < 0) return false;
                int q = hv - 1 - 2 * d;
                int i = q / 3, j = (q % 3) + 1;
                if (link[i] >= 9 && j == 2) return false;
                int t = z_idx[hv];
                rf_rows[a][p++] = Z[(t + 1) % M];
                rf_rows[a][p++] = 1 + i;
                rf_rows[a][p++] = Z[(t + M - 1) % M];
                rf_rows[a][p++] = 2000 + rep[(t + M - 1) % M];
                for (int s = 0; s < g - 5; ++s) rf_rows[a][p++] = 3000 + 10 * a + s;
                rf_rows[a][p++] = 2000 + rep[t];
            } else {
                return false;
            }
            if (p != g) return false;
            for (int u = 0; u < g; ++u)
                for (int w = u + 1; w < g; ++w)
                    if (rf_rows[a][u] == rf_rows[a][w]) return false;
        }

        int rho[16];
        for (int t = 0; t < ring; ++t) rho[t] = -1;
        int rho_cnt = 0;
        for (int a = 0; a < m; ++a) {
            int g = deg[a], sh = shifts[a];
            for (int k = 0; k < g; ++k) {
                int fv = rf_rows[a][mod_pos(sh + sigma * k, g)];
                auto sl = rows[a][k];
                if (sl.is_r && rho[sl.v] < 0) {
                    rho[sl.v] = fv;
                    rho_cnt++;
                }
            }
        }
        if (rho_cnt != ring) return false;
        for (int a = 0; a < m; ++a) {
            int g = deg[a], sh = shifts[a];
            for (int k = 0; k < g; ++k) {
                int fv = rf_rows[a][mod_pos(sh + sigma * k, g)];
                auto sl = rows[a][k];
                if (!sl.is_r) {
                    if (fv != phi[sl.v]) return false;
                } else {
                    if ((fv < 100 && in_phi[fv]) || rho[sl.v] != fv) return false;
                }
            }
        }

        out_reqs.clear();
        for (int a = 0; a < m; ++a) {
            int hv = phi[a];
            int g = deg[a];
            if (1 + d <= hv && hv < 1 + 2 * d) out_reqs.push_back({100 + (hv - 1 - d), g});
            else if (1 + 2 * d <= hv && hv < 1 + 5 * d) out_reqs.push_back({200 + (hv - 1 - 2 * d), g});
        }
        std::sort(out_reqs.begin(), out_reqs.end());
        out_reqs.erase(std::unique(out_reqs.begin(), out_reqs.end()), out_reqs.end());
        return true;
    }
};

static inline bool is_subset_sorted(const std::vector<std::pair<int, int>>& a,
                                    const std::vector<std::pair<int, int>>& b) {
    if (a.size() > b.size()) return false;
    size_t j = 0;
    for (size_t i = 0; i < a.size(); ++i) {
        while (j < b.size() && b[j] < a[i]) ++j;
        if (j == b.size() || b[j] != a[i]) return false;
        ++j;
    }
    return true;
}

struct MatchedClause {
    std::vector<std::pair<int, int>> reqs;
    std::vector<int> cids;  // all config IDs yielding a subset of `reqs` (populated when collect_all_cids=true)
};

static void match_word_clauses(int d, const std::array<int, 16>& link,
                               const uint8_t var_ok[400], bool use_249,
                               bool collect_all_cids,
                               std::vector<MatchedClause>& out_clauses,
                               bool& found_uncond,
                               std::vector<int>& uncond_cids) {
    out_clauses.clear();
    found_uncond = false;
    uncond_cids.clear();

    B2Host host;
    host.init(d, link);
    const auto& bkts = use_249 ? BUCKETS_249 : BUCKETS_FULL;

    int phi[32], shifts[32], que[32];
    int rfa[16], rfb[16];
    std::vector<std::pair<int, int>> reqs;
    reqs.reserve(16);

    for (int i = 0; i < d; ++i) {
        if (found_uncond && !collect_all_cids) break;
        int Lc = link[i];
        if (Lc > 8) continue;
        int Lp = link[(i + d - 1) % d];
        int Ln = link[(i + 1) % d];
        int hv0 = 1 + i;
        const auto& bkt = bkts[bkt_idx(Lp, Lc, Ln)];

        for (const auto& anc : bkt) {
            if (found_uncond && !collect_all_cids) break;
            if (anc.req_d != 0 && anc.req_d != d) continue;
            bool extra_ok = true;
            for (const auto& [off, dg] : anc.extra) {
                if (link[mod_pos(i + off, d)] != dg) { extra_ok = false; break; }
            }
            if (!extra_ok) continue;

            const auto& cfg = CFGS[anc.cid_idx];
            int m = cfg.m;
            if (m > 32) continue;
            for (int u = 0; u < m; ++u) phi[u] = -1;
            uint8_t used[100] = {0};
            phi[anc.a0] = hv0;
            shifts[anc.a0] = anc.sh0;
            used[hv0] = 1;
            que[0] = anc.a0;
            int head = 0, tail = 1;
            bool ok = true;

            while (head < tail) {
                int u = que[head++];
                int gu = cfg.deg[u], shu = shifts[u], hvu = phi[u];
                if (host.base_row(hvu, gu, rfa) < 0) { ok = false; break; }
                const auto& row_u = cfg.rows[u];
                for (int k = 0; k < gu; ++k) {
                    if (row_u[k].is_r) continue;
                    int b = row_u[k].v;
                    int fv = rfa[mod_pos(shu + anc.sigma * k, gu)];
                    if (fv >= 2000 || (anc.req_d == 0 && fv == 0)) { ok = false; break; }
                    if (phi[b] == -1) {
                        if (fv >= 100 || used[fv]) { ok = false; break; }
                        if (1 + d <= fv && fv < 1 + 2 * d) {
                            if (!var_ok[100 + (fv - 1 - d)]) { ok = false; break; }
                        } else if (1 + 2 * d <= fv && fv < 1 + 5 * d) {
                            if (!var_ok[200 + (fv - 1 - 2 * d)]) { ok = false; break; }
                        }
                        int gb = cfg.deg[b];
                        if (host.base_row(fv, gb, rfb) < 0) { ok = false; break; }
                        int slot_b = -1;
                        for (int s = 0; s < gb; ++s) if (rfb[s] == hvu) { slot_b = s; break; }
                        if (slot_b < 0) { ok = false; break; }
                        int kb = cfg.rev_slot[b][u];
                        shifts[b] = mod_pos(slot_b - anc.sigma * kb, gb);
                        phi[b] = fv;
                        used[fv] = 1;
                        que[tail++] = b;
                    } else if (phi[b] != fv) {
                        ok = false; break;
                    }
                }
                if (!ok) break;
            }
            if (!ok || tail != m) continue;
            if (!host.verify_emb_pure(cfg, phi, anc.sigma, shifts, reqs)) continue;
            bool vok = true;
            for (const auto& [vc, g] : reqs) {
                if (vc < 0 || vc >= 400 || !var_ok[vc]) { vok = false; break; }
            }
            if (!vok) continue;

            if (reqs.empty()) {
                found_uncond = true;
                uncond_cids.push_back(cfg.id);
                continue;
            }
            if (found_uncond) continue;

            if (!collect_all_cids) {
                bool subsumed = false;
                for (const auto& ex_c : out_clauses) {
                    if (is_subset_sorted(ex_c.reqs, reqs)) { subsumed = true; break; }
                }
                if (subsumed) continue;
                size_t wpos = 0;
                for (size_t k = 0; k < out_clauses.size(); ++k) {
                    if (!is_subset_sorted(reqs, out_clauses[k].reqs)) {
                        if (wpos != k) out_clauses[wpos] = std::move(out_clauses[k]);
                        wpos++;
                    }
                }
                out_clauses.resize(wpos);
                out_clauses.push_back({reqs, {cfg.id}});
            } else {
                // Keep exact minimal antichain AND collect ALL cids producing exact same minimal clause!
                bool strict_sub = false;
                int eq_idx = -1;
                for (size_t k = 0; k < out_clauses.size(); ++k) {
                    if (out_clauses[k].reqs == reqs) { eq_idx = (int)k; break; }
                    if (is_subset_sorted(out_clauses[k].reqs, reqs)) { strict_sub = true; break; }
                }
                if (eq_idx >= 0) {
                    auto& vc = out_clauses[eq_idx].cids;
                    if (std::find(vc.begin(), vc.end(), cfg.id) == vc.end()) vc.push_back(cfg.id);
                    continue;
                }
                if (strict_sub) continue;
                size_t wpos = 0;
                for (size_t k = 0; k < out_clauses.size(); ++k) {
                    if (!is_subset_sorted(reqs, out_clauses[k].reqs)) {
                        if (wpos != k) out_clauses[wpos] = std::move(out_clauses[k]);
                        wpos++;
                    }
                }
                out_clauses.resize(wpos);
                out_clauses.push_back({reqs, {cfg.id}});
            }
        }
    }
    if (found_uncond && collect_all_cids) {
        std::sort(uncond_cids.begin(), uncond_cids.end());
        uncond_cids.erase(std::unique(uncond_cids.begin(), uncond_cids.end()), uncond_cids.end());
    }
}

// ============================================================================
// 2. Exact Signed Rule Representation & `_make_sym_fitter` in C++ (1-for-1!)
// ============================================================================

struct RuleSlot {
    int sp_lo, sp_hi;
    int hat_lo, hat_hi;
    int nf;
    std::array<std::pair<int, int>, 4> fans;
    bool any_fan_restricted;
};

struct Rule {
    int nU;
    int64_t w;
    std::array<RuleSlot, 8> su;
};

static std::array<std::vector<Rule>, 9> RULES_BY_NU;

// Optional exact 357-dim clamping-invariant seam theta = (beta_E[342], beta_F[12], tau[3])!
static bool HAS_SEAM = false;
static int64_t SEAM_TAU[3] = {0, 0, 0};
static std::map<std::array<int, 6>, int64_t> SEAM_BE;
static std::map<std::array<int, 3>, int64_t> SEAM_BF;

static void load_seam(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Failed to open seam file: " << path << "\n";
        std::exit(1);
    }
    HAS_SEAM = true;
    SEAM_BE.clear();
    SEAM_BF.clear();
    in >> SEAM_TAU[0] >> SEAM_TAU[1] >> SEAM_TAU[2];
    int n_be = 0;
    in >> n_be;
    for (int i = 0; i < n_be; ++i) {
        std::array<int, 6> k{};
        int64_t v = 0;
        in >> k[0] >> k[1] >> k[2] >> k[3] >> k[4] >> k[5] >> v;
        SEAM_BE[k] = v;
    }
    int n_bf = 0;
    in >> n_bf;
    for (int i = 0; i < n_bf; ++i) {
        std::array<int, 3> k{};
        int64_t v = 0;
        in >> k[0] >> k[1] >> k[2] >> v;
        assert(v >= 0 && (v % 2) == 0);
        SEAM_BF[k] = v;
    }
}

static inline std::array<int, 6> make_edge5_key(int d, const std::array<int, 16>& lk, int j) {
    int u = d, v = lk[j];
    int p1 = lk[(j + d - 1) % d], t1 = std::min(lk[(j + d - 2) % d], 7);
    int p2 = lk[(j + 1) % d],     t2 = std::min(lk[(j + 2) % d], 7);
    if (p1 < p2 || (p1 == p2 && t1 <= t2)) return {u, v, p1, t1, p2, t2};
    return {u, v, p2, t2, p1, t1};
}

static inline int64_t lookup_bf(int a, int b, int c) {
    if ((a == 5 || a == 6) && (b == 7 || c == 7)) return 0;
    if (b > c) std::swap(b, c);
    auto it = SEAM_BF.find({a, b, c});
    return (it == SEAM_BF.end()) ? 0 : it->second;
}

static inline int share_2x(int d, int w_deg) {
    if (d == w_deg) return 1;
    if (d == 7) return 0;
    if (w_deg == 7) return 2;
    return 1;  // exact share_56 = 1/2
}

static inline std::vector<std::pair<int, uint8_t>> union_conds(
    const std::vector<std::pair<int, uint8_t>>& a,
    const std::vector<std::pair<int, uint8_t>>& b) {
    std::vector<std::pair<int, uint8_t>> out;
    out.reserve(a.size() + b.size());
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i].first < b[j].first) out.push_back(a[i++]);
        else if (b[j].first < a[i].first) out.push_back(b[j++]);
        else { out.push_back({a[i].first, (uint8_t)(a[i].second & b[j].second)}); ++i; ++j; }
    }
    while (i < a.size()) out.push_back(a[i++]);
    while (j < b.size()) out.push_back(b[j++]);
    return out;
}

static void load_rules(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Failed to open rules: " << path << "\n";
        std::exit(1);
    }
    int NR = 0;
    in >> NR;
    for (int r = 0; r < NR; ++r) {
        Rule rl{};
        in >> rl.nU >> rl.w;
        for (int j = 0; j < rl.nU; ++j) {
            auto& sl = rl.su[j];
            in >> sl.sp_lo >> sl.sp_hi >> sl.hat_lo >> sl.hat_hi >> sl.nf;
            sl.any_fan_restricted = false;
            for (int fi = 0; fi < sl.nf; ++fi) {
                in >> sl.fans[fi].first >> sl.fans[fi].second;
                if (sl.fans[fi].first != 5 || sl.fans[fi].second != 9) sl.any_fan_restricted = true;
            }
        }
        if (rl.w != 0 && rl.nU >= 5 && rl.nU <= 8) {
            RULES_BY_NU[rl.nU].push_back(rl);
        }
    }
}

static inline int npriv(int L) {
    return (L == 5) ? 0 : (L >= 9 ? 3 : L - 5);
}

struct SymFitter {
    int d;
    std::array<int, 16> link;
    int r2_base[17];

    void init(int d_, const std::array<int, 16>& link_) {
        d = d_;
        link = link_;
        r2_base[0] = 0;
        for (int u = 0; u < d; ++u) r2_base[u + 1] = r2_base[u] + npriv(link[u]) + 1;
    }

    inline std::pair<int, int> sym_spoke(bool is_out, int i, int sj) const {
        // kind: 0='c', 1='v', 2='x'
        if (is_out) return {0, link[(i + sj) % d]};
        int L = link[i];
        int im1 = (i + d - 1) % d, ip1 = (i + 1) % d;
        if (sj == 0) return {0, std::min(d, 9)};
        if (sj == 1) return {0, link[im1]};
        if (sj == L - 1) return {0, link[ip1]};
        if (sj == 2) return {1, 100 + im1};
        if (sj == L - 2) return {1, 100 + i};
        return {1, 200 + 3 * i + (sj - 3)};
    }

    inline std::pair<int, int> sym_hat(bool is_out, int i, int sj) const {
        if (is_out) {
            int k = (i + sj) % d;
            return {1, 100 + (k + d - 1) % d};
        }
        int L = link[i];
        int im1 = (i + d - 1) % d, im2 = (i + d - 2) % d;
        int ip1 = (i + 1) % d, ip2 = (i + 2) % d;
        if (sj == 0) return {0, link[ip2]};
        if (sj == 1) return {0, link[im2]};
        if (sj == L - 1) return {1, (link[ip1] == 5) ? (100 + ip1) : (200 + 3 * ip1)};
        if (sj == 2) return {1, (link[im1] == 5) ? (100 + im2) : (200 + 3 * im1 + (npriv(link[im1]) - 1))};
        return {1, 300 + r2_base[i] + (sj - 3)};
    }

    inline std::pair<int, int> sym_fan(bool is_out, int i, int sj, int nf, int fi) const {
        if (is_out) {
            int k = (i + sj) % d;
            int Lk = link[k];
            return (6 <= Lk && Lk <= 8 && fi < Lk - 5) ? std::make_pair(1, 200 + 3 * k + fi) : std::make_pair(2, 0);
        }
        int L = link[i];
        int im1 = (i + d - 1) % d, im2 = (i + d - 2) % d, ip1 = (i + 1) % d;
        int m_r2 = r2_base[d];
        if (sj == 0) {
            return (6 <= d && d <= 8 && fi < d - 5) ? std::make_pair(0, link[(i + 3 + fi) % d]) : std::make_pair(2, 0);
        }
        if (sj == 1) {
            int Lm1 = link[im1];
            if (6 <= Lm1 && Lm1 <= 8 && fi < Lm1 - 5) {
                return {1, (fi == 0) ? (100 + im2) : (200 + 3 * im1 + (fi - 1))};
            }
            return {2, 0};
        }
        if (sj == L - 1) {
            int Lp1 = link[ip1];
            if (6 <= Lp1 && Lp1 <= 8 && fi < Lp1 - 5) {
                return {1, (fi + 1 < Lp1 - 5) ? (200 + 3 * ip1 + (fi + 1)) : (100 + ip1)};
            }
            return {2, 0};
        }
        if (sj == 2) {
            int mc = r2_base[i];
            int mp = (mc + m_r2 - 1) % m_r2;
            return {1, (fi == 0) ? (300 + mp) : (400 + 3 * mc + (fi - 1))};
        }
        if (sj == L - 2) {
            int mc = r2_base[ip1];
            return {1, (fi + 1 < nf) ? (400 + 3 * mc + fi) : (300 + mc)};
        }
        int mc = r2_base[i] + (sj - 2);
        return {1, 400 + 3 * mc + fi};
    }

    // Returns true if rule fits; fills sorted (vc, mask) into out_conds
    bool fit_rule(bool is_out, int i, const Rule& rl, std::vector<std::pair<int, uint8_t>>& out_conds) const {
        if (rl.w == 0) return false;
        if (is_out && !(5 <= d && d <= 8 && rl.nU == d)) return false;
        if (!is_out && !(link[i] <= 8 && rl.nU == link[i])) return false;

        int cv[16];
        int clo[16], chi[16];
        int nc = 0;

        auto add_test = [&](std::pair<int, int> sd, int lo, int hi) -> bool {
            if (lo == 5 && hi == 9) return true;
            if (sd.first == 2) return false;
            if (sd.first == 0) return (lo <= sd.second && sd.second <= hi);
            int vc = sd.second;
            for (int t = 0; t < nc; ++t) {
                if (cv[t] == vc) {
                    if (lo > clo[t]) clo[t] = lo;
                    if (hi < chi[t]) chi[t] = hi;
                    return clo[t] <= chi[t];
                }
            }
            cv[nc] = vc; clo[nc] = lo; chi[nc] = hi; nc++;
            return true;
        };

        int nU = rl.nU;
        for (int j = 0; j < nU; ++j) {
            int sj = (nU - 2 + j) % nU;
            const auto& sl = rl.su[j];
            if (!add_test(sym_spoke(is_out, i, sj), sl.sp_lo, sl.sp_hi)) return false;
            if (!add_test(sym_hat(is_out, i, sj), sl.hat_lo, sl.hat_hi)) return false;
            if (sl.any_fan_restricted) {
                if (!(sl.sp_lo == sl.sp_hi && 6 <= sl.sp_lo && sl.sp_lo <= 8 && sl.nf == sl.sp_lo - 5)) return false;
                for (int fi = 0; fi < sl.nf; ++fi) {
                    if (!add_test(sym_fan(is_out, i, sj, sl.nf, fi), sl.fans[fi].first, sl.fans[fi].second)) return false;
                }
            }
        }
        out_conds.resize(nc);
        for (int t = 0; t < nc; ++t) {
            uint8_t m = 0;
            for (int v = clo[t]; v <= chi[t]; ++v) m |= (uint8_t)(1u << (v - 5));
            out_conds[t] = {cv[t], m};
        }
        std::sort(out_conds.begin(), out_conds.end());
        return true;
    }
};

// ============================================================================
// 3. Bit-Parallel Exact Branch-and-Bound (Multi-Cut + Lossless Domain Partition)
// ============================================================================

struct Term {
    int64_t w;
    std::vector<std::pair<int, uint8_t>> cs;  // (vi, mask)
};

struct Clause {
    int orig_idx;
    std::vector<std::pair<int, uint8_t>> lits;  // (vi, 1<<(g-5))
};

static inline int highest_bit_val(uint8_t dm) {
    // dm in 1..31 -> highest set bit index (0..4) + 5
    for (int b = 4; b >= 0; --b) if (dm & (1u << b)) return b + 5;
    return 5;
}

static inline int partition_domain(uint8_t dm, const uint8_t* masks, int nm, uint8_t out_blocks[5]) {
    out_blocks[0] = dm;
    int nb = 1;
    for (int i = 0; i < nm && nb < 5; ++i) {
        uint8_t m = masks[i];
        int n2 = 0;
        uint8_t nxt[5];
        for (int k = 0; k < nb; ++k) {
            uint8_t blk = out_blocks[k];
            uint8_t b1 = blk & m;
            uint8_t b0 = blk & (uint8_t)(~m);
            if (b1 && b0) {
                nxt[n2++] = b1;
                nxt[n2++] = b0;
            } else {
                nxt[n2++] = blk;
            }
        }
        nb = n2;
        for (int k = 0; k < nb; ++k) out_blocks[k] = nxt[k];
    }
    // Sort descending by highest bit so 9+ open witnesses surface immediately!
    std::sort(out_blocks, out_blocks + nb, [](uint8_t a, uint8_t b) { return a > b; });
    return nb;
}

struct Witness {
    int64_t q_val;
    std::vector<std::pair<int, int>> sh;
};

struct BnBSolver {
    int nv;
    std::vector<int> vars_list;
    std::vector<int64_t> var_imp;
    int64_t node_cap;
    int max_wits;
    int64_t nodes;
    bool capped;
    bool track_used_clauses;
    std::vector<uint8_t> clause_used;
    std::vector<Witness> wits;

    bool dfs(std::array<uint8_t, 128> dom, int64_t cur_base,
             const std::vector<Term>& act_p,
             const std::vector<Term>& act_m,
             std::vector<Clause> act_r) {
        nodes++;
        if (node_cap > 0 && nodes > node_cap) {
            capped = true;
            return false;
        }
        // Unit propagation on killer clauses
        while (true) {
            bool changed = false;
            std::vector<Clause> new_r;
            new_r.reserve(act_r.size());
            for (const auto& cl : act_r) {
                bool sat_all = true, falsified = false;
                std::vector<std::pair<int, uint8_t>> unf;
                for (const auto& [vi, bit] : cl.lits) {
                    uint8_t dm = dom[vi];
                    if ((dm & bit) == 0) { falsified = true; break; }
                    if (dm != bit) { sat_all = false; unf.push_back({vi, bit}); }
                }
                if (falsified) continue;
                if (sat_all) {
                    if (track_used_clauses) clause_used[cl.orig_idx] = 1;
                    return true;
                }
                if (unf.size() == 1) {
                    int vi = unf[0].first;
                    uint8_t bit = unf[0].second;
                    dom[vi] &= (uint8_t)(~bit);
                    if (track_used_clauses) clause_used[cl.orig_idx] = 1;
                    if (dom[vi] == 0) return true;
                    changed = true;
                    continue;
                }
                new_r.push_back({cl.orig_idx, std::move(unf)});
            }
            act_r.swap(new_r);
            if (!changed) break;
        }

        std::vector<Term> nxt_p, nxt_m;
        nxt_p.reserve(act_p.size());
        nxt_m.reserve(act_m.size());
        int64_t rem3_pos = 0;

        int64_t u_val[128][5];
        uint8_t has_unary[128] = {0};
        uint8_t coupled[128] = {0};

        // Pair-grouped exact upper bound for 2-variable terms (up to 64 distinct pairs)
        int pair_keys[64];
        int64_t pair_val[64][25];
        int n_pairs = 0;
        auto get_pair_slot = [&](int v1, int v2) -> int {
            int key = (v1 << 8) | v2;
            for (int p = 0; p < n_pairs; ++p) if (pair_keys[p] == key) return p;
            if (n_pairs >= 64) return -1;
            int p = n_pairs++;
            pair_keys[p] = key;
            for (int c = 0; c < 25; ++c) pair_val[p][c] = 0;
            return p;
        };

        for (const auto& t : act_p) {
            bool ok = true;
            std::vector<std::pair<int, uint8_t>> unf;
            for (const auto& [vi, m] : t.cs) {
                uint8_t dm = dom[vi];
                if ((dm & m) == 0) { ok = false; break; }
                if ((dm & (uint8_t)(~m)) != 0) unf.push_back({vi, m});
            }
            if (!ok) continue;
            if (unf.empty()) {
                cur_base += t.w;
            } else {
                if (unf.size() == 1) {
                    int vi = unf[0].first;
                    uint8_t m = unf[0].second;
                    if (!has_unary[vi]) {
                        has_unary[vi] = 1;
                        u_val[vi][0] = u_val[vi][1] = u_val[vi][2] = u_val[vi][3] = u_val[vi][4] = 0;
                    }
                    for (int b = 0; b < 5; ++b) if (m & (1u << b)) u_val[vi][b] += t.w;
                } else if (unf.size() == 2) {
                    int v1 = unf[0].first, v2 = unf[1].first;
                    uint8_t m1 = unf[0].second, m2 = unf[1].second;
                    if (v1 > v2) { std::swap(v1, v2); std::swap(m1, m2); }
                    coupled[v1] = 1; coupled[v2] = 1;
                    int ps = get_pair_slot(v1, v2);
                    if (ps >= 0) {
                        for (int b1 = 0; b1 < 5; ++b1) if (m1 & (1u << b1))
                            for (int b2 = 0; b2 < 5; ++b2) if (m2 & (1u << b2))
                                pair_val[ps][b1 * 5 + b2] += t.w;
                    } else {
                        rem3_pos += t.w;
                    }
                } else {
                    rem3_pos += t.w;
                    for (const auto& [vi, _] : unf) coupled[vi] = 1;
                }
                nxt_p.push_back({t.w, std::move(unf)});
            }
        }
        for (const auto& t : act_m) {
            bool ok = true;
            std::vector<std::pair<int, uint8_t>> unf;
            for (const auto& [vi, m] : t.cs) {
                uint8_t dm = dom[vi];
                if ((dm & m) == 0) { ok = false; break; }
                if ((dm & (uint8_t)(~m)) != 0) unf.push_back({vi, m});
            }
            if (!ok) continue;
            if (unf.empty()) {
                cur_base -= t.w;
            } else {
                if (unf.size() == 1) {
                    int vi = unf[0].first;
                    uint8_t m = unf[0].second;
                    if (!has_unary[vi]) {
                        has_unary[vi] = 1;
                        u_val[vi][0] = u_val[vi][1] = u_val[vi][2] = u_val[vi][3] = u_val[vi][4] = 0;
                    }
                    for (int b = 0; b < 5; ++b) if (m & (1u << b)) u_val[vi][b] -= t.w;
                } else if (unf.size() == 2) {
                    int v1 = unf[0].first, v2 = unf[1].first;
                    uint8_t m1 = unf[0].second, m2 = unf[1].second;
                    if (v1 > v2) { std::swap(v1, v2); std::swap(m1, m2); }
                    coupled[v1] = 1; coupled[v2] = 1;
                    int ps = get_pair_slot(v1, v2);
                    if (ps >= 0) {
                        for (int b1 = 0; b1 < 5; ++b1) if (m1 & (1u << b1))
                            for (int b2 = 0; b2 < 5; ++b2) if (m2 & (1u << b2))
                                pair_val[ps][b1 * 5 + b2] -= t.w;
                    }
                } else {
                    for (const auto& [vi, _] : unf) coupled[vi] = 1;
                }
                nxt_m.push_back({t.w, std::move(unf)});
            }
        }

        for (const auto& cl : act_r) {
            for (const auto& [vi, _] : cl.lits) coupled[vi] = 1;
        }

        // Exact 1-variable grouped upper bound + Exact independent-variable elimination!
        int64_t rem_unary_ub = 0;
        uint8_t elim[128] = {0};
        bool any_elim = false;
        for (int vi = 0; vi < nv; ++vi) {
            if (!has_unary[vi]) continue;
            uint8_t dm = dom[vi];
            int64_t best_u = -(1LL << 60);
            int best_b = -1;
            for (int b = 4; b >= 0; --b) {
                if (dm & (1u << b)) {
                    if (u_val[vi][b] > best_u) {
                        best_u = u_val[vi][b];
                        best_b = b;
                    }
                }
            }
            if (!coupled[vi]) {
                cur_base += best_u;
                dom[vi] = (uint8_t)(1u << best_b);
                elim[vi] = 1;
                any_elim = true;
            } else {
                rem_unary_ub += best_u;
            }
        }

        // Exact 2-variable pair-grouped upper bound!
        int64_t pair_ub = 0;
        for (int p = 0; p < n_pairs; ++p) {
            int v1 = pair_keys[p] >> 8;
            int v2 = pair_keys[p] & 0xFF;
            uint8_t d1 = dom[v1], d2 = dom[v2];
            int64_t bp = -(1LL << 60);
            for (int b1 = 0; b1 < 5; ++b1) if (d1 & (1u << b1)) {
                int base1 = b1 * 5;
                for (int b2 = 0; b2 < 5; ++b2) if (d2 & (1u << b2)) {
                    if (pair_val[p][base1 + b2] > bp) bp = pair_val[p][base1 + b2];
                }
            }
            pair_ub += bp;
        }

        if (cur_base + rem_unary_ub + pair_ub + rem3_pos <= 0) return true;

        if (any_elim) {
            size_t wp = 0;
            for (size_t k = 0; k < nxt_p.size(); ++k) {
                if (!(nxt_p[k].cs.size() == 1 && elim[nxt_p[k].cs[0].first])) {
                    if (wp != k) nxt_p[wp] = std::move(nxt_p[k]);
                    wp++;
                }
            }
            nxt_p.resize(wp);
            size_t wm = 0;
            for (size_t k = 0; k < nxt_m.size(); ++k) {
                if (!(nxt_m[k].cs.size() == 1 && elim[nxt_m[k].cs[0].first])) {
                    if (wm != k) nxt_m[wm] = std::move(nxt_m[k]);
                    wm++;
                }
            }
            nxt_m.resize(wm);
        }

        int best_v = -1;
        if (nxt_p.empty() && nxt_m.empty()) {
            if (act_r.empty()) {
                Witness w;
                w.q_val = cur_base;
                w.sh.reserve(nv);
                for (int i = 0; i < nv; ++i) w.sh.push_back({vars_list[i], highest_bit_val(dom[i])});
                wits.push_back(std::move(w));
                return false;  // open leaf found!
            }
            size_t best_len = 1000000;
            for (const auto& cl : act_r) {
                if (cl.lits.size() < best_len) { best_len = cl.lits.size(); best_v = cl.lits[0].first; }
            }
        } else {
            int64_t scores[128] = {0};
            uint8_t active_v[128] = {0};
            for (const auto& t : nxt_p)
                for (const auto& [vi, _] : t.cs) { scores[vi] += t.w * 4 + 1; active_v[vi] = 1; }
            for (const auto& t : nxt_m)
                for (const auto& [vi, _] : t.cs) { scores[vi] += t.w * 4 + 1; active_v[vi] = 1; }
            for (const auto& cl : act_r)
                for (const auto& [vi, _] : cl.lits) if (active_v[vi]) scores[vi] += 2;
            int64_t bsc = -1, bimp = -1;
            for (int vi = 0; vi < nv; ++vi) {
                if (!active_v[vi]) continue;
                if (scores[vi] > bsc || (scores[vi] == bsc && var_imp[vi] > bimp)) {
                    bsc = scores[vi]; bimp = var_imp[vi]; best_v = vi;
                }
            }
        }

        uint8_t v_masks[512];
        int nm = 0;
        for (const auto& t : nxt_p)
            for (const auto& [vi, m] : t.cs) if (vi == best_v && nm < 512) v_masks[nm++] = m;
        for (const auto& t : nxt_m)
            for (const auto& [vi, m] : t.cs) if (vi == best_v && nm < 512) v_masks[nm++] = m;
        for (const auto& cl : act_r)
            for (const auto& [vi, m] : cl.lits) if (vi == best_v && nm < 512) v_masks[nm++] = m;

        uint8_t blocks[5];
        int nb = partition_domain(dom[best_v], v_masks, nm, blocks);
        bool all_closed = true;
        for (int bi = 0; bi < nb; ++bi) {
            int rep_g = highest_bit_val(blocks[bi]);
            std::array<uint8_t, 128> dom2 = dom;
            dom2[best_v] = (uint8_t)(1u << (rep_g - 5));
            bool sub_closed = dfs(dom2, cur_base, nxt_p, nxt_m, act_r);
            if (!sub_closed) {
                all_closed = false;
                if (capped || (int)wits.size() >= max_wits) return false;
            }
        }
        return all_closed;
    }
};

// Exact max_agg_bb for cp5 (no clauses, pure maximization with exact 1-var UB + independent elim)
struct MaxAggSolver {
    int nv;
    int64_t best_val;

    void dfs(std::array<uint8_t, 128> dom, int64_t cur,
             const std::vector<Term>& ap, const std::vector<Term>& am) {
        std::vector<Term> np, nm;
        np.reserve(ap.size()); nm.reserve(am.size());
        int64_t mprem = 0;
        int64_t u_val[128][5];
        uint8_t has_u[128] = {0}, cpl[128] = {0};
        for (const auto& t : ap) {
            bool ok = true;
            std::vector<std::pair<int, uint8_t>> unf;
            for (const auto& [vi, m] : t.cs) {
                uint8_t dm = dom[vi];
                if ((dm & m) == 0) { ok = false; break; }
                if ((dm & (uint8_t)(~m)) != 0) unf.push_back({vi, m});
            }
            if (!ok) continue;
            if (unf.empty()) cur += t.w;
            else {
                if (unf.size() == 1) {
                    int vi = unf[0].first; uint8_t m = unf[0].second;
                    if (!has_u[vi]) { has_u[vi] = 1; u_val[vi][0] = u_val[vi][1] = u_val[vi][2] = u_val[vi][3] = u_val[vi][4] = 0; }
                    for (int b = 0; b < 5; ++b) if (m & (1u << b)) u_val[vi][b] += t.w;
                } else {
                    mprem += t.w;
                    for (const auto& [vi, _] : unf) cpl[vi] = 1;
                }
                np.push_back({t.w, std::move(unf)});
            }
        }
        for (const auto& t : am) {
            bool ok = true;
            std::vector<std::pair<int, uint8_t>> unf;
            for (const auto& [vi, m] : t.cs) {
                uint8_t dm = dom[vi];
                if ((dm & m) == 0) { ok = false; break; }
                if ((dm & (uint8_t)(~m)) != 0) unf.push_back({vi, m});
            }
            if (!ok) continue;
            if (unf.empty()) cur -= t.w;
            else {
                if (unf.size() == 1) {
                    int vi = unf[0].first; uint8_t m = unf[0].second;
                    if (!has_u[vi]) { has_u[vi] = 1; u_val[vi][0] = u_val[vi][1] = u_val[vi][2] = u_val[vi][3] = u_val[vi][4] = 0; }
                    for (int b = 0; b < 5; ++b) if (m & (1u << b)) u_val[vi][b] -= t.w;
                } else {
                    for (const auto& [vi, _] : unf) cpl[vi] = 1;
                }
                nm.push_back({t.w, std::move(unf)});
            }
        }
        int64_t u_ub = 0;
        uint8_t elim[128] = {0};
        bool any_e = false;
        for (int vi = 0; vi < nv; ++vi) {
            if (!has_u[vi]) continue;
            int64_t bu = -(1LL << 60); int bb = -1;
            for (int b = 4; b >= 0; --b) if (dom[vi] & (1u << b)) {
                if (u_val[vi][b] > bu) { bu = u_val[vi][b]; bb = b; }
            }
            if (!cpl[vi]) { cur += bu; dom[vi] = (uint8_t)(1u << bb); elim[vi] = 1; any_e = true; }
            else u_ub += bu;
        }
        if (cur + u_ub + mprem <= best_val) return;
        if (any_e) {
            size_t wp = 0;
            for (size_t k = 0; k < np.size(); ++k) if (!(np[k].cs.size() == 1 && elim[np[k].cs[0].first])) { if (wp != k) np[wp] = std::move(np[k]); wp++; }
            np.resize(wp);
            size_t wm = 0;
            for (size_t k = 0; k < nm.size(); ++k) if (!(nm[k].cs.size() == 1 && elim[nm[k].cs[0].first])) { if (wm != k) nm[wm] = std::move(nm[k]); wm++; }
            nm.resize(wm);
        }
        if (np.empty() && nm.empty()) { best_val = cur; return; }
        int64_t sc[128] = {0};
        uint8_t act[128] = {0};
        for (const auto& t : np) for (const auto& [vi, _] : t.cs) { sc[vi] += t.w * 4 + 1; act[vi] = 1; }
        for (const auto& t : nm) for (const auto& [vi, _] : t.cs) { sc[vi] += t.w * 4 + 1; act[vi] = 1; }
        int bv = -1; int64_t bsc = -1;
        for (int vi = 0; vi < nv; ++vi) if (act[vi] && sc[vi] > bsc) { bsc = sc[vi]; bv = vi; }
        uint8_t vm[512]; int nm_ = 0;
        for (const auto& t : np) for (const auto& [vi, m] : t.cs) if (vi == bv && nm_ < 512) vm[nm_++] = m;
        for (const auto& t : nm) for (const auto& [vi, m] : t.cs) if (vi == bv && nm_ < 512) vm[nm_++] = m;
        uint8_t blks[5];
        int nb = partition_domain(dom[bv], vm, nm_, blks);
        for (int bi = 0; bi < nb; ++bi) {
            int rg = highest_bit_val(blks[bi]);
            std::array<uint8_t, 128> d2 = dom;
            d2[bv] = (uint8_t)(1u << (rg - 5));
            dfs(d2, cur, np, nm);
        }
    }
};

struct WordTask {
    int wid;
    int d;
    std::array<int, 16> link;
    int64_t q_shift;
};

static int run_cp5(const std::string& rules_path, int64_t scale) {
    load_rules(rules_path);
    int64_t max_5g = 0;
    std::vector<std::pair<std::array<int, 5>, int64_t>> entries;
    entries.reserve(3125);
    std::vector<std::pair<int, uint8_t>> conds;

    for (int a = 0; a < 5; ++a)
    for (int b = 0; b < 5; ++b)
    for (int c = 0; c < 5; ++c)
    for (int dd = 0; dd < 5; ++dd)
    for (int e = 0; e < 5; ++e) {
        int64_t mx = 0;
        if (c < 4) {
            std::array<int, 16> lk10{};
            lk10[0] = a + 5; lk10[1] = b + 5; lk10[2] = c + 5; lk10[3] = dd + 5; lk10[4] = e + 5;
            for (int k = 5; k < 10; ++k) lk10[k] = 5;
            SymFitter fit; fit.init(10, lk10);
            std::map<std::vector<std::pair<int, uint8_t>>, int64_t> agg;
            int64_t b10 = 0;
            for (const auto& rl : RULES_BY_NU[c + 5]) {
                if (fit.fit_rule(false, 2, rl, conds)) {
                    if (conds.empty()) b10 += rl.w;
                    else agg[conds] += rl.w;
                }
            }
            if (agg.empty()) {
                mx = std::max<int64_t>(0, b10);
            } else {
                std::vector<int> vs;
                for (const auto& [cs, w] : agg) {
                    if (w == 0) continue;
                    for (const auto& [vc, _] : cs) vs.push_back(vc);
                }
                std::sort(vs.begin(), vs.end());
                vs.erase(std::unique(vs.begin(), vs.end()), vs.end());
                std::unordered_map<int, int> v2i;
                for (size_t i = 0; i < vs.size(); ++i) v2i[vs[i]] = (int)i;
                std::vector<Term> ap, am;
                for (const auto& [cs, w] : agg) {
                    if (w == 0) continue;
                    Term t; t.w = std::abs(w);
                    for (const auto& [vc, m] : cs) t.cs.push_back({v2i[vc], m});
                    if (w > 0) ap.push_back(std::move(t));
                    else am.push_back(std::move(t));
                }
                MaxAggSolver ms;
                ms.nv = (int)vs.size();
                assert(ms.nv <= 128);
                ms.best_val = -(1LL << 60);
                std::array<uint8_t, 128> dom; dom.fill(31);
                ms.dfs(dom, b10, ap, am);
                mx = std::max<int64_t>(0, ms.best_val);
            }
        }
        if (mx > max_5g) max_5g = mx;
        entries.push_back({{a, b, c, dd, e}, mx});
    }
    std::cout << "MAX_5G " << max_5g << " " << scale << "\n";
    for (const auto& [g5, val] : entries) {
        std::cout << "C " << g5[0] << " " << g5[1] << " " << g5[2] << " " << g5[3] << " " << g5[4] << " " << val << "\n";
    }
    return 0;
}

static int run_eval(const std::string& bank_path, const std::string& rules_path,
                    const std::string& words_path, int64_t scale,
                    int n_threads, int max_wits, bool dump_hyperedges,
                    const std::string& seam_path) {
    load_bank(bank_path);
    build_anchor_index();
    load_rules(rules_path);
    if (!seam_path.empty()) load_seam(seam_path);

    std::vector<WordTask> tasks;
    {
        std::ifstream in(words_path);
        if (!in) { std::cerr << "Failed to open words: " << words_path << "\n"; return 1; }
        std::string line;
        while (std::getline(in, line)) {
            if (line.empty()) continue;
            std::istringstream iss(line);
            WordTask wt{};
            if (!(iss >> wt.wid >> wt.d)) continue;
            for (int i = 0; i < wt.d; ++i) iss >> wt.link[i];
            iss >> wt.q_shift;
            tasks.push_back(wt);
        }
    }

    int N = (int)tasks.size();
    std::vector<std::string> out_buf(N);
    std::atomic<int> next_idx{0};
    std::atomic<int> open_words{0};
    std::atomic<int> open_wits{0};

    auto worker = [&]() {
        std::vector<std::pair<int, uint8_t>> conds;
        std::vector<MatchedClause> clauses;
        std::vector<int> uncond_cids;

        while (true) {
            int idx = next_idx.fetch_add(1);
            if (idx >= N) break;
            const auto& wt = tasks[idx];
            int d = wt.d;
            SymFitter fit;
            fit.init(d, wt.link);

            std::map<std::vector<std::pair<int, uint8_t>>, int64_t> agg;
            int64_t cshift = wt.q_shift;

            if (d <= 8) {
                for (int i = 0; i < d; ++i) {
                    for (const auto& rl : RULES_BY_NU[d]) {
                        if (fit.fit_rule(true, i, rl, conds)) {
                            if (conds.empty()) cshift -= rl.w;
                            else agg[conds] -= rl.w;
                        }
                    }
                }
            }
            for (int i = 0; i < d; ++i) {
                int L = wt.link[i];
                if (L <= 8) {
                    for (const auto& rl : RULES_BY_NU[L]) {
                        if (fit.fit_rule(false, i, rl, conds)) {
                            if (conds.empty()) cshift += rl.w;
                            else agg[conds] += rl.w;
                        }
                    }
                }
            }

            // Exact 2-ring conditional I_cond(i) seam terms for B-words (d in {5,6,7}, lmax >= 8)!
            if (HAS_SEAM && d >= 5 && d <= 7) {
                int lmax = 0;
                for (int i = 0; i < d; ++i) if (wt.link[i] > lmax) lmax = wt.link[i];
                if (lmax >= 8) {
                    bool is_ic[8] = {false};
                    std::vector<std::pair<int, uint8_t>> cs_ic[8];
                    for (int i = 0; i < d; ++i) {
                        if (wt.link[(i + d - 1) % d] <= 7 && wt.link[i] <= 7 && wt.link[(i + 1) % d] <= 7) {
                            is_ic[i] = true;
                            auto& cs = cs_ic[i];
                            cs.push_back({100 + (i + d - 1) % d, 0x07});
                            cs.push_back({100 + i, 0x07});
                            if (wt.link[i] == 6) {
                                cs.push_back({200 + 3 * i, 0x07});
                            } else if (wt.link[i] == 7) {
                                cs.push_back({200 + 3 * i, 0x07});
                                cs.push_back({200 + 3 * i + 1, 0x07});
                            }
                            std::sort(cs.begin(), cs.end());
                        }
                    }
                    // 1. Edge seam terms beta_E[edge5_key] * I_cond(i)
                    for (int i = 0; i < d; ++i) {
                        if (!is_ic[i]) continue;
                        auto ek = make_edge5_key(d, wt.link, i);
                        auto it = SEAM_BE.find(ek);
                        assert(it != SEAM_BE.end());
                        if (it->second != 0) agg[cs_ic[i]] += it->second;
                    }
                    // 2. Face seam terms beta_F (exact polynomial identity!) + tau_55q8
                    for (int i = 0; i < d; ++i) {
                        int j = (i + 1) % d;
                        if (!is_ic[i] && !is_ic[j]) continue;
                        if (is_ic[i]) {
                            int64_t bf = lookup_bf(wt.link[i], d, wt.link[j]);
                            if (bf != 0) {
                                int s2 = share_2x(d, wt.link[j]);
                                int64_t w1 = (bf / 2) * s2;
                                int64_t w2 = (bf / 2) * (2 - s2);
                                if (w1 != 0) agg[cs_ic[i]] += w1;
                                if (is_ic[j] && w2 != 0) agg[union_conds(cs_ic[i], cs_ic[j])] += w2;
                            }
                            if (d == 5 && wt.link[j] == 5 && wt.link[(2 * j - i + 5) % 5] >= 8) {
                                int64_t tw = SEAM_TAU[wt.link[i] - 5];
                                if (tw != 0) agg[cs_ic[i]] += tw;
                            }
                        }
                        if (is_ic[j]) {
                            int64_t bf = lookup_bf(wt.link[j], d, wt.link[i]);
                            if (bf != 0) {
                                int s2 = share_2x(d, wt.link[i]);
                                int64_t w1 = (bf / 2) * s2;
                                int64_t w2 = (bf / 2) * (2 - s2);
                                if (w1 != 0) agg[cs_ic[j]] += w1;
                                if (is_ic[i] && w2 != 0) agg[union_conds(cs_ic[i], cs_ic[j])] += w2;
                            }
                            if (d == 5 && wt.link[i] == 5 && wt.link[(2 * i - j + 5) % 5] >= 8) {
                                int64_t tw = SEAM_TAU[wt.link[j] - 5];
                                if (tw != 0) agg[cs_ic[j]] += tw;
                            }
                        }
                    }
                }
            }

            int64_t base = scale * (6 - d) + cshift;
            int64_t pos_sum = 0;
            for (const auto& [_, w] : agg) if (w > 0) pos_sum += w;
            if (base + pos_sum <= 0) continue;  // Trivially closed without any config!

            // Build variable index
            std::vector<int> vars_list;
            uint8_t var_ok[400] = {0};
            for (const auto& [cs, w] : agg) {
                if (w == 0) continue;
                for (const auto& [vc, _] : cs) {
                    vars_list.push_back(vc);
                    if (vc >= 0 && vc < 400) var_ok[vc] = 1;
                }
            }
            std::sort(vars_list.begin(), vars_list.end());
            vars_list.erase(std::unique(vars_list.begin(), vars_list.end()), vars_list.end());
            int nv = (int)vars_list.size();
            assert(nv <= 128);
            std::unordered_map<int, int> v2i;
            for (int i = 0; i < nv; ++i) v2i[vars_list[i]] = i;

            std::vector<Term> pl_c, ml_c;
            for (const auto& [cs, w] : agg) {
                if (w == 0) continue;
                Term t; t.w = std::abs(w);
                for (const auto& [vc, m] : cs) t.cs.push_back({v2i[vc], m});
                if (w > 0) pl_c.push_back(std::move(t));
                else ml_c.push_back(std::move(t));
            }

            // Stage 0: Pure-discharging check (ZERO configs, node_cap=200)!
            // With exact 1-var grouped UB + independent-var elimination, ~90% of closed high-d words close at node 1!
            {
                BnBSolver s0;
                s0.nv = nv;
                s0.vars_list = vars_list;
                s0.var_imp.assign(nv, 0);
                for (const auto& t : pl_c) for (const auto& [vi, _] : t.cs) s0.var_imp[vi] += t.w * 2;
                for (const auto& t : ml_c) for (const auto& [vi, _] : t.cs) s0.var_imp[vi] += t.w * 2;
                s0.node_cap = 200;
                s0.max_wits = 1;
                s0.nodes = 0;
                s0.capped = false;
                s0.track_used_clauses = false;
                std::array<uint8_t, 128> dom0; dom0.fill(31);
                std::vector<Clause> empty_cl;
                if (s0.dfs(dom0, base, pl_c, ml_c, empty_cl)) continue;
            }

            auto run_bnb = [&](bool use_249, int64_t ncap, bool collect_cids, std::ostringstream& oss) -> bool {
                bool found_uncond = false;
                match_word_clauses(d, wt.link, var_ok, use_249, collect_cids, clauses, found_uncond, uncond_cids);
                if (found_uncond) {
                    if (collect_cids && !uncond_cids.empty()) {
                        oss << "H " << wt.wid << " " << uncond_cids.size();
                        for (int cid : uncond_cids) oss << " " << cid;
                        oss << "\n";
                    }
                    return true;
                }
                std::vector<Clause> rq_c;
                rq_c.reserve(clauses.size());
                for (size_t ci = 0; ci < clauses.size(); ++ci) {
                    Clause cl;
                    cl.orig_idx = (int)ci;
                    for (const auto& [vc, g] : clauses[ci].reqs) cl.lits.push_back({v2i[vc], (uint8_t)(1u << (g - 5))});
                    rq_c.push_back(std::move(cl));
                }

                BnBSolver solver;
                solver.nv = nv;
                solver.vars_list = vars_list;
                solver.var_imp.assign(nv, 0);
                for (const auto& t : pl_c) for (const auto& [vi, _] : t.cs) solver.var_imp[vi] += t.w * 2;
                for (const auto& t : ml_c) for (const auto& [vi, _] : t.cs) solver.var_imp[vi] += t.w * 2;
                for (const auto& cl : rq_c) for (const auto& [vi, _] : cl.lits) solver.var_imp[vi] += 3;
                solver.node_cap = ncap;
                solver.max_wits = (ncap > 0) ? 1 : max_wits;
                solver.nodes = 0;
                solver.capped = false;
                solver.track_used_clauses = collect_cids;
                solver.clause_used.assign(clauses.size(), 0);

                std::array<uint8_t, 128> dom; dom.fill(31);
                bool closed = solver.dfs(dom, base, pl_c, ml_c, rq_c);
                if (closed) {
                    if (collect_cids) {
                        for (size_t ci = 0; ci < clauses.size(); ++ci) {
                            if (solver.clause_used[ci] && !clauses[ci].cids.empty()) {
                                oss << "H " << wt.wid << " " << clauses[ci].cids.size();
                                for (int cid : clauses[ci].cids) oss << " " << cid;
                                oss << "\n";
                            }
                        }
                    }
                    return true;
                }
                if (ncap == 0) {
                    open_words.fetch_add(1);
                    open_wits.fetch_add((int)solver.wits.size());
                    for (const auto& w : solver.wits) {
                        oss << "O " << wt.wid << " " << w.q_val << " " << w.sh.size();
                        for (const auto& [vc, g] : w.sh) oss << " " << vc << " " << g;
                        oss << "\n";
                    }
                }
                return false;
            };

            std::ostringstream oss;
            if (!dump_hyperedges) {
                // Fast Stage 1 (RSST 249, node_cap=2000) -> fallback to UNLIMITED Stage 2 (FULL bank, node_cap=0)!
                if (!run_bnb(true, 2000, false, oss)) {
                    run_bnb(false, 0, false, oss);
                }
            } else {
                // Full bank with exact hyperedge tracking (node_cap = 0, ZERO truncation!)
                run_bnb(false, 0, true, oss);
            }
            out_buf[idx] = oss.str();
        }
    };

    int nt = std::max(1, std::min(14, n_threads));
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 16 * 1024 * 1024);
    std::vector<pthread_t> ths(nt);
    auto trampoline = [](void* arg) -> void* {
        (*static_cast<decltype(worker)*>(arg))();
        return nullptr;
    };
    for (int t = 0; t < nt; ++t) {
        int rc = pthread_create(&ths[t], &attr, trampoline, &worker);
        assert(rc == 0);
    }
    for (int t = 0; t < nt; ++t) pthread_join(ths[t], nullptr);
    pthread_attr_destroy(&attr);

    for (const auto& s : out_buf) if (!s.empty()) std::cout << s;
    std::cout << "SUMMARY total=" << N << " open_words=" << open_words.load()
              << " open_wits=" << open_wits.load() << "\n";
    return 0;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 2) {
        std::cerr << "Usage: fast_hb_bnb eval <bank> <rules> <words> <scale> <threads> <max_wits> [dump_hyperedges]\n"
                  << "       fast_hb_bnb cp5  <rules> <scale>\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "cp5") {
        if (argc < 4) return 1;
        return run_cp5(argv[2], std::stoll(argv[3]));
    } else if (mode == "eval") {
        if (argc < 8) return 1;
        bool dump_h = (argc >= 9) ? (std::atoi(argv[8]) != 0) : false;
        std::string seam_p = (argc >= 10) ? std::string(argv[9]) : std::string("");
        return run_eval(argv[2], argv[3], argv[4], std::stoll(argv[5]),
                        std::atoi(argv[6]), std::atoi(argv[7]), dump_h, seam_p);
    }
    std::cerr << "Unknown mode: " << mode << "\n";
    return 1;
}
