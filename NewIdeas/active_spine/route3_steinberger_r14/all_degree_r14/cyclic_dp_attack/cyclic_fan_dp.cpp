// Exact C++17 Cyclic 2-Ring Fan Junction-Tree DP Separator & Extended-Formulation Exporter
// for Steinberger All-Degree (d = 5..inf) r <= 14 Contraction-Free (0-C) Unavoidability.
//
// Zero floating-point arithmetic in evaluation (`int64_t` weights + `uint8_t` 5-bit masks).
// 1-for-1 semantics with `fast_hb_bnb.cpp` (`B2Host`, `match_word_clauses`, `SymFitter`, exact seam).
//
// Modes:
//   ./cyclic_fan_dp audit  <bank> <rules> <words> <scale> <max_clause_w> [seam]
//   ./cyclic_fan_dp export <bank> <basis_rules> <words> <scale> <max_clause_w> <max_bag_states> <out_ef.txt> [seam_keys]
//
// Notice: In `export` mode, `basis_rules` includes an explicit `schema_id` per rule so each valid
// bag state outputs its exact sparse linear expression in schema variables + seam edge/face/tau terms!

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

// ============================================================================
// 1. Exact B2Host & Pure-D Config Embedding Matcher (identical to fast_hb_bnb.cpp)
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
    int cid_idx;
    int cfg_id;
    int a0;
    int sh0;
    int sigma;
    int req_d;
    std::vector<std::pair<int, int>> extra;
};

static std::vector<Config> CFGS;
static std::array<std::vector<Anchor>, 100> BUCKETS_FULL;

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
                        BUCKETS_FULL[bkt_idx(Lp, gb, Ln)].push_back({ci, cfg.id, b0, sh_b, sigma, d0, spoke_reqs});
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
                        BUCKETS_FULL[bkt_idx(Lp, g0, Ln)].push_back({ci, cfg.id, a0, sh0, sigma, 0, extra_b});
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

static void match_word_clauses(int d, const std::array<int, 16>& link,
                               const uint8_t var_ok[400],
                               std::vector<std::vector<std::pair<int, int>>>& out_clauses,
                               bool& found_uncond) {
    out_clauses.clear();
    found_uncond = false;
    B2Host host;
    host.init(d, link);
    int phi[32], shifts[32], que[32];
    int rfa[16], rfb[16];
    std::vector<std::pair<int, int>> reqs;
    reqs.reserve(16);

    for (int i = 0; i < d; ++i) {
        if (found_uncond) break;
        int Lc = link[i];
        if (Lc > 8) continue;
        int Lp = link[(i + d - 1) % d];
        int Ln = link[(i + 1) % d];
        int hv0 = 1 + i;
        const auto& bkt = BUCKETS_FULL[bkt_idx(Lp, Lc, Ln)];

        for (const auto& anc : bkt) {
            if (found_uncond) break;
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

            if (reqs.empty()) { found_uncond = true; break; }
            bool subsumed = false;
            for (const auto& ex_c : out_clauses) {
                if (is_subset_sorted(ex_c, reqs)) { subsumed = true; break; }
            }
            if (subsumed) continue;
            size_t wpos = 0;
            for (size_t k = 0; k < out_clauses.size(); ++k) {
                if (!is_subset_sorted(reqs, out_clauses[k])) {
                    if (wpos != k) out_clauses[wpos] = std::move(out_clauses[k]);
                    wpos++;
                }
            }
            out_clauses.resize(wpos);
            out_clauses.push_back(reqs);
        }
    }
}

// ============================================================================
// 2. Rules, Seam, & SymFitter (identical to fast_hb_bnb.cpp)
// ============================================================================

struct RuleSlot {
    int sp_lo, sp_hi;
    int hat_lo, hat_hi;
    int nf;
    std::array<std::pair<int, int>, 4> fans;
    bool any_fan_restricted;
};

struct Rule {
    int schema_id;  // -1 if plain rules.txt, >= 0 if basis_rules.txt
    int nU;
    int64_t w;
    std::array<RuleSlot, 8> su;
};

static std::array<std::vector<Rule>, 9> RULES_BY_NU;
static bool HAS_SEAM = false;
static int64_t SEAM_TAU[3] = {0, 0, 0};
static std::map<std::array<int, 6>, int64_t> SEAM_BE;
static std::map<std::array<int, 3>, int64_t> SEAM_BF;
static std::map<std::array<int, 6>, int> SEAM_BE_ID;
static std::map<std::array<int, 3>, int> SEAM_BF_ID;

static void load_seam(const std::string& path) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open seam: " << path << "\n"; std::exit(1); }
    HAS_SEAM = true;
    SEAM_BE.clear(); SEAM_BF.clear(); SEAM_BE_ID.clear(); SEAM_BF_ID.clear();
    in >> SEAM_TAU[0] >> SEAM_TAU[1] >> SEAM_TAU[2];
    int n_be = 0; in >> n_be;
    for (int i = 0; i < n_be; ++i) {
        std::array<int, 6> k{}; int64_t v = 0;
        in >> k[0] >> k[1] >> k[2] >> k[3] >> k[4] >> k[5] >> v;
        SEAM_BE[k] = v;
        SEAM_BE_ID[k] = i;
    }
    int n_bf = 0; in >> n_bf;
    for (int i = 0; i < n_bf; ++i) {
        std::array<int, 3> k{}; int64_t v = 0;
        in >> k[0] >> k[1] >> k[2] >> v;
        SEAM_BF[k] = v;
        SEAM_BF_ID[k] = i;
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

static inline int lookup_bf_id(int a, int b, int c) {
    if ((a == 5 || a == 6) && (b == 7 || c == 7)) return -1;
    if (b > c) std::swap(b, c);
    auto it = SEAM_BF_ID.find({a, b, c});
    return (it == SEAM_BF_ID.end()) ? -1 : it->second;
}

static inline int share_2x(int d, int w_deg) {
    if (d == w_deg) return 1;
    if (d == 7) return 0;
    if (w_deg == 7) return 2;
    return 1;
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

static void load_rules(const std::string& path, bool with_schema_id) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open rules: " << path << "\n"; std::exit(1); }
    int NR = 0; in >> NR;
    for (int r = 0; r < NR; ++r) {
        Rule rl{};
        rl.schema_id = -1;
        if (with_schema_id) in >> rl.schema_id;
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
        if ((with_schema_id || rl.w != 0) && rl.nU >= 5 && rl.nU <= 8) {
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
        d = d_; link = link_;
        r2_base[0] = 0;
        for (int u = 0; u < d; ++u) r2_base[u + 1] = r2_base[u] + npriv(link[u]) + 1;
    }

    inline std::pair<int, int> sym_spoke(bool is_out, int i, int sj) const {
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
        if (sj == 0) return (6 <= d && d <= 8 && fi < d - 5) ? std::make_pair(0, link[(i + 3 + fi) % d]) : std::make_pair(2, 0);
        if (sj == 1) {
            int Lm1 = link[im1];
            if (6 <= Lm1 && Lm1 <= 8 && fi < Lm1 - 5) return {1, (fi == 0) ? (100 + im2) : (200 + 3 * im1 + (fi - 1))};
            return {2, 0};
        }
        if (sj == L - 1) {
            int Lp1 = link[ip1];
            if (6 <= Lp1 && Lp1 <= 8 && fi < Lp1 - 5) return {1, (fi + 1 < Lp1 - 5) ? (200 + 3 * ip1 + (fi + 1)) : (100 + ip1)};
            return {2, 0};
        }
        if (sj == 2) {
            int mc = r2_base[i], mp = (mc + m_r2 - 1) % m_r2;
            return {1, (fi == 0) ? (300 + mp) : (400 + 3 * mc + (fi - 1))};
        }
        if (sj == L - 2) {
            int mc = r2_base[ip1];
            return {1, (fi + 1 < nf) ? (400 + 3 * mc + fi) : (300 + mc)};
        }
        int mc = r2_base[i] + (sj - 2);
        return {1, 400 + 3 * mc + fi};
    }

    bool fit_rule(bool is_out, int i, const Rule& rl, std::vector<std::pair<int, uint8_t>>& out_conds) const {
        if (is_out && !(5 <= d && d <= 8 && rl.nU == d)) return false;
        if (!is_out && !(link[i] <= 8 && rl.nU == link[i])) return false;

        int cv[16], clo[16], chi[16];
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
// 3. Exact Lossless Domain Partition + Weighted Min-Fill Junction Tree + Exact DP
// ============================================================================

static inline int highest_bit_val(uint8_t dm) {
    for (int b = 4; b >= 0; --b) if (dm & (1u << b)) return b + 5;
    return 5;
}

static inline int partition_domain(uint8_t dm, const std::vector<uint8_t>& masks, uint8_t out_blocks[5]) {
    out_blocks[0] = dm;
    int nb = 1;
    for (uint8_t m : masks) {
        if (nb >= 5) break;
        int n2 = 0;
        uint8_t nxt[5];
        for (int k = 0; k < nb; ++k) {
            uint8_t blk = out_blocks[k];
            uint8_t b1 = blk & m;
            uint8_t b0 = blk & (uint8_t)(~m);
            if (b1 && b0) { nxt[n2++] = b1; nxt[n2++] = b0; }
            else { nxt[n2++] = blk; }
        }
        nb = n2;
        for (int k = 0; k < nb; ++k) out_blocks[k] = nxt[k];
    }
    std::sort(out_blocks, out_blocks + nb, [](uint8_t a, uint8_t b) { return a > b; });
    return nb;
}

struct Bag {
    std::vector<int> vars;       // sorted variable indices
    int parent = -1;
    std::vector<int> children;
    std::vector<int> sep;        // vars \cap parent.vars (sorted)
    std::vector<int> sep_pos;    // positions of sep inside vars
    std::vector<std::vector<int>> child_sep_pos; // for each child, positions of child.sep inside this bag's vars

    // Valid local assignments (each entry is a packed tuple of block indices in 0..dom_sz[v]-1)
    std::vector<std::vector<uint8_t>> states;
    std::vector<int> state_sep_id;   // index into sep_states
    std::vector<std::vector<uint8_t>> sep_states;
    std::vector<int64_t> state_score;
    std::vector<std::vector<int>> state_child_sep_id; // [si][ci] -> child's sep_id
};

struct TermBundle {
    std::vector<std::pair<int, uint8_t>> cs;    // sorted (vi, mask)
    int64_t r_int = 0;                          // fixed rsst8 weight (scaled by SCALE)
    std::vector<std::pair<int, int>> w_terms;   // (schema_id, coeff)
    std::vector<std::pair<int, int>> be_terms;  // (be_id, coeff)
    std::vector<std::pair<int, int>> bf_terms;  // (bf_id, coeff_2x)
    std::vector<std::pair<int, int>> tau_terms; // (tau_id, coeff)

    bool empty() const {
        return r_int == 0 && w_terms.empty() && be_terms.empty() && bf_terms.empty() && tau_terms.empty();
    }
};

struct JTResult {
    bool built = false;
    bool uncond_dead = false;
    bool all_dead = false;
    int nv = 0;
    int n_clauses_all = 0;
    int n_clauses_used = 0;
    int n_clauses_lazy = 0;
    int treewidth = 0;
    int64_t max_bag_raw_prod = 0;
    int64_t total_bag_states = 0;
    int64_t total_sep_states = 0;
    int64_t opt_q = 0;
    std::vector<std::pair<int, int>> opt_shell;
    std::vector<Bag> bags;
    std::vector<int> vars_list;
    std::vector<std::vector<uint8_t>> dom_blocks;
    std::vector<std::vector<int>> bag_terms;
    std::vector<std::vector<std::pair<int, uint8_t>>> lazy_clauses;
};

static inline bool is_subset_vec(const std::vector<int>& sub, const std::vector<int>& sup) {
    size_t j = 0;
    for (int x : sub) {
        while (j < sup.size() && sup[j] < x) ++j;
        if (j == sup.size() || sup[j] != x) return false;
        ++j;
    }
    return true;
}

// Build exact weighted-min-fill junction tree for hypergraph (terms + clauses with len <= max_clause_w or forced)
static JTResult build_and_solve_jt(
    int nv,
    const std::vector<int>& vars_list,
    int64_t base_q,
    const std::vector<TermBundle>& terms,
    const std::vector<std::vector<std::pair<int, uint8_t>>>& clauses_all,
    const std::vector<std::vector<std::pair<int, uint8_t>>>& forced_clauses_in,
    int max_clause_w,
    int64_t max_bag_prod_limit,
    bool solve_dp) {

    JTResult res;
    res.nv = nv;
    res.vars_list = vars_list;
    res.n_clauses_all = (int)clauses_all.size();

    // 1. Unit propagation on length-1 clauses first!
    // Tag each clause with `is_forced` so forced wide clauses remain forced after unit-prop shrinking!
    std::vector<uint8_t> dom(nv, 31);
    std::vector<std::pair<std::vector<std::pair<int, uint8_t>>, bool>> clauses;
    {
        std::vector<std::pair<std::vector<std::pair<int, uint8_t>>, bool>> cur;
        cur.reserve(clauses_all.size() + forced_clauses_in.size());
        for (const auto& cl : clauses_all) cur.push_back({cl, false});
        for (const auto& cl : forced_clauses_in) cur.push_back({cl, true});
        while (true) {
            bool changed = false;
            std::vector<std::pair<std::vector<std::pair<int, uint8_t>>, bool>> nxt;
            for (const auto& [cl, is_f] : cur) {
                bool falsified = false;
                std::vector<std::pair<int, uint8_t>> unf;
                for (auto [vi, bit] : cl) {
                    if ((dom[vi] & bit) == 0) { falsified = true; break; }
                    if (dom[vi] != bit) unf.push_back({vi, bit});
                }
                if (falsified) continue;
                if (unf.empty()) { res.all_dead = true; res.built = true; return res; }
                if (unf.size() == 1) {
                    dom[unf[0].first] &= (uint8_t)(~unf[0].second);
                    if (dom[unf[0].first] == 0) { res.all_dead = true; res.built = true; return res; }
                    changed = true;
                    continue;
                }
                nxt.push_back({std::move(unf), is_f});
            }
            cur.swap(nxt);
            if (!changed) { clauses.swap(cur); break; }
        }
    }

    // Separate active clauses (len <= max_clause_w or forced) vs lazy clauses
    std::vector<std::vector<std::pair<int, uint8_t>>> used_clauses;
    std::vector<std::vector<std::pair<int, uint8_t>>> lazy_clauses;
    for (auto& [cl, is_f] : clauses) {
        if (is_f || (int)cl.size() <= max_clause_w) used_clauses.push_back(std::move(cl));
        else { lazy_clauses.push_back(std::move(cl)); res.n_clauses_lazy++; }
    }
    // Deduplicate used_clauses
    std::sort(used_clauses.begin(), used_clauses.end());
    used_clauses.erase(std::unique(used_clauses.begin(), used_clauses.end()), used_clauses.end());
    res.n_clauses_used = (int)used_clauses.size();
    res.lazy_clauses = std::move(lazy_clauses);

    // 2. Lossless domain partition per variable
    std::vector<std::vector<uint8_t>> masks(nv);
    for (const auto& tb : terms) {
        if (tb.empty()) continue;
        for (auto [vi, m] : tb.cs) masks[vi].push_back(m);
    }
    for (const auto& cl : used_clauses) {
        for (auto [vi, bit] : cl) masks[vi].push_back(bit);
    }
    res.dom_blocks.resize(nv);
    std::vector<int> dsz(nv);
    for (int vi = 0; vi < nv; ++vi) {
        uint8_t blks[5];
        int nb = partition_domain(dom[vi], masks[vi], blks);
        res.dom_blocks[vi].assign(blks, blks + nb);
        dsz[vi] = nb;
    }

    if (nv == 0) {
        res.built = true;
        res.opt_q = base_q;
        return res;
    }

    // 3. Build primal adjacency graph on 0..nv-1
    std::vector<uint64_t> adj(nv, 0);
    auto add_clique = [&](const std::vector<int>& vs) {
        for (size_t i = 0; i < vs.size(); ++i)
            for (size_t j = i + 1; j < vs.size(); ++j) {
                adj[vs[i]] |= (1ULL << vs[j]);
                adj[vs[j]] |= (1ULL << vs[i]);
            }
    };
    for (const auto& tb : terms) {
        if (tb.empty()) continue;
        std::vector<int> vs;
        for (auto [vi, _] : tb.cs) vs.push_back(vi);
        add_clique(vs);
    }
    for (const auto& cl : used_clauses) {
        std::vector<int> vs;
        for (auto [vi, _] : cl) vs.push_back(vi);
        add_clique(vs);
    }

    // 4. Weighted min-bag-product elimination ordering (exact clique tree!)
    std::vector<bool> alive(nv, true);
    std::vector<std::vector<int>> elim_bags;
    std::vector<int> elim_v;
    std::vector<int> elim_pos(nv, -1);

    for (int step = 0; step < nv; ++step) {
        int best_v = -1;
        double best_cost = 1e300;
        int best_fill = 1000000;
        for (int v = 0; v < nv; ++v) {
            if (!alive[v]) continue;
            uint64_t nb = adj[v];
            double prod = dsz[v];
            int fill = 0;
            int nbrs[64], nn = 0;
            for (int u = 0; u < nv; ++u) if (alive[u] && (nb & (1ULL << u))) { nbrs[nn++] = u; prod *= dsz[u]; }
            for (int a = 0; a < nn; ++a)
                for (int b = a + 1; b < nn; ++b)
                    if (!(adj[nbrs[a]] & (1ULL << nbrs[b]))) fill++;
            // Primary key: product of domain sizes in bag (controls exact LP/DP size!), tiebreak by fill
            if (prod < best_cost * 0.999999 || (prod <= best_cost * 1.000001 && fill < best_fill)) {
                best_cost = prod; best_fill = fill; best_v = v;
            }
        }
        std::vector<int> bag;
        bag.push_back(best_v);
        int nbrs[64], nn = 0;
        for (int u = 0; u < nv; ++u) if (alive[u] && (adj[best_v] & (1ULL << u))) { nbrs[nn++] = u; bag.push_back(u); }
        std::sort(bag.begin(), bag.end());
        elim_bags.push_back(bag);
        elim_v.push_back(best_v);
        elim_pos[best_v] = step;
        alive[best_v] = false;
        for (int a = 0; a < nn; ++a)
            for (int b = a + 1; b < nn; ++b) {
                adj[nbrs[a]] |= (1ULL << nbrs[b]);
                adj[nbrs[b]] |= (1ULL << nbrs[a]);
            }
    }

    // Build initial clique tree (parent of bag s is earliest bag t > s containing some vertex of bag_s \ {elim_v[s]})
    int B = (int)elim_bags.size();
    std::vector<int> par(B, -1);
    for (int s = 0; s < B; ++s) {
        int min_p = B;
        for (int u : elim_bags[s]) {
            if (u == elim_v[s]) continue;
            if (elim_pos[u] < min_p) min_p = elim_pos[u];
        }
        if (min_p < B) par[s] = min_p;
    }
    // Connect disconnected components to a single root (last bag B-1)
    for (int s = 0; s < B - 1; ++s) {
        if (par[s] == -1) par[s] = B - 1;
    }

    // Compress non-maximal bags (if bag s is subset of par[s], merge s into par[s])
    std::vector<bool> keep(B, true);
    for (int s = 0; s < B - 1; ++s) {
        if (par[s] >= 0 && is_subset_vec(elim_bags[s], elim_bags[par[s]])) {
            keep[s] = false;
            for (int c = 0; c < B; ++c) if (par[c] == s) par[c] = par[s];
        }
    }
    std::vector<int> old2new(B, -1);
    std::vector<Bag> bags;
    for (int s = 0; s < B; ++s) {
        if (!keep[s]) continue;
        old2new[s] = (int)bags.size();
        Bag bg;
        bg.vars = elim_bags[s];
        bags.push_back(std::move(bg));
    }
    int NB = (int)bags.size();
    for (int s = 0; s < B; ++s) {
        if (!keep[s]) continue;
        int u = old2new[s];
        int p = (par[s] >= 0) ? old2new[par[s]] : -1;
        bags[u].parent = p;
        if (p >= 0) bags[p].children.push_back(u);
    }

    // Compute treewidth, raw products, and separators
    for (int u = 0; u < NB; ++u) {
        int tw = (int)bags[u].vars.size() - 1;
        if (tw > res.treewidth) res.treewidth = tw;
        int64_t pr = 1;
        for (int v : bags[u].vars) {
            pr = (pr > 1000000000LL) ? 1000000000LL : pr * dsz[v];
        }
        if (pr > res.max_bag_raw_prod) res.max_bag_raw_prod = pr;

        if (bags[u].parent >= 0) {
            const auto& pv = bags[bags[u].parent].vars;
            for (size_t i = 0; i < bags[u].vars.size(); ++i) {
                int v = bags[u].vars[i];
                if (std::binary_search(pv.begin(), pv.end(), v)) {
                    bags[u].sep.push_back(v);
                    bags[u].sep_pos.push_back((int)i);
                }
            }
        }
    }
    for (int u = 0; u < NB; ++u) {
        bags[u].child_sep_pos.resize(bags[u].children.size());
        for (size_t ci = 0; ci < bags[u].children.size(); ++ci) {
            int c = bags[u].children[ci];
            for (int sv : bags[c].sep) {
                auto it = std::lower_bound(bags[u].vars.begin(), bags[u].vars.end(), sv);
                assert(it != bags[u].vars.end() && *it == sv);
                bags[u].child_sep_pos[ci].push_back((int)(it - bags[u].vars.begin()));
            }
        }
    }

    if (max_bag_prod_limit > 0 && res.max_bag_raw_prod > max_bag_prod_limit) {
        res.built = false;
        return res;
    }

    // 5. Assign clauses and terms to bags
    std::vector<std::vector<int>> bag_clauses(NB);
    for (size_t ci = 0; ci < used_clauses.size(); ++ci) {
        std::vector<int> cv;
        for (auto [vi, _] : used_clauses[ci]) cv.push_back(vi);
        std::sort(cv.begin(), cv.end());
        int target = -1;
        for (int u = 0; u < NB; ++u) if (is_subset_vec(cv, bags[u].vars)) { target = u; break; }
        assert(target >= 0);
        bag_clauses[target].push_back((int)ci);
    }
    std::vector<std::vector<int>> bag_terms(NB);
    for (size_t ti = 0; ti < terms.size(); ++ti) {
        if (terms[ti].empty()) continue;
        std::vector<int> tv;
        for (auto [vi, _] : terms[ti].cs) tv.push_back(vi);
        std::sort(tv.begin(), tv.end());
        int target = -1;
        for (int u = 0; u < NB; ++u) if (is_subset_vec(tv, bags[u].vars)) { target = u; break; }
        assert(target >= 0);
        bag_terms[target].push_back((int)ti);
    }

    // 6. Enumerate valid (Pure-D-avoiding) local states per bag!
    for (int u = 0; u < NB; ++u) {
        auto& bg = bags[u];
        int k = (int)bg.vars.size();
        // Pre-compile local clauses in bag u
        struct LocCl { std::vector<std::pair<int, uint8_t>> lits; };
        std::vector<LocCl> lcls;
        for (int ci : bag_clauses[u]) {
            LocCl lc;
            for (auto [vi, bit] : used_clauses[ci]) {
                int pos = (int)(std::lower_bound(bg.vars.begin(), bg.vars.end(), vi) - bg.vars.begin());
                lc.lits.push_back({pos, bit});
            }
            lcls.push_back(std::move(lc));
        }
        // Pre-compile local terms in bag u
        struct LocTerm { int64_t w; std::vector<std::pair<int, uint8_t>> cs; };
        std::vector<LocTerm> lts;
        if (solve_dp) {
            for (int ti : bag_terms[u]) {
                LocTerm lt; lt.w = terms[ti].r_int;
                for (auto [vi, m] : terms[ti].cs) {
                    int pos = (int)(std::lower_bound(bg.vars.begin(), bg.vars.end(), vi) - bg.vars.begin());
                    lt.cs.push_back({pos, m});
                }
                lts.push_back(std::move(lt));
            }
        }

        std::vector<uint8_t> cur(k, 0);
        auto rec = [&](auto&& self, int pos) -> void {
            if (pos == k) {
                for (const auto& lc : lcls) {
                    bool hit = true;
                    for (auto [p, bit] : lc.lits) {
                        uint8_t bm = res.dom_blocks[bg.vars[p]][cur[p]];
                        if ((bm & bit) == 0) { hit = false; break; }
                    }
                    if (hit) return;  // killed by Pure-D clause!
                }
                bg.states.push_back(cur);
                if (solve_dp) {
                    int64_t sc = 0;
                    for (const auto& lt : lts) {
                        bool ok = true;
                        for (auto [p, m] : lt.cs) {
                            uint8_t bm = res.dom_blocks[bg.vars[p]][cur[p]];
                            if ((bm & m) == 0) { ok = false; break; }
                        }
                        if (ok) sc += lt.w;
                    }
                    bg.state_score.push_back(sc);
                }
                return;
            }
            int vi = bg.vars[pos];
            for (uint8_t bi = 0; bi < (uint8_t)dsz[vi]; ++bi) {
                cur[pos] = bi;
                self(self, pos + 1);
            }
        };
        rec(rec, 0);
        if (bg.states.empty()) { res.all_dead = true; res.built = true; return res; }
    }

    // 7. Exact arc-consistency pruning (bottom-up then top-down!)
    // Since bags are ordered 0..NB-1 with parent[u] > u (from elimination order!), 0..NB-1 IS post-order!
    // Verify parent[u] > u:
    for (int u = 0; u < NB; ++u) assert(bags[u].parent == -1 || bags[u].parent > u);

    auto build_sep_index = [&](int u) {
        auto& bg = bags[u];
        bg.sep_states.clear();
        bg.state_sep_id.resize(bg.states.size());
        std::map<std::vector<uint8_t>, int> smap;
        std::vector<uint8_t> key(bg.sep.size());
        for (size_t si = 0; si < bg.states.size(); ++si) {
            for (size_t j = 0; j < bg.sep_pos.size(); ++j) key[j] = bg.states[si][bg.sep_pos[j]];
            auto it = smap.find(key);
            if (it == smap.end()) {
                int id = (int)bg.sep_states.size();
                smap[key] = id;
                bg.sep_states.push_back(key);
                bg.state_sep_id[si] = id;
            } else {
                bg.state_sep_id[si] = it->second;
            }
        }
    };

    // Bottom-up pruning
    for (int u = 0; u < NB; ++u) {
        auto& bg = bags[u];
        if (!bg.children.empty()) {
            std::vector<std::map<std::vector<uint8_t>, int>> c_maps(bg.children.size());
            for (size_t ci = 0; ci < bg.children.size(); ++ci) {
                int c = bg.children[ci];
                for (size_t si = 0; si < bags[c].sep_states.size(); ++si)
                    c_maps[ci][bags[c].sep_states[si]] = (int)si;
            }
            std::vector<std::vector<uint8_t>> kept_st;
            std::vector<int64_t> kept_sc;
            for (size_t si = 0; si < bg.states.size(); ++si) {
                bool ok = true;
                for (size_t ci = 0; ci < bg.children.size(); ++ci) {
                    std::vector<uint8_t> key(bg.child_sep_pos[ci].size());
                    for (size_t j = 0; j < key.size(); ++j) key[j] = bg.states[si][bg.child_sep_pos[ci][j]];
                    if (c_maps[ci].find(key) == c_maps[ci].end()) { ok = false; break; }
                }
                if (ok) {
                    kept_st.push_back(std::move(bg.states[si]));
                    if (solve_dp) kept_sc.push_back(bg.state_score[si]);
                }
            }
            bg.states.swap(kept_st);
            if (solve_dp) bg.state_score.swap(kept_sc);
            if (bg.states.empty()) { res.all_dead = true; res.built = true; return res; }
        }
        build_sep_index(u);
    }
    // Top-down pruning
    for (int u = NB - 1; u >= 0; --u) {
        auto& bg = bags[u];
        for (size_t ci = 0; ci < bg.children.size(); ++ci) {
            int c = bg.children[ci];
            std::map<std::vector<uint8_t>, bool> allowed;
            for (const auto& st : bg.states) {
                std::vector<uint8_t> key(bg.child_sep_pos[ci].size());
                for (size_t j = 0; j < key.size(); ++j) key[j] = st[bg.child_sep_pos[ci][j]];
                allowed[key] = true;
            }
            auto& cbg = bags[c];
            std::vector<std::vector<uint8_t>> kept_st;
            std::vector<int64_t> kept_sc;
            for (size_t si = 0; si < cbg.states.size(); ++si) {
                if (allowed.find(cbg.sep_states[cbg.state_sep_id[si]]) != allowed.end()) {
                    kept_st.push_back(std::move(cbg.states[si]));
                    if (solve_dp) kept_sc.push_back(cbg.state_score[si]);
                }
            }
            cbg.states.swap(kept_st);
            if (solve_dp) cbg.state_score.swap(kept_sc);
            build_sep_index(c);
        }
    }

    // Compute exact child_sep_id for every surviving state in every bag!
    for (int u = 0; u < NB; ++u) {
        auto& bg = bags[u];
        bg.state_child_sep_id.assign(bg.states.size(), std::vector<int>(bg.children.size(), -1));
        for (size_t ci = 0; ci < bg.children.size(); ++ci) {
            int c = bg.children[ci];
            std::map<std::vector<uint8_t>, int> cmap;
            for (size_t sid = 0; sid < bags[c].sep_states.size(); ++sid)
                cmap[bags[c].sep_states[sid]] = (int)sid;
            std::vector<uint8_t> key(bg.child_sep_pos[ci].size());
            for (size_t si = 0; si < bg.states.size(); ++si) {
                for (size_t j = 0; j < key.size(); ++j) key[j] = bg.states[si][bg.child_sep_pos[ci][j]];
                bg.state_child_sep_id[si][ci] = cmap.at(key);
            }
        }
    }

    for (int u = 0; u < NB; ++u) {
        res.total_bag_states += (int64_t)bags[u].states.size();
        res.total_sep_states += (int64_t)bags[u].sep_states.size();
    }
    res.built = true;
    res.bag_terms = std::move(bag_terms);

    // 8. Exact Bottom-Up DP Maximizer + Top-Down Witness Reconstruction!
    if (solve_dp) {
        const int64_t NEG_INF = -(1LL << 60);
        std::vector<std::vector<int64_t>> M(NB);
        std::vector<std::vector<int>> arg_st(NB);

        for (int u = 0; u < NB; ++u) {
            auto& bg = bags[u];
            M[u].assign(bg.sep_states.size(), NEG_INF);
            arg_st[u].assign(bg.sep_states.size(), -1);
            for (size_t si = 0; si < bg.states.size(); ++si) {
                int64_t val = bg.state_score[si];
                for (size_t ci = 0; ci < bg.children.size(); ++ci) {
                    int c = bg.children[ci];
                    int csid = bg.state_child_sep_id[si][ci];
                    val += M[c][csid];
                }
                int sid = bg.state_sep_id[si];
                if (val > M[u][sid]) {
                    M[u][sid] = val;
                    arg_st[u][sid] = (int)si;
                }
            }
        }
        int root = NB - 1;
        assert(M[root].size() == 1);
        res.opt_q = base_q + M[root][0];

        // Reconstruct optimal assignment
        std::vector<int> chosen_block(nv, -1);
        std::vector<int> bag_chosen_sid(NB, -1);
        bag_chosen_sid[root] = 0;
        for (int u = NB - 1; u >= 0; --u) {
            int si = arg_st[u][bag_chosen_sid[u]];
            const auto& st = bags[u].states[si];
            for (size_t j = 0; j < bags[u].vars.size(); ++j) chosen_block[bags[u].vars[j]] = st[j];
            for (size_t ci = 0; ci < bags[u].children.size(); ++ci) {
                int c = bags[u].children[ci];
                bag_chosen_sid[c] = bags[u].state_child_sep_id[si][ci];
            }
        }
        for (int vi = 0; vi < nv; ++vi) {
            res.opt_shell.push_back({vars_list[vi], highest_bit_val(res.dom_blocks[vi][chosen_block[vi]])});
        }
    }

    res.bags = std::move(bags);
    return res;
}

struct WordTask {
    int wid;
    int d;
    std::array<int, 16> link;
    int64_t q_shift;
};

static std::vector<WordTask> load_words(const std::string& path) {
    std::vector<WordTask> tasks;
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open words: " << path << "\n"; std::exit(1); }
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
    return tasks;
}

static std::unordered_map<int, std::vector<std::vector<std::pair<int, int>>>> load_extra_clauses(const std::string& path) {
    std::unordered_map<int, std::vector<std::vector<std::pair<int, int>>>> out;
    if (path.empty()) return out;
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open extra_clauses: " << path << "\n"; std::exit(1); }
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        int wid = 0, k = 0;
        if (!(iss >> wid >> k)) continue;
        std::vector<std::pair<int, int>> cl;
        cl.reserve(k);
        for (int i = 0; i < k; ++i) {
            int vc = 0, g = 0;
            iss >> vc >> g;
            cl.push_back({vc, g});
        }
        std::sort(cl.begin(), cl.end());
        out[wid].push_back(std::move(cl));
    }
    return out;
}

static inline void add_sparse(std::vector<std::pair<int, int>>& vec, int id, int delta) {
    if (delta == 0) return;
    for (auto& kv : vec) {
        if (kv.first == id) { kv.second += delta; return; }
    }
    vec.push_back({id, delta});
}

static inline void compact_sparse(std::vector<std::pair<int, int>>& vec) {
    std::sort(vec.begin(), vec.end());
    size_t w = 0;
    for (size_t i = 0; i < vec.size(); ++i) {
        if (w > 0 && vec[w - 1].first == vec[i].first) vec[w - 1].second += vec[i].second;
        else vec[w++] = vec[i];
    }
    size_t w2 = 0;
    for (size_t i = 0; i < w; ++i) if (vec[i].second != 0) vec[w2++] = vec[i];
    vec.resize(w2);
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 7) {
        std::cerr << "Usage:\n"
                  << "  cyclic_fan_dp audit  <bank> <rules> <words> <scale> <max_clause_w> [seam]\n"
                  << "  cyclic_fan_dp export <bank> <basis_rules> <words> <scale> <max_clause_w> <max_bag_prod> <out_ef.txt> [seam_keys] [extra_clauses]\n";
        return 1;
    }
    std::string mode = argv[1];
    std::string bank_p = argv[2];
    std::string rules_p = argv[3];
    std::string words_p = argv[4];
    int64_t scale = std::stoll(argv[5]);
    int max_clause_w = std::atoi(argv[6]);

    bool is_export = (mode == "export");
    int64_t max_bag_prod = 200000;
    std::string out_ef_p, seam_p, extra_cl_p;
    if (is_export) {
        if (argc < 9) {
            std::cerr << "export mode requires <max_bag_prod> <out_ef.txt>\n";
            return 1;
        }
        max_bag_prod = std::stoll(argv[7]);
        out_ef_p = argv[8];
        if (argc >= 10) seam_p = argv[9];
        if (argc >= 11) extra_cl_p = argv[10];
    } else {
        if (argc >= 8) seam_p = argv[7];
    }

    auto t0 = std::chrono::steady_clock::now();
    load_bank(bank_p);
    build_anchor_index();
    load_rules(rules_p, is_export);
    if (!seam_p.empty() && seam_p != "-") load_seam(seam_p);
    auto extra_cl_map = (!extra_cl_p.empty() && extra_cl_p != "-") ? load_extra_clauses(extra_cl_p) : std::unordered_map<int, std::vector<std::vector<std::pair<int, int>>>>{};
    auto tasks = load_words(words_p);
    auto t_load = std::chrono::steady_clock::now();

    std::ofstream ef_out;
    if (is_export) {
        ef_out.open(out_ef_p);
        if (!ef_out) { std::cerr << "Failed to open out_ef: " << out_ef_p << "\n"; return 1; }
        ef_out << "EF_V2 " << scale << " " << tasks.size() << "\n";
    }

    std::vector<std::pair<int, uint8_t>> conds;
    std::vector<std::vector<std::pair<int, int>>> clauses;
    int n_built = 0, n_capped = 0, n_uncond = 0, n_alldead = 0, n_open = 0, n_closed = 0;
    int max_tw = 0;
    int64_t sum_bag_states = 0, sum_sep_states = 0, max_bag_states = 0;

    for (const auto& wt : tasks) {
        int d = wt.d;
        SymFitter fit;
        fit.init(d, wt.link);

        int64_t cshift = wt.q_shift;
        std::vector<std::pair<int, int>> uncond_w;
        std::map<std::vector<std::pair<int, uint8_t>>, TermBundle> agg;

        auto add_rule_hit = [&](const Rule& rl, int sign) {
            if (is_export && rl.schema_id >= 0) {
                int coeff = sign * (int)rl.w;
                if (conds.empty()) add_sparse(uncond_w, rl.schema_id, coeff);
                else add_sparse(agg[conds].w_terms, rl.schema_id, coeff);
            } else {
                int64_t dw = (int64_t)sign * rl.w;
                if (conds.empty()) cshift += dw;
                else agg[conds].r_int += dw;
            }
        };

        if (d <= 8) {
            for (int i = 0; i < d; ++i)
                for (const auto& rl : RULES_BY_NU[d])
                    if (fit.fit_rule(true, i, rl, conds)) add_rule_hit(rl, -1);
        }
        for (int i = 0; i < d; ++i) {
            int L = wt.link[i];
            if (L <= 8)
                for (const auto& rl : RULES_BY_NU[L])
                    if (fit.fit_rule(false, i, rl, conds)) add_rule_hit(rl, +1);
        }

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
                        if (wt.link[i] == 6) cs.push_back({200 + 3 * i, 0x07});
                        else if (wt.link[i] == 7) {
                            cs.push_back({200 + 3 * i, 0x07});
                            cs.push_back({200 + 3 * i + 1, 0x07});
                        }
                        std::sort(cs.begin(), cs.end());
                    }
                }
                for (int i = 0; i < d; ++i) {
                    if (!is_ic[i]) continue;
                    auto ek = make_edge5_key(d, wt.link, i);
                    if (is_export) {
                        auto it = SEAM_BE_ID.find(ek);
                        assert(it != SEAM_BE_ID.end());
                        add_sparse(agg[cs_ic[i]].be_terms, it->second, +1);
                    } else {
                        auto it = SEAM_BE.find(ek);
                        assert(it != SEAM_BE.end());
                        if (it->second != 0) agg[cs_ic[i]].r_int += it->second;
                    }
                }
                for (int i = 0; i < d; ++i) {
                    int j = (i + 1) % d;
                    if (!is_ic[i] && !is_ic[j]) continue;
                    if (is_ic[i]) {
                        if (is_export) {
                            int fi = lookup_bf_id(wt.link[i], d, wt.link[j]);
                            if (fi >= 0) {
                                int s2 = share_2x(d, wt.link[j]);
                                if (s2) add_sparse(agg[cs_ic[i]].bf_terms, fi, s2);
                                if (is_ic[j] && (2 - s2)) add_sparse(agg[union_conds(cs_ic[i], cs_ic[j])].bf_terms, fi, 2 - s2);
                            }
                            if (d == 5 && wt.link[j] == 5 && wt.link[(2 * j - i + 5) % 5] >= 8) {
                                add_sparse(agg[cs_ic[i]].tau_terms, wt.link[i] - 5, +1);
                            }
                        } else {
                            int64_t bf = lookup_bf(wt.link[i], d, wt.link[j]);
                            if (bf != 0) {
                                int s2 = share_2x(d, wt.link[j]);
                                if ((bf / 2) * s2) agg[cs_ic[i]].r_int += (bf / 2) * s2;
                                if (is_ic[j] && (bf / 2) * (2 - s2)) agg[union_conds(cs_ic[i], cs_ic[j])].r_int += (bf / 2) * (2 - s2);
                            }
                            if (d == 5 && wt.link[j] == 5 && wt.link[(2 * j - i + 5) % 5] >= 8) {
                                int64_t tw = SEAM_TAU[wt.link[i] - 5];
                                if (tw != 0) agg[cs_ic[i]].r_int += tw;
                            }
                        }
                    }
                    if (is_ic[j]) {
                        if (is_export) {
                            int fi = lookup_bf_id(wt.link[j], d, wt.link[i]);
                            if (fi >= 0) {
                                int s2 = share_2x(d, wt.link[i]);
                                if (s2) add_sparse(agg[cs_ic[j]].bf_terms, fi, s2);
                                if (is_ic[i] && (2 - s2)) add_sparse(agg[union_conds(cs_ic[i], cs_ic[j])].bf_terms, fi, 2 - s2);
                            }
                            if (d == 5 && wt.link[i] == 5 && wt.link[(2 * i - j + 5) % 5] >= 8) {
                                add_sparse(agg[cs_ic[j]].tau_terms, wt.link[j] - 5, +1);
                            }
                        } else {
                            int64_t bf = lookup_bf(wt.link[j], d, wt.link[i]);
                            if (bf != 0) {
                                int s2 = share_2x(d, wt.link[i]);
                                if ((bf / 2) * s2) agg[cs_ic[j]].r_int += (bf / 2) * s2;
                                if (is_ic[i] && (bf / 2) * (2 - s2)) agg[union_conds(cs_ic[i], cs_ic[j])].r_int += (bf / 2) * (2 - s2);
                            }
                            if (d == 5 && wt.link[i] == 5 && wt.link[(2 * i - j + 5) % 5] >= 8) {
                                int64_t tw = SEAM_TAU[wt.link[j] - 5];
                                if (tw != 0) agg[cs_ic[j]].r_int += tw;
                            }
                        }
                    }
                }
            }
        }

        compact_sparse(uncond_w);
        int64_t base = scale * (6 - d) + cshift;
        std::vector<int> vars_list;
        uint8_t var_ok[400] = {0};
        for (auto& [cs, tb] : agg) {
            compact_sparse(tb.w_terms);
            compact_sparse(tb.be_terms);
            compact_sparse(tb.bf_terms);
            compact_sparse(tb.tau_terms);
            if (tb.empty()) continue;
            for (auto [vc, _] : cs) {
                vars_list.push_back(vc);
                if (vc >= 0 && vc < 400) var_ok[vc] = 1;
            }
        }
        // Also ensure any variable mentioned in forced extra clauses is in vars_list
        auto it_ec = extra_cl_map.find(wt.wid);
        if (it_ec != extra_cl_map.end()) {
            for (const auto& cl : it_ec->second) {
                for (auto [vc, _] : cl) {
                    vars_list.push_back(vc);
                    if (vc >= 0 && vc < 400) var_ok[vc] = 1;
                }
            }
        }
        std::sort(vars_list.begin(), vars_list.end());
        vars_list.erase(std::unique(vars_list.begin(), vars_list.end()), vars_list.end());
        int nv = (int)vars_list.size();
        std::unordered_map<int, int> v2i;
        for (int i = 0; i < nv; ++i) v2i[vars_list[i]] = i;

        bool found_uncond = false;
        match_word_clauses(d, wt.link, var_ok, clauses, found_uncond);
        if (found_uncond) {
            n_uncond++; n_closed++;
            if (is_export) {
                ef_out << "WORD " << wt.wid << " " << d;
                for (int i = 0; i < d; ++i) ef_out << " " << wt.link[i];
                ef_out << " UNCOND_DEAD\nENDWORD\n";
            }
            continue;
        }

        std::vector<TermBundle> terms;
        for (auto& [cs, tb] : agg) {
            if (tb.empty()) continue;
            TermBundle out_tb = std::move(tb);
            out_tb.cs.clear();
            out_tb.cs.reserve(cs.size());
            for (auto [vc, m] : cs) out_tb.cs.push_back({v2i[vc], m});
            terms.push_back(std::move(out_tb));
        }
        std::vector<std::vector<std::pair<int, uint8_t>>> cl_idx;
        for (const auto& cl : clauses) {
            std::vector<std::pair<int, uint8_t>> lits;
            for (auto [vc, g] : cl) lits.push_back({v2i[vc], (uint8_t)(1u << (g - 5))});
            cl_idx.push_back(std::move(lits));
        }
        std::vector<std::vector<std::pair<int, uint8_t>>> forced_idx;
        if (it_ec != extra_cl_map.end()) {
            for (const auto& cl : it_ec->second) {
                std::vector<std::pair<int, uint8_t>> lits;
                for (auto [vc, g] : cl) lits.push_back({v2i[vc], (uint8_t)(1u << (g - 5))});
                forced_idx.push_back(std::move(lits));
            }
        }

        auto jt = build_and_solve_jt(nv, vars_list, base, terms, cl_idx, forced_idx, max_clause_w, max_bag_prod, !is_export);
        if (!jt.built) {
            n_capped++;
            if (is_export) {
                ef_out << "WORD " << wt.wid << " " << d;
                for (int i = 0; i < d; ++i) ef_out << " " << wt.link[i];
                ef_out << " CAPPED " << jt.treewidth << " " << jt.max_bag_raw_prod << "\nENDWORD\n";
            } else {
                std::cout << "CAPPED wid=" << wt.wid << " d=" << d << " nv=" << nv
                          << " ncl=" << jt.n_clauses_used << "/" << jt.n_clauses_all
                          << " tw=" << jt.treewidth << " raw_prod=" << jt.max_bag_raw_prod << "\n";
            }
        } else if (jt.all_dead) {
            n_alldead++; n_closed++;
            if (is_export) {
                ef_out << "WORD " << wt.wid << " " << d;
                for (int i = 0; i < d; ++i) ef_out << " " << wt.link[i];
                ef_out << " ALL_DEAD\nENDWORD\n";
            }
        } else {
            n_built++;
            if (jt.treewidth > max_tw) max_tw = jt.treewidth;
            sum_bag_states += jt.total_bag_states;
            sum_sep_states += jt.total_sep_states;
            if (jt.total_bag_states > max_bag_states) max_bag_states = jt.total_bag_states;
            if (!is_export) {
                if (jt.opt_q > 0) n_open++; else n_closed++;
                std::cout << "DP wid=" << wt.wid << " d=" << d << " nv=" << nv
                          << " ncl=" << jt.n_clauses_used << "/" << jt.n_clauses_all
                          << " tw=" << jt.treewidth << " nbags=" << jt.bags.size()
                          << " bag_st=" << jt.total_bag_states << " sep_st=" << jt.total_sep_states
                          << " opt_q=" << jt.opt_q;
                if (jt.opt_q > 0 && jt.n_clauses_used == jt.n_clauses_all && !jt.opt_shell.empty()) {
                    std::cout << " shell=";
                    for (size_t k = 0; k < jt.opt_shell.size(); ++k) {
                        if (k) std::cout << ",";
                        std::cout << jt.opt_shell[k].first << ":" << jt.opt_shell[k].second;
                    }
                }
                std::cout << "\n";
            } else {
                ef_out << "WORD " << wt.wid << " " << d;
                for (int i = 0; i < d; ++i) ef_out << " " << wt.link[i];
                ef_out << " OK\n";
                ef_out << "BASE " << base << " " << uncond_w.size();
                for (auto [k, c] : uncond_w) ef_out << " " << k << " " << c;
                ef_out << "\n";
                ef_out << "VARS " << nv;
                for (int vc : vars_list) ef_out << " " << vc;
                ef_out << "\n";
                for (int vi = 0; vi < nv; ++vi) {
                    ef_out << "DOM " << vi << " " << jt.dom_blocks[vi].size();
                    for (uint8_t m : jt.dom_blocks[vi]) ef_out << " " << (int)m;
                    ef_out << "\n";
                }
                ef_out << "LAZY " << jt.lazy_clauses.size() << "\n";
                for (const auto& lcl : jt.lazy_clauses) {
                    ef_out << "LCL " << lcl.size();
                    for (auto [vi, bit] : lcl) ef_out << " " << vi << " " << (int)bit;
                    ef_out << "\n";
                }
                // Emit factored homogeneous TermBundles (one linear variable per non-constant TermBundle!)
                std::vector<int> term_to_tbid(terms.size(), -1);
                int n_tb = 0;
                for (size_t ti = 0; ti < terms.size(); ++ti) {
                    const auto& tb = terms[ti];
                    if (!tb.w_terms.empty() || !tb.be_terms.empty() || !tb.bf_terms.empty() || !tb.tau_terms.empty()) {
                        term_to_tbid[ti] = n_tb++;
                    }
                }
                ef_out << "TERMS " << n_tb << "\n";
                for (size_t ti = 0; ti < terms.size(); ++ti) {
                    int tbid = term_to_tbid[ti];
                    if (tbid < 0) continue;
                    const auto& tb = terms[ti];
                    ef_out << "TB " << tbid << " | " << tb.w_terms.size();
                    for (auto [k, c] : tb.w_terms) ef_out << " " << k << " " << c;
                    ef_out << " | " << tb.be_terms.size();
                    for (auto [k, c] : tb.be_terms) ef_out << " " << k << " " << c;
                    ef_out << " | " << tb.bf_terms.size();
                    for (auto [k, c] : tb.bf_terms) ef_out << " " << k << " " << c;
                    ef_out << " | " << tb.tau_terms.size();
                    for (auto [k, c] : tb.tau_terms) ef_out << " " << k << " " << c;
                    ef_out << "\n";
                }
                int NB = (int)jt.bags.size();
                ef_out << "BAGS " << NB << " " << jt.total_bag_states << " " << jt.total_sep_states << " " << jt.treewidth << "\n";
                for (int u = 0; u < NB; ++u) {
                    const auto& bg = jt.bags[u];
                    ef_out << "BAG " << u << " " << bg.parent << " " << bg.vars.size();
                    for (int vi : bg.vars) ef_out << " " << vi;
                    ef_out << " " << bg.children.size();
                    for (int c : bg.children) ef_out << " " << c;
                    ef_out << " " << bg.sep_states.size() << " " << bg.states.size() << "\n";

                    // Pre-map term positions inside bag u
                    struct LocTB {
                        int ti;
                        int tbid;
                        std::vector<std::pair<int, uint8_t>> cs;
                    };
                    std::vector<LocTB> ltbs;
                    ltbs.reserve(jt.bag_terms[u].size());
                    for (int ti : jt.bag_terms[u]) {
                        LocTB ltb; ltb.ti = ti; ltb.tbid = term_to_tbid[ti];
                        for (auto [vi, m] : terms[ti].cs) {
                            int pos = (int)(std::lower_bound(bg.vars.begin(), bg.vars.end(), vi) - bg.vars.begin());
                            ltb.cs.push_back({pos, m});
                        }
                        ltbs.push_back(std::move(ltb));
                    }

                    std::vector<int> fired_tbs;
                    for (size_t si = 0; si < bg.states.size(); ++si) {
                        const auto& st = bg.states[si];
                        int64_t r_sum = 0;
                        fired_tbs.clear();
                        for (const auto& ltb : ltbs) {
                            bool ok = true;
                            for (auto [pos, m] : ltb.cs) {
                                uint8_t bm = jt.dom_blocks[bg.vars[pos]][st[pos]];
                                if ((bm & m) == 0) { ok = false; break; }
                            }
                            if (!ok) continue;
                            r_sum += terms[ltb.ti].r_int;
                            if (ltb.tbid >= 0) fired_tbs.push_back(ltb.tbid);
                        }

                        ef_out << "ST " << bg.state_sep_id[si];
                        for (int csid : bg.state_child_sep_id[si]) ef_out << " " << csid;
                        ef_out << " |";
                        for (uint8_t b : st) ef_out << " " << (int)b;
                        ef_out << " | " << r_sum << " | " << fired_tbs.size();
                        for (int tbid : fired_tbs) ef_out << " " << tbid;
                        ef_out << "\n";
                    }
                }
                ef_out << "ENDWORD\n";
            }
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    double ms_load = std::chrono::duration<double, std::milli>(t_load - t0).count();
    double ms_dp = std::chrono::duration<double, std::milli>(t1 - t_load).count();
    std::cout << "TOTAL mode=" << mode << " tasks=" << tasks.size() << " built=" << n_built << " capped=" << n_capped
              << " uncond=" << n_uncond << " alldead=" << n_alldead
              << " open=" << n_open << " closed=" << n_closed
              << " max_tw=" << max_tw << " sum_bag_st=" << sum_bag_states
              << " sum_sep_st=" << sum_sep_states << " max_bag_st=" << max_bag_states
              << " load_ms=" << ms_load << " dp_ms=" << ms_dp << "\n";
    return 0;
}
