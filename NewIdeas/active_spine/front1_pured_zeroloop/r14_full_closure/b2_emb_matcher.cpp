// Blazing-fast, 100%-exact C++ 2-ball embedding matcher (`verify_emb_pure` bit-for-bit equivalent)
// for large r <= 14 Pure-D configuration banks (~10,000+ configs).
//
// Usage:
//   ./b2_emb_matcher <bank.txt> [num_threads=4] [max_cid=-1]
// Stdin (one query per line):
//   word_id d link_0 ... link_{d-1} nv var_0 ... var_{nv-1}
//   (nv == -1 disables var_set filtering and returns ALL minimal 2-ball embeddings)
// Stdout (one result per query):
//   W word_id n_embs [cid k vc0 g0 ... vc_{k-1} g_{k-1}] ...

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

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
    // rev_slot[u][b] = slot index of interior b in rows[u], or -1
    std::vector<std::vector<int>> rev_slot;
};

struct Anchor {
    int cid;
    int a0;
    int sh0;
    int sigma;  // -1 or +1
    int req_d;  // 0 for Case B, d0 for Case A
    std::vector<std::pair<int, int>> extra;
};

struct Query {
    int word_id;
    int d;
    std::array<int, 16> link;
    bool filter_vars;
    std::array<uint8_t, 400> var_ok;
};

static std::vector<Config> CFGS;
static std::array<std::vector<Anchor>, 100> BUCKETS;  // (Lp-5)*20 + (Lc-5)*5 + (Ln-5)

static void load_bank(const std::string& path, int max_cid) {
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
        if (max_cid < 0 || c.id < max_cid) {
            CFGS.push_back(std::move(c));
        }
    }
}

static inline int bkt_idx(int Lp, int Lc, int Ln) {
    return (Lp - 5) * 20 + (Lc - 5) * 5 + (Ln - 5);
}

static inline int mod_pos(int x, int m) {
    int r = x % m;
    return r < 0 ? r + m : r;
}

static void build_anchor_index() {
    for (int ci = 0; ci < (int)CFGS.size(); ++ci) {
        const auto& cfg = CFGS[ci];
        int m = cfg.m;
        int ring = cfg.r;
        const auto& deg = cfg.deg;
        const auto& rows = cfg.rows;

        // Case A: interior c0 maps to hub 0 (5 <= d0 <= 14)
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
                        BUCKETS[bkt_idx(Lp, gb, Ln)].push_back({ci, b0, sh_b, sigma, d0, spoke_reqs});
                    }
                }
            }
        }

        // Case B: ring vertex t0 maps to hub 0
        for (int t0 = 0; t0 < ring; ++t0) {
            int a0 = -1, k0 = -1;
            for (int a = 0; a < m && a0 < 0; ++a) {
                for (int k = 0; k < deg[a]; ++k) {
                    if (rows[a][k].is_r && rows[a][k].v == t0) {
                        a0 = a; k0 = k; break;
                    }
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
                        BUCKETS[bkt_idx(Lp, g0, Ln)].push_back({ci, a0, sh0, sigma, 0, extra_b});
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
    int z_idx[100];  // hv < 100 -> index in Z or -1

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

    // Fills base_row into buf, returns length or -1 if invalid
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

    // Exact verify_emb_pure (1-for-1 with generate_from_first_principles.py lines 494-605)
    bool verify_emb_pure(const Config& cfg, const int* phi, int sigma, const int* shifts,
                         std::vector<std::pair<int, int>>& out_reqs) const {
        int m = cfg.m;
        int ring = cfg.r;
        const auto& deg = cfg.deg;
        const auto& rows = cfg.rows;

        // Check phi distinct & mark deg5_hats
        uint8_t in_phi[100] = {0};
        uint8_t is_pinch_hv[100] = {0};
        for (int a = 0; a < m; ++a) {
            int hv = phi[a];
            if (hv < 0 || hv >= 100 || in_phi[hv]) return false;
            in_phi[hv] = 1;
            if (deg[a] == 5 && 1 + d <= hv && hv < 1 + 2 * d) {
                is_pinch_hv[hv] = 1;
            }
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
            // Check distinctness in rf_rows[a]
            for (int u = 0; u < g; ++u) {
                for (int w = u + 1; w < g; ++w) {
                    if (rf_rows[a][u] == rf_rows[a][w]) return false;
                }
            }
        }

        int rho[16];
        for (int t = 0; t < ring; ++t) rho[t] = -1;
        int rho_cnt = 0;
        for (int a = 0; a < m; ++a) {
            int g = deg[a], sh = shifts[a];
            for (int k = 0; k < g; ++k) {
                int fv = rf_rows[a][mod_pos(sh + sigma * k, g)];
                auto sl = rows[a][k];
                if (sl.is_r) {
                    if (rho[sl.v] < 0) {
                        rho[sl.v] = fv;
                        rho_cnt++;
                    }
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
            if (1 + d <= hv && hv < 1 + 2 * d) {
                out_reqs.push_back({100 + (hv - 1 - d), g});
            } else if (1 + 2 * d <= hv && hv < 1 + 5 * d) {
                out_reqs.push_back({200 + (hv - 1 - 2 * d), g});
            }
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

static std::string solve_query(const Query& Q) {
    B2Host host;
    host.init(Q.d, Q.link);

    std::vector<int> out_cids;
    std::vector<std::vector<std::pair<int, int>>> out_reqs;

    int phi[32], shifts[32], que[32];
    int rfa[16], rfb[16];
    std::vector<std::pair<int, int>> reqs;
    reqs.reserve(16);

    bool found_uncond = false;
    int uncond_cid = -1;

    for (int i = 0; i < Q.d && !found_uncond; ++i) {
        int Lc = Q.link[i];
        if (Lc > 8) continue;
        int Lp = Q.link[(i + Q.d - 1) % Q.d];
        int Ln = Q.link[(i + 1) % Q.d];
        int hv0 = 1 + i;
        const auto& bkt = BUCKETS[bkt_idx(Lp, Lc, Ln)];

        for (const auto& anc : bkt) {
            if (anc.req_d != 0 && anc.req_d != Q.d) continue;
            bool extra_ok = true;
            for (const auto& [off, dg] : anc.extra) {
                if (Q.link[mod_pos(i + off, Q.d)] != dg) { extra_ok = false; break; }
            }
            if (!extra_ok) continue;

            const auto& cfg = CFGS[anc.cid];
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
                        // Quick var_set pre-filter on newly placed outer vertices!
                        if (Q.filter_vars) {
                            if (1 + Q.d <= fv && fv < 1 + 2 * Q.d) {
                                if (!Q.var_ok[100 + (fv - 1 - Q.d)]) { ok = false; break; }
                            } else if (1 + 2 * Q.d <= fv && fv < 1 + 5 * Q.d) {
                                if (!Q.var_ok[200 + (fv - 1 - 2 * Q.d)]) { ok = false; break; }
                            }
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
            if (Q.filter_vars) {
                bool vok = true;
                for (const auto& [vc, g] : reqs) {
                    if (vc < 0 || vc >= 400 || !Q.var_ok[vc]) { vok = false; break; }
                }
                if (!vok) continue;
            }
            if (reqs.empty()) {
                found_uncond = true;
                uncond_cid = cfg.id;
                break;
            }
            bool subsumed = false;
            for (const auto& ex_r : out_reqs) {
                if (is_subset_sorted(ex_r, reqs)) { subsumed = true; break; }
            }
            if (subsumed) continue;
            // Evict strict supersets
            size_t wpos = 0;
            for (size_t k = 0; k < out_reqs.size(); ++k) {
                if (!is_subset_sorted(reqs, out_reqs[k])) {
                    if (wpos != k) {
                        out_reqs[wpos] = std::move(out_reqs[k]);
                        out_cids[wpos] = out_cids[k];
                    }
                    wpos++;
                }
            }
            out_reqs.resize(wpos);
            out_cids.resize(wpos);
            out_cids.push_back(cfg.id);
            out_reqs.push_back(reqs);
        }
    }

    std::ostringstream oss;
    if (found_uncond) {
        oss << "W " << Q.word_id << " 1 " << uncond_cid << " 0\n";
    } else {
        oss << "W " << Q.word_id << " " << out_cids.size();
        for (size_t k = 0; k < out_cids.size(); ++k) {
            oss << " " << out_cids[k] << " " << out_reqs[k].size();
            for (const auto& [vc, g] : out_reqs[k]) oss << " " << vc << " " << g;
        }
        oss << "\n";
    }
    return oss.str();
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <bank.txt> [num_threads=4] [max_cid=-1]\n";
        return 1;
    }
    std::string bank_path = argv[1];
    int n_threads = (argc >= 3) ? std::max(1, std::min(4, std::atoi(argv[2]))) : 4;
    int max_cid = (argc >= 4) ? std::atoi(argv[3]) : -1;

    load_bank(bank_path, max_cid);
    build_anchor_index();

    std::vector<Query> queries;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        Query q{};
        if (!(iss >> q.word_id >> q.d)) continue;
        for (int i = 0; i < q.d; ++i) iss >> q.link[i];
        int nv = 0;
        iss >> nv;
        q.var_ok.fill(0);
        if (nv < 0) {
            q.filter_vars = false;
        } else {
            q.filter_vars = true;
            for (int k = 0; k < nv; ++k) {
                int vc;
                iss >> vc;
                if (0 <= vc && vc < 400) q.var_ok[vc] = 1;
            }
        }
        queries.push_back(q);
    }

    std::vector<std::string> results(queries.size());
    std::atomic<size_t> next_idx{0};
    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= queries.size()) break;
            results[idx] = solve_query(queries[idx]);
        }
    };
    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    for (const auto& s : results) std::cout << s;
    return 0;
}
