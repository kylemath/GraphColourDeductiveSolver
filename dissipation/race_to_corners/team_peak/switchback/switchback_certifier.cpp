// Switchback Deductive Certifier: Stage-A Compact Discharging + Stage-B Bounded-Horizon (k=1,2,3)
// Slack-Partitioned Local Max-Flow / LP Verifier on S^2.
//
// Strictly standalone inside /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback/.
// Enforces anti_goodharting.md:
//   - All degrees d = 5..infinity covered (explicit cyclic words for d=5..14 + 625-state de Bruijn DP & Karp tail).
//   - Both Unpartitioned (local patch B_k(v)) and Closed-S^2 Slack-Partitioned (global superposition sound on S^2)
//     redistribution capacities tested and reported side by side.
//   - Dart-partitioned 3-ring quotas at k=3 so 6-cycle identifications in R_3(v) can never double-count slack.

#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Range {
    int lo, hi;
    bool is_full() const { return lo == 5 && hi == 9; }
    bool contains(int v) const { return lo <= v && v <= hi; }
};

struct Sub {
    Range sp;
    Range hat;
    std::vector<Range> fans;
};

struct Part {
    std::string tag;
    int n;
    int weight;
    std::vector<Sub> subs;
};

struct Slot {
    int kind; // 0 = 'I', 1 = 'R'
    int val;
};

struct Config {
    int id;
    std::string name;
    std::string source;
    std::string kind;
    std::string tier;
    int rim_pinned;
    int ring;
    int m;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<std::set<int>> ring_set;
    std::vector<int> order;
    int dm_arr[16] = {0};
    int max_deg = 0;
    int priority;
};

static inline int npriv(int L) {
    if (L == 5) return 0;
    if (L >= 9) return 3;
    return L - 5;
}

struct Window {
    int d;
    int r2_len;
    std::vector<int> link;
    std::vector<int> rot_u;
    std::vector<std::vector<int>> rot_w;
    std::vector<std::vector<int>> seg;
    std::vector<int> R2;
    std::unordered_map<int, int> r2prev, r2next, r2idx;

    Window(int d_, const std::vector<int>& link_) : d(d_), link(link_), rot_w(d_), seg(d_) {
        for (int i = 0; i < d; ++i) rot_u.push_back(1 + i);
        for (int i = 0; i < d; ++i) {
            int k = npriv(link[i]);
            int s_prev = 1 + d + ((i + d - 1) % d);
            int s_cur = 1 + d + i;
            seg[i].push_back(s_prev);
            for (int j = 1; j <= k; ++j) seg[i].push_back(1 + 2 * d + 3 * i + (j - 1));
            seg[i].push_back(s_cur);

            rot_w[i].push_back(0);
            rot_w[i].push_back(1 + ((i + d - 1) % d));
            for (int v : seg[i]) rot_w[i].push_back(v);
            rot_w[i].push_back(1 + ((i + 1) % d));

            for (size_t t = 0; t + 1 < seg[i].size(); ++t) R2.push_back(seg[i][t]);
        }
        r2_len = (int)R2.size();
        for (int t = 0; t < r2_len; ++t) {
            r2prev[R2[t]] = R2[(t + r2_len - 1) % r2_len];
            r2next[R2[t]] = R2[(t + 1) % r2_len];
            r2idx[R2[t]] = t;
        }
    }

    std::pair<int, int> deg_info(int v) const {
        if (v == -1) return {2, 0};
        if (v == 0) return {0, std::min(d, 9)};
        if (v >= 1 && v <= d) return {0, link[v - 1]};
        if (v >= 1 + d && v <= 2 * d) return {1, 100 + (v - 1 - d)};
        if (v >= 1 + 2 * d && v < 1 + 5 * d) {
            int q = v - 1 - 2 * d;
            int i = q / 3, j = (q % 3) + 1;
            if (link[i] >= 9 && j == 2) return {2, 0};
            return {1, 200 + 3 * i + (j - 1)};
        }
        int off = v - (1 + 5 * d);
        if (off >= 0 && off < r2_len) return {1, 300 + off};
        int foff = off - r2_len;
        assert(foff >= 0 && foff < 3 * r2_len);
        return {1, 400 + foff};
    }

    int t_var_vertex(int m) const { return 1 + 5 * d + m; }
    int f_var_vertex(int m, int q_idx) const { return 1 + 5 * d + r2_len + 3 * m + q_idx; }

    int succ(int x, int y) const {
        if (x == -1) return -1;
        if (x == 0) {
            for (int k = 0; k < d; ++k) if (rot_u[k] == y) return rot_u[(k + 1) % d];
            assert(false);
        }
        if (x >= 1 && x <= d) {
            const auto& L = rot_w[x - 1];
            int sz = (int)L.size();
            for (int k = 0; k < sz; ++k) if (L[k] == y) return L[(k + 1) % sz];
            assert(false);
        }
        int prev = r2prev.at(x), nxt = r2next.at(x);
        int m_prev = r2idx.at(prev);
        if (x >= 1 + d && x <= 2 * d) {
            int i = x - 1 - d;
            int w1 = 1 + ((i + 1) % d), w0 = 1 + i;
            if (y == w1) return w0;
            if (y == w0) return prev;
            if (y == prev) return t_var_vertex(m_prev);
            if (y == nxt) return w1;
            return -1;
        }
        int q = x - 1 - 2 * d;
        int wi = 1 + (q / 3);
        if (y == wi) return prev;
        if (y == prev) return t_var_vertex(m_prev);
        if (y == nxt) return wi;
        return -1;
    }
};

struct Cond {
    int var_code;
    int lo, hi;
    bool operator<(const Cond& o) const {
        return std::tie(var_code, lo, hi) < std::tie(o.var_code, o.lo, o.hi);
    }
    bool operator==(const Cond& o) const {
        return std::tie(var_code, lo, hi) == std::tie(o.var_code, o.lo, o.hi);
    }
};

struct Inst {
    std::vector<Cond> conds;
    bool open;
    int hub_w;
    int weight;
};

static bool test_vertex(const Window& W, int v, const Range& r, std::vector<Cond>& conds, bool& open_flag) {
    if (r.is_full()) return true;
    auto [kind, val] = W.deg_info(v);
    if (kind == 0) return r.contains(val);
    if (kind == 2) { open_flag = true; return true; }
    conds.push_back({val, r.lo, r.hi});
    return true;
}

static bool fit_part(const Window& W, int h, const Part& part, int a, Inst& out_inst) {
    const std::vector<int>& S = (h == 0) ? W.rot_u : W.rot_w[h - 1];
    int n = part.n;
    if ((int)S.size() != n) return false;
    std::vector<Cond> conds;
    bool open_flag = false;
    for (int j = 0; j < n; ++j) {
        const Sub& sb = part.subs[j];
        int x = S[(a + j) % n];
        int xp = S[(a + j + n - 1) % n];
        int xn = S[(a + j + 1) % n];
        if (!test_vertex(W, x, sb.sp, conds, open_flag)) return false;
        if (!sb.hat.is_full()) {
            if (!test_vertex(W, W.succ(x, xp), sb.hat, conds, open_flag)) return false;
        }
        bool any_fan = false;
        for (const auto& f : sb.fans) if (!f.is_full()) any_fan = true;
        if (any_fan) {
            if (x == 0 || (x >= 1 && x <= W.d)) {
                int hv = W.succ(x, xp);
                int hn = W.succ(xn, x);
                const std::vector<int>& Rr = (x == 0) ? W.rot_u : W.rot_w[x - 1];
                int rsz = (int)Rr.size();
                int idx_hv = -1;
                for (int k = 0; k < rsz; ++k) if (Rr[k] == hv) { idx_hv = k; break; }
                assert(idx_hv != -1);
                int t = (idx_hv + 1) % rsz;
                std::vector<int> F;
                int guard = 0;
                while (Rr[t] != hn) {
                    F.push_back(Rr[t]);
                    t = (t + 1) % rsz;
                    if (++guard > rsz) return false;
                }
                if (F.size() != sb.fans.size()) return false;
                for (size_t fi = 0; fi < F.size(); ++fi) {
                    if (!test_vertex(W, F[fi], sb.fans[fi], conds, open_flag)) return false;
                }
            } else {
                assert(sb.sp.lo == sb.sp.hi && 6 <= sb.sp.lo && sb.sp.lo <= 8);
                int nf = sb.sp.lo - 5;
                if ((int)sb.fans.size() != nf) return false;
                int m = W.r2idx.at(x);
                int m_prev = W.r2idx.at(W.r2prev.at(x));
                if (xp >= 1 && xp <= W.d) {
                    if (!test_vertex(W, W.t_var_vertex(m_prev), sb.fans[0], conds, open_flag)) return false;
                    for (int fi = 1; fi < nf; ++fi)
                        if (!test_vertex(W, W.f_var_vertex(m, fi - 1), sb.fans[fi], conds, open_flag)) return false;
                } else if (xn >= 1 && xn <= W.d) {
                    for (int fi = 0; fi < nf - 1; ++fi)
                        if (!test_vertex(W, W.f_var_vertex(m, fi), sb.fans[fi], conds, open_flag)) return false;
                    if (!test_vertex(W, W.t_var_vertex(m), sb.fans[nf - 1], conds, open_flag)) return false;
                } else {
                    for (int fi = 0; fi < nf; ++fi)
                        if (!test_vertex(W, W.f_var_vertex(m, fi), sb.fans[fi], conds, open_flag)) return false;
                }
            }
        }
    }
    std::sort(conds.begin(), conds.end());
    conds.erase(std::unique(conds.begin(), conds.end()), conds.end());
    for (size_t i = 0; i + 1 < conds.size(); ++i) {
        if (conds[i].var_code == conds[i + 1].var_code) {
            int lo = std::max(conds[i].lo, conds[i + 1].lo);
            int hi = std::min(conds[i].hi, conds[i + 1].hi);
            if (lo > hi) return false;
            conds[i + 1] = {conds[i].var_code, lo, hi};
            conds.erase(conds.begin() + i);
            --i;
        }
    }
    out_inst.conds = std::move(conds);
    out_inst.open = open_flag;
    out_inst.hub_w = (h == 0) ? -1 : (h - 1);
    out_inst.weight = part.weight;
    return true;
}

static void build_ub_terms(const Window& W, const std::vector<Part>& parts,
                           std::vector<Inst>& plus_terms, std::vector<Inst>& minus_terms) {
    plus_terms.clear();
    minus_terms.clear();
    if (5 <= W.d && W.d <= 8) {
        for (const auto& p : parts) {
            if (p.n != W.d || p.weight == 0) continue;
            for (int a = 0; a < W.d; ++a) {
                Inst inst;
                if (fit_part(W, 0, p, a, inst)) {
                    assert(!inst.open);
                    if (p.weight > 0) {
                        inst.weight = p.weight;
                        minus_terms.push_back(std::move(inst));
                    } else {
                        inst.weight = -p.weight;
                        plus_terms.push_back(std::move(inst));
                    }
                }
            }
        }
    }
    for (int i = 0; i < W.d; ++i) {
        int L = W.link[i];
        if (L > 8) continue;
        for (const auto& p : parts) {
            if (p.n != L || p.weight == 0) continue;
            int a = L - 2;
            Inst inst;
            if (fit_part(W, 1 + i, p, a, inst)) {
                if (p.weight > 0) {
                    inst.weight = p.weight;
                    plus_terms.push_back(std::move(inst));
                } else if (!inst.open) {
                    inst.weight = -p.weight;
                    minus_terms.push_back(std::move(inst));
                }
            }
        }
    }
}

static void compute_search_order(Config& c) {
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    int best0 = 0;
    for (int u = 1; u < c.m; ++u) {
        if (std::make_pair(c.deg[u], (int)c.int_adj[u].size()) >
            std::make_pair(c.deg[best0], (int)c.int_adj[best0].size())) {
            best0 = u;
        }
    }
    c.order.push_back(best0);
    vis[best0] = true;
    while ((int)c.order.size() < c.m) {
        int best = -1;
        std::pair<int, int> best_sc(-1, -1);
        for (int u = 0; u < c.m; ++u) {
            if (vis[u]) continue;
            int conn = 0;
            for (int nb : c.int_adj[u]) if (vis[nb]) ++conn;
            std::pair<int, int> sc(conn, c.deg[u]);
            if (sc > best_sc) { best_sc = sc; best = u; }
        }
        c.order.push_back(best);
        vis[best] = true;
    }
}

static bool check_rot_ok(int d, const std::vector<int>& link, const Config& cfg,
                         const std::vector<int>& phi, int& out_sigma, std::vector<int>& out_shifts) {
    std::vector<int> Z;
    std::unordered_map<int, int> pos_in_Z;
    for (int i = 0; i < d; ++i) {
        int L = link[i];
        if (L == 9) {
            int p1 = 1 + 2 * d + 3 * i + 0;
            int qL = 1000 + 2 * i + 0;
            int qR = 1000 + 2 * i + 1;
            int p3 = 1 + 2 * d + 3 * i + 2;
            int si = 1 + d + i;
            for (int v : {p1, qL, qR, p3, si}) { pos_in_Z[v] = (int)Z.size(); Z.push_back(v); }
        } else {
            for (int j = 1; j <= L - 5; ++j) {
                int pj = 1 + 2 * d + 3 * i + (j - 1);
                pos_in_Z[pj] = (int)Z.size();
                Z.push_back(pj);
            }
            int si = 1 + d + i;
            pos_in_Z[si] = (int)Z.size();
            Z.push_back(si);
        }
    }
    int M = (int)Z.size();
    std::vector<int> uf(M);
    std::iota(uf.begin(), uf.end(), 0);
    auto uf_find = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto uf_union = [&](int a, int b) { a = uf_find(uf_find, a); b = uf_find(uf_find, b); if (a != b) uf[b] = a; };

    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a];
        if (1 + d <= h && h < 1 + 2 * d && cfg.deg[a] == 5) {
            int t = pos_in_Z.at(h);
            uf_union((t + M - 1) % M, t);
        }
    }

    int next_fresh = 3000;
    std::vector<std::vector<int>> rf(cfg.m);
    std::set<int> phi_set(phi.begin(), phi.end());
    if ((int)phi_set.size() != cfg.m) return false;

    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a];
        int g = cfg.deg[a];
        auto& r = rf[a];
        if (h == 0) {
            if (d != g) return false;
            for (int i = 0; i < d; ++i) r.push_back(1 + i);
        } else if (1 <= h && h <= d) {
            int i = h - 1;
            if (link[i] > 8 || link[i] != g) return false;
            r.push_back(0);
            r.push_back(1 + ((i + d - 1) % d));
            r.push_back(1 + d + ((i + d - 1) % d));
            for (int j = 1; j <= link[i] - 5; ++j) r.push_back(1 + 2 * d + 3 * i + (j - 1));
            r.push_back(1 + d + i);
            r.push_back(1 + ((i + 1) % d));
        } else if (1 + d <= h && h < 1 + 2 * d) {
            if (g < 5 || g > 8) return false;
            int i = h - 1 - d;
            int t = pos_in_Z.at(h);
            int prev = Z[(t + M - 1) % M];
            int nxt = Z[(t + 1) % M];
            r.push_back(nxt);
            r.push_back(1 + ((i + 1) % d));
            r.push_back(1 + i);
            r.push_back(prev);
            if (g == 5) {
                r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            } else {
                r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
                for (int k = 0; k < g - 6; ++k) r.push_back(next_fresh++);
                r.push_back(2000 + uf_find(uf_find, t));
            }
        } else {
            if (g < 5 || g > 8) return false;
            int q = h - 1 - 2 * d;
            int i = q / 3;
            int j = (q % 3) + 1;
            if (link[i] >= 9 && j == 2) return false;
            int t = pos_in_Z.at(h);
            int prev = Z[(t + M - 1) % M];
            int nxt = Z[(t + 1) % M];
            r.push_back(nxt);
            r.push_back(1 + i);
            r.push_back(prev);
            r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            for (int k = 0; k < g - 5; ++k) r.push_back(next_fresh++);
            r.push_back(2000 + uf_find(uf_find, t));
        }
        if ((int)r.size() != g) return false;
        std::set<int> uniq(r.begin(), r.end());
        if ((int)uniq.size() != g) return false;
    }

    for (int sg : {1, -1}) {
        std::vector<int> shifts(cfg.m, -1);
        std::vector<int> rho(cfg.ring, -1);
        auto dfs_rot = [&](auto& self, int step) -> bool {
            if (step == cfg.m) return true;
            int a = cfg.order[step];
            int g = cfg.deg[a];
            const auto& rc = cfg.rot[a];
            const auto& rfa = rf[a];
            std::vector<int> cand_shifts;
            int first_i_pos = -1, first_i_nb = -1;
            for (int k = 0; k < g; ++k) {
                if (rc[k].kind == 0) { first_i_pos = k; first_i_nb = rc[k].val; break; }
            }
            if (first_i_pos != -1) {
                int target = phi[first_i_nb];
                for (int idx = 0; idx < g; ++idx) {
                    if (rfa[idx] == target) cand_shifts.push_back(((idx - sg * first_i_pos) % g + g) % g);
                }
            } else {
                for (int sh = 0; sh < g; ++sh) cand_shifts.push_back(sh);
            }
            for (int sh : cand_shifts) {
                bool ok = true;
                std::vector<std::pair<int, int>> added_rho;
                for (int k = 0; k < g; ++k) {
                    int fv = rfa[((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) {
                        if (fv != phi[rc[k].val]) { ok = false; break; }
                    } else {
                        if (phi_set.count(fv)) { ok = false; break; }
                        int r_idx = rc[k].val;
                        if (rho[r_idx] == -1) { rho[r_idx] = fv; added_rho.push_back({r_idx, -1}); }
                        else if (rho[r_idx] != fv) { ok = false; break; }
                    }
                }
                if (ok) { shifts[a] = sh; if (self(self, step + 1)) return true; }
                for (auto [ri, oldv] : added_rho) rho[ri] = oldv;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) { out_sigma = sg; out_shifts = std::move(shifts); return true; }
    }
    return false;
}

struct EmbReq {
    std::vector<std::pair<int, int>> req;
    int cfg_id;
};

static std::vector<EmbReq> find_all_active_reqs(const Window& W, const std::vector<Config>& cfgs,
                                                const std::set<int>* rel_filter = nullptr) {
    const int VMAX = 1 + 5 * W.d + 4;
    std::vector<int> hosts;
    hosts.reserve(VMAX);
    std::vector<uint32_t> hdeg_mask(VMAX, 0);
    std::vector<int> host_var(VMAX, -1);

    hosts.push_back(0);
    if (W.d < 32) hdeg_mask[0] = (1u << W.d);
    for (int i = 0; i < W.d; ++i) {
        if (W.link[i] <= 8) {
            hosts.push_back(1 + i);
            hdeg_mask[1 + i] = (1u << W.link[i]);
        }
        int sv = 1 + W.d + i;
        int sc = 100 + i;
        if (!rel_filter || rel_filter->count(sc)) {
            hosts.push_back(sv);
            hdeg_mask[sv] = (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8);
            host_var[sv] = sc;
        }
        int k = npriv(W.link[i]);
        for (int j = 1; j <= k; ++j) {
            if (W.link[i] >= 9 && j == 2) continue;
            int pv = 1 + 2 * W.d + 3 * i + (j - 1);
            int pc = 200 + 3 * i + (j - 1);
            if (!rel_filter || rel_filter->count(pc)) {
                hosts.push_back(pv);
                hdeg_mask[pv] = (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8);
                host_var[pv] = pc;
            }
        }
    }

    std::vector<uint8_t> adj_mat(VMAX * VMAX, 0);
    std::vector<std::vector<int>> adj_vec(VMAX);
    auto add_e = [&](int a, int b) {
        if (a != b && a >= 0 && b >= 0 && a < VMAX && b < VMAX && hdeg_mask[a] && hdeg_mask[b]) {
            if (!adj_mat[a * VMAX + b]) {
                adj_mat[a * VMAX + b] = 1;
                adj_mat[b * VMAX + a] = 1;
                adj_vec[a].push_back(b);
                adj_vec[b].push_back(a);
            }
        }
    };
    for (int i = 0; i < W.d; ++i) {
        add_e(0, 1 + i);
        add_e(1 + i, 1 + ((i + 1) % W.d));
        add_e(1 + W.d + i, 1 + ((i + 1) % W.d));
        const auto& sg = W.seg[i];
        for (size_t t = 0; t < sg.size(); ++t) {
            add_e(1 + i, sg[t]);
            if (t + 1 < sg.size()) add_e(sg[t], sg[t + 1]);
        }
    }
    int hc[16] = {0};
    for (int h : hosts) {
        for (int x = 5; x < 16; ++x) if (hdeg_mask[h] & (1u << x)) hc[x]++;
    }

    std::set<std::vector<std::pair<int, int>>> uniq_reqs;
    std::vector<EmbReq> raw;
    std::vector<uint8_t> used_h(VMAX, 0);
    std::vector<int> phi;
    int anchor_arr[16];
    uint32_t cfg_adj_mask[16];

    for (const auto& cfg : cfgs) {
        if (cfg.m > (int)hosts.size() || cfg.m > 16) continue;
        bool deg_ok = true;
        for (int dg = 5; dg <= cfg.max_deg; ++dg) if (cfg.dm_arr[dg] > hc[dg]) { deg_ok = false; break; }
        if (!deg_ok) continue;

        for (int u = 0; u < cfg.m; ++u) {
            uint32_t msk = 0;
            for (int nb : cfg.int_adj[u]) msk |= (1u << nb);
            cfg_adj_mask[u] = msk;
        }
        for (int k = 0; k < cfg.m; ++k) {
            int x = cfg.order[k];
            anchor_arr[k] = -1;
            for (int p = 0; p < k; ++p) {
                int y = cfg.order[p];
                if (cfg_adj_mask[x] & (1u << y)) { anchor_arr[k] = y; break; }
            }
        }

        phi.assign(cfg.m, -1);
        auto rec = [&](auto& self, int k) -> void {
            if (k == cfg.m) {
                std::vector<std::pair<int, int>> req;
                for (int u = 0; u < cfg.m; ++u) {
                    int vc = host_var[phi[u]];
                    if (vc != -1) req.push_back({vc, cfg.deg[u]});
                }
                std::sort(req.begin(), req.end());
                if (uniq_reqs.count(req)) return;
                int sg = 0;
                std::vector<int> shifts;
                if (check_rot_ok(W.d, W.link, cfg, phi, sg, shifts)) {
                    uniq_reqs.insert(req);
                    raw.push_back({req, cfg.id});
                }
                return;
            }
            int x = cfg.order[k];
            int gx = cfg.deg[x];
            if (gx >= 32) return;
            uint32_t gx_bit = (1u << gx);
            int anchor_nb = anchor_arr[k];
            const std::vector<int>& cands = (anchor_nb == -1) ? hosts : adj_vec[phi[anchor_nb]];
            uint32_t x_mask = cfg_adj_mask[x];
            for (int t : cands) {
                if (used_h[t] || !(hdeg_mask[t] & gx_bit)) continue;
                bool ind_ok = true;
                const int row = t * VMAX;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    bool in_E = (x_mask & (1u << y)) != 0;
                    bool in_H = adj_mat[row + phi[y]] != 0;
                    if (in_E != in_H) { ind_ok = false; break; }
                }
                if (!ind_ok) continue;
                phi[x] = t;
                used_h[t] = 1;
                self(self, k + 1);
                used_h[t] = 0;
                phi[x] = -1;
            }
        };
        rec(rec, 0);
    }

    std::sort(raw.begin(), raw.end(), [](const EmbReq& a, const EmbReq& b) {
        return a.req.size() < b.req.size();
    });
    std::vector<EmbReq> keep;
    for (auto& ew : raw) {
        bool sub = false;
        for (const auto& kw : keep) {
            if (std::includes(ew.req.begin(), ew.req.end(), kw.req.begin(), kw.req.end())) { sub = true; break; }
        }
        if (!sub) keep.push_back(std::move(ew));
    }
    return keep;
}

static std::tuple<int, int, int> site_key(int c) {
    if (c < 200) return {c - 100, 0, 0};
    if (c < 300) return {(c - 200) / 3, 1, (c - 200) % 3};
    if (c < 400) return {1000 + (c - 300), 2, 0};
    return {2000 + (c - 400) / 3, 3, (c - 400) % 3};
}

static std::vector<std::vector<int>> classes_of(int v, const std::vector<Inst>& allc) {
    std::vector<std::pair<int, int>> ts;
    for (const auto& inst : allc)
        for (const auto& cd : inst.conds)
            if (cd.var_code == v) ts.push_back({cd.lo, cd.hi});
    auto pat = [&](int x) {
        std::vector<bool> p;
        p.reserve(ts.size());
        for (auto [lo, hi] : ts) p.push_back(lo <= x && x <= hi);
        return p;
    };
    auto p9 = pat(9);
    std::vector<int> c9;
    std::vector<std::vector<int>> out;
    for (int x : {5, 6, 7, 8, 9}) if (pat(x) == p9) c9.push_back(x);
    out.push_back(c9);
    for (int x : {5, 6, 7, 8}) if (pat(x) != p9) out.push_back({x});
    return out;
}

static int maxsat_signed(const std::vector<Inst>& plus_w2, const std::vector<Inst>& minus_w2) {
    int const_offset = 0;
    std::vector<const Inst*> act_p, act_m;
    act_p.reserve(plus_w2.size());
    act_m.reserve(minus_w2.size());
    int var_id_map[600];
    for (int i = 0; i < 600; ++i) var_id_map[i] = -1;
    std::vector<int> names;
    names.reserve(32);

    auto reg_vars = [&](const Inst& I) {
        for (const auto& c : I.conds) {
            if (var_id_map[c.var_code] == -1) {
                var_id_map[c.var_code] = (int)names.size();
                names.push_back(c.var_code);
            }
        }
    };
    for (const auto& I : plus_w2) {
        if (I.conds.empty()) const_offset += I.weight;
        else { act_p.push_back(&I); reg_vars(I); }
    }
    for (const auto& I : minus_w2) {
        if (I.conds.empty()) const_offset -= I.weight;
        else { act_m.push_back(&I); reg_vars(I); }
    }
    int nv = (int)names.size();
    if (nv == 0) return const_offset;

    // Connected-component decomposition across variables!
    std::vector<int> uf(nv);
    std::iota(uf.begin(), uf.end(), 0);
    auto ufind = [&](auto& self, int x) -> int {
        return uf[x] == x ? x : uf[x] = self(self, uf[x]);
    };
    auto umerge = [&](int a, int b) {
        a = ufind(ufind, a); b = ufind(ufind, b);
        if (a != b) uf[a] = b;
    };
    for (const Inst* Ip : act_p) {
        int v0 = var_id_map[Ip->conds[0].var_code];
        for (size_t j = 1; j < Ip->conds.size(); ++j)
            umerge(v0, var_id_map[Ip->conds[j].var_code]);
    }
    for (const Inst* Im : act_m) {
        int v0 = var_id_map[Im->conds[0].var_code];
        for (size_t j = 1; j < Im->conds.size(); ++j)
            umerge(v0, var_id_map[Im->conds[j].var_code]);
    }

    std::vector<int> root_to_cid(nv, -1);
    int ncomp = 0;
    std::vector<std::vector<int>> comp_vars;
    for (int k = 0; k < nv; ++k) {
        int r = ufind(ufind, k);
        if (root_to_cid[r] == -1) {
            root_to_cid[r] = ncomp++;
            comp_vars.emplace_back();
        }
        comp_vars[root_to_cid[r]].push_back(k);
    }

    std::vector<std::vector<const Inst*>> comp_p(ncomp), comp_m(ncomp);
    for (const Inst* Ip : act_p) comp_p[root_to_cid[ufind(ufind, var_id_map[Ip->conds[0].var_code])]].push_back(Ip);
    for (const Inst* Im : act_m) comp_m[root_to_cid[ufind(ufind, var_id_map[Im->conds[0].var_code])]].push_back(Im);

    int total_best = const_offset;
    int local_pos[600];
    for (int cid = 0; cid < ncomp; ++cid) {
        const auto& cv = comp_vars[cid];
        const auto& cp = comp_p[cid];
        const auto& cm = comp_m[cid];
        int cnv = (int)cv.size();
        for (int i = 0; i < cnv; ++i) local_pos[names[cv[i]]] = i;

        std::vector<std::vector<std::tuple<int, int, int>>> by_p(cnv), by_m(cnv);
        int init_p = 0;
        for (int t = 0; t < (int)cp.size(); ++t) {
            init_p += cp[t]->weight;
            for (const auto& c : cp[t]->conds) by_p[local_pos[c.var_code]].push_back({t, c.lo, c.hi});
        }
        std::vector<int> rem_m(cm.size(), 0);
        for (int t = 0; t < (int)cm.size(); ++t) {
            rem_m[t] = (int)cm[t]->conds.size();
            for (const auto& c : cm[t]->conds) by_m[local_pos[c.var_code]].push_back({t, c.lo, c.hi});
        }

        // Coarsen {5,6,7,8,9} to distinct truth-signature representatives per variable!
        std::vector<std::vector<int>> reps(cnv);
        for (int k = 0; k < cnv; ++k) {
            std::vector<std::vector<uint8_t>> sigs;
            for (int val : {9, 5, 6, 7, 8}) {
                std::vector<uint8_t> s;
                s.reserve(by_p[k].size() + by_m[k].size());
                for (auto [t, lo, hi] : by_p[k]) s.push_back((uint8_t)(lo <= val && val <= hi));
                for (auto [t, lo, hi] : by_m[k]) s.push_back((uint8_t)(lo <= val && val <= hi));
                bool dup = false;
                for (const auto& prev_s : sigs) if (prev_s == s) { dup = true; break; }
                if (!dup) { sigs.push_back(std::move(s)); reps[k].push_back(val); }
            }
        }

        std::vector<int> dead_p(cp.size(), 0), dead_m(cm.size(), 0);
        int cbest = -1000000000;
        auto rec = [&](auto& self, int k, int cur_p, int cur_sure_m) -> void {
            if (cur_p - cur_sure_m <= cbest) return;
            if (k == cnv) { cbest = cur_p - cur_sure_m; return; }
            for (int val : reps[k]) {
                int np = cur_p, nm = cur_sure_m;
                for (auto [t, lo, hi] : by_p[k]) {
                    if (!(lo <= val && val <= hi)) { if (dead_p[t] == 0) np -= cp[t]->weight; dead_p[t]++; }
                }
                for (auto [t, lo, hi] : by_m[k]) {
                    if (lo <= val && val <= hi) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += cm[t]->weight; }
                    else dead_m[t]++;
                }
                self(self, k + 1, np, nm);
                for (auto [t, lo, hi] : by_p[k]) if (!(lo <= val && val <= hi)) dead_p[t]--;
                for (auto [t, lo, hi] : by_m[k]) { if (lo <= val && val <= hi) rem_m[t]++; else dead_m[t]--; }
            }
        };
        rec(rec, 0, init_p, 0);
        total_best += (cbest == -1000000000) ? 0 : cbest;
    }
    return total_best;
}

struct KarpResult {
    int CP[5][5][5][5][5];
    int max_cp;
    long long P_num, Q_den;
    long long Phi[625];
    long long E_shift[5][5][5][5][5];
    long long emax_center[10];
    long long emax_all;
    int tail_d0;
};

static KarpResult solve_karp_potential(int scale_M, const std::vector<Part>& parts) {
    KarpResult kr{};
    kr.max_cp = -1000000;
    for (int a = 5; a <= 9; ++a)
    for (int b = 5; b <= 9; ++b)
    for (int c = 5; c <= 9; ++c)
    for (int d = 5; d <= 9; ++d)
    for (int e = 5; e <= 9; ++e) {
        int val = 0;
        if (c <= 8) {
            Window W(10, {a, b, c, d, e, 5, 5, 5, 5, 5});
            std::vector<Inst> plus_t, minus_t, pw2, mw2;
            build_ub_terms(W, parts, plus_t, minus_t);
            for (auto& I : plus_t) if (I.hub_w == 2) pw2.push_back(std::move(I));
            for (auto& I : minus_t) if (I.hub_w == 2) mw2.push_back(std::move(I));
            val = maxsat_signed(pw2, mw2);
        }
        kr.CP[a - 5][b - 5][c - 5][d - 5][e - 5] = val;
        kr.max_cp = std::max(kr.max_cp, val);
    }

    const int N = 625;
    const long long NEG_INF = -1000000000000000LL;
    std::vector<std::vector<long long>> dp(N + 1, std::vector<long long>(N, NEG_INF));
    for (int v = 0; v < N; ++v) dp[0][v] = 0;
    for (int k = 1; k <= N; ++k) {
        for (int x = 0; x < N; ++x) {
            if (dp[k - 1][x] == NEG_INF) continue;
            int a = (x / 125) % 5, b = (x / 25) % 5, c = (x / 5) % 5, d = x % 5;
            for (int e = 0; e < 5; ++e) {
                int y = b * 125 + c * 25 + d * 5 + e;
                long long w = kr.CP[a][b][c][d][e];
                if (dp[k - 1][x] + w > dp[k][y]) dp[k][y] = dp[k - 1][x] + w;
            }
        }
    }
    long long best_P = 0, best_Q = 1;
    bool has_v = false;
    for (int v = 0; v < N; ++v) {
        if (dp[N][v] == NEG_INF) continue;
        long long min_p = 0, min_q = 1;
        bool has_k = false;
        for (int k = 0; k < N; ++k) {
            if (dp[k][v] == NEG_INF) continue;
            long long p = dp[N][v] - dp[k][v], q = N - k;
            if (!has_k || p * min_q < min_p * q) { min_p = p; min_q = q; has_k = true; }
        }
        if (has_k && (!has_v || min_p * best_Q > best_P * min_q)) { best_P = min_p; best_Q = min_q; has_v = true; }
    }
    long long g = std::gcd(std::abs(best_P), best_Q);
    kr.P_num = best_P / g;
    kr.Q_den = best_Q / g;

    std::vector<long long> dist(N, 0);
    for (int iter = 0; iter <= N; ++iter) {
        bool changed = false;
        for (int x = 0; x < N; ++x) {
            int a = (x / 125) % 5, b = (x / 25) % 5, c = (x / 5) % 5, d = x % 5;
            for (int e = 0; e < 5; ++e) {
                int y = b * 125 + c * 25 + d * 5 + e;
                long long wp = kr.Q_den * (long long)kr.CP[a][b][c][d][e] - kr.P_num;
                if (dist[x] + wp > dist[y]) { assert(iter < N); dist[y] = dist[x] + wp; changed = true; }
            }
        }
        if (!changed) break;
    }
    for (int v = 0; v < N; ++v) kr.Phi[v] = -dist[v];
    kr.emax_all = NEG_INF;
    for (int c = 5; c <= 9; ++c) kr.emax_center[c] = NEG_INF;
    for (int a = 0; a < 5; ++a)
    for (int b = 0; b < 5; ++b)
    for (int c = 0; c < 5; ++c)
    for (int d = 0; d < 5; ++d)
    for (int e = 0; e < 5; ++e) {
        int x = a * 125 + b * 25 + c * 5 + d;
        int y = b * 125 + c * 25 + d * 5 + e;
        long long es = kr.Q_den * (long long)kr.CP[a][b][c][d][e] + kr.Phi[y] - kr.Phi[x];
        assert(es <= kr.P_num);
        kr.E_shift[a][b][c][d][e] = es;
        kr.emax_center[c + 5] = std::max(kr.emax_center[c + 5], es);
        kr.emax_all = std::max(kr.emax_all, es);
    }
    long long denom = (long long)scale_M * kr.Q_den - kr.P_num;
    if (denom <= 0) kr.tail_d0 = 999999;
    else {
        long long numer = 6LL * scale_M * kr.Q_den;
        kr.tail_d0 = std::max(9, (int)((numer + denom - 1) / denom));
    }
    return kr;
}

static std::vector<int> cyclic_canon(const std::vector<int>& w) {
    int d = (int)w.size();
    std::vector<int> best = w;
    for (int r = 1; r < d; ++r) {
        std::vector<int> rot(d);
        for (int i = 0; i < d; ++i) rot[i] = w[(i + r) % d];
        if (rot < best) best = std::move(rot);
    }
    return best;
}

static bool is_cyclic_canon(const std::vector<int>& w) {
    int d = (int)w.size();
    for (int r = 1; r < d; ++r) {
        for (int i = 0; i < d; ++i) {
            int a = w[(i + r) % d], b = w[i];
            if (a < b) return false;
            if (a > b) break;
        }
    }
    return true;
}

static std::vector<std::vector<int>> gen_all_cyclic_words(int d) {
    std::vector<std::vector<int>> out;
    std::vector<int> cur(d, 5);
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) {
            if (is_cyclic_canon(cur)) out.push_back(cur);
            return;
        }
        for (int v = 5; v <= 9; ++v) {
            if (k > 0 && v < cur[0]) continue;
            cur[k] = v;
            self(self, k + 1);
        }
    };
    rec(rec, 0);
    return out;
}

static std::vector<std::vector<int>> gen_cplus_cyclic_words_karp(int d, int scale_M, const KarpResult& kr) {
    std::vector<std::vector<int>> out;
    long long base_Q = (long long)scale_M * (6 - d) * kr.Q_den;
    std::vector<int> L(d, 0);
    auto partial_bound = [&](int k) {
        long long s = base_Q;
        for (int i = 0; i < d; ++i) {
            if (i - 2 >= 0 && i + 2 <= k - 1)
                s += kr.E_shift[L[i - 2] - 5][L[i - 1] - 5][L[i] - 5][L[i + 1] - 5][L[i + 2] - 5];
            else if (i <= k - 1) s += kr.emax_center[L[i]];
            else s += kr.emax_all;
        }
        return s;
    };
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) {
            if (!is_cyclic_canon(L)) return;
            long long cyc = (long long)scale_M * (6 - d);
            for (int i = 0; i < d; ++i) {
                cyc += kr.CP[L[(i + d - 2) % d] - 5][L[(i + d - 1) % d] - 5][L[i] - 5]
                            [L[(i + 1) % d] - 5][L[(i + 2) % d] - 5];
            }
            if (cyc > 0) out.push_back(L);
            return;
        }
        for (int v = 5; v <= 9; ++v) {
            if (k > 0 && v < L[0]) continue;
            L[k] = v;
            if (partial_bound(k + 1) > 0) self(self, k + 1);
        }
        L[k] = 0;
    };
    rec(rec, 0);
    return out;
}

static const int NEG_INF_CHARGE = -999999999;

static bool has_1ring_active_kill(int d, const std::vector<int>& link, const std::vector<Config>& one_ring_cfgs) {
    std::vector<int> hosts;
    std::unordered_map<int, int> host_deg;
    hosts.push_back(0);
    host_deg[0] = d;
    for (int i = 0; i < d; ++i) {
        if (link[i] <= 8) {
            hosts.push_back(1 + i);
            host_deg[1 + i] = link[i];
        }
    }
    int nh = (int)hosts.size();
    std::unordered_map<int, std::set<int>> adj_set;
    for (int h : hosts) adj_set[h] = {};
    auto add_e = [&](int a, int b) {
        if (a != b && host_deg.count(a) && host_deg.count(b)) {
            adj_set[a].insert(b);
            adj_set[b].insert(a);
        }
    };
    for (int i = 0; i < d; ++i) {
        add_e(0, 1 + i);
        add_e(1 + i, 1 + ((i + 1) % d));
    }
    std::unordered_map<int, std::vector<int>> adj_vec;
    for (auto& [h, st] : adj_set) adj_vec[h] = std::vector<int>(st.begin(), st.end());
    int hc[16] = {0};
    for (auto& [h, dg] : host_deg) if (dg < 16) hc[dg]++;

    for (const auto& cfg : one_ring_cfgs) {
        if (cfg.m > nh) continue;
        bool deg_ok = true;
        for (int dg = 5; dg <= cfg.max_deg; ++dg) if (cfg.dm_arr[dg] > hc[dg]) { deg_ok = false; break; }
        if (!deg_ok) continue;

        std::vector<int> phi(cfg.m, -1);
        std::set<int> used_h;
        auto rec = [&](auto& self, int k) -> bool {
            if (k == cfg.m) {
                int sg = 0;
                std::vector<int> shifts;
                return check_rot_ok(d, link, cfg, phi, sg, shifts);
            }
            int x = cfg.order[k];
            int anchor_nb = -1;
            for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                int y = cfg.order[prev_idx];
                if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y)) { anchor_nb = y; break; }
            }
            const std::vector<int>& cands = (anchor_nb == -1) ? hosts : adj_vec[phi[anchor_nb]];
            for (int t : cands) {
                if (used_h.count(t) || host_deg[t] != cfg.deg[x]) continue;
                bool ind_ok = true;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    bool in_E = std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y);
                    bool in_H = adj_set[t].count(phi[y]) > 0;
                    if (in_E != in_H) { ind_ok = false; break; }
                }
                if (!ind_ok) continue;
                phi[x] = t;
                used_h.insert(t);
                if (self(self, k + 1)) return true;
                used_h.erase(t);
                phi[x] = -1;
            }
            return false;
        };
        if (rec(rec, 0)) return true;
    }
    return false;
}

// Fast rule-only exact max Stage-A charge (zero graph search), plus exact Active pruning ONLY if rule_max > 0!
static int compute_fast_sound_max_bA(int d, const std::vector<int>& link, int scale_M,
                                     const std::vector<Part>& parts,
                                     const std::vector<Config>& active_cfgs,
                                     const std::vector<Config>& one_ring_cfgs) {
    if (has_1ring_active_kill(d, link, one_ring_cfgs)) return NEG_INF_CHARGE;

    Window W(d, link);
    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - d);

    // Ultra-fast 2-ball projection (strip >=300 conds from plus_t, drop minus_t with >=300 conds):
    // Sound upper bound on b_A with nv <= 14 (no 3-ring variables)!
    std::vector<Inst> p2b, m2b;
    std::set<int> rel2b;
    int p2b_sum = 0, m2b_sure = 0;
    bool any_has3 = false;
    for (const auto& I : plus_t) {
        Inst J = I;
        size_t orig_sz = J.conds.size();
        J.conds.erase(std::remove_if(J.conds.begin(), J.conds.end(), [](const Cond& c) { return c.var_code >= 300; }), J.conds.end());
        if (J.conds.size() != orig_sz) any_has3 = true;
        p2b_sum += J.weight;
        for (const auto& c : J.conds) rel2b.insert(c.var_code);
        p2b.push_back(std::move(J));
    }
    for (const auto& I : minus_t) {
        bool has3 = false;
        for (const auto& c : I.conds) if (c.var_code >= 300) { has3 = true; break; }
        if (has3) any_has3 = true;
        if (!has3) {
            if (I.conds.empty()) m2b_sure += I.weight;
            for (const auto& c : I.conds) rel2b.insert(c.var_code);
            m2b.push_back(I);
        }
    }
    if ((d <= 6 || d >= 9) && base + p2b_sum - m2b_sure <= 0) return base + p2b_sum - m2b_sure;
    if ((d == 7 || d == 8) && base + p2b_sum - m2b_sure <= -36) return base + p2b_sum - m2b_sure;
    {
        std::vector<Inst> all2b = p2b;
        all2b.insert(all2b.end(), m2b.begin(), m2b.end());
        std::vector<int> v2(rel2b.begin(), rel2b.end());
        std::sort(v2.begin(), v2.end(), [](int a, int b) { return site_key(a) < site_key(b); });
        int nv2 = (int)v2.size();
        if (nv2 == 0) {
            auto r0 = find_all_active_reqs(W, active_cfgs, &rel2b);
            for (const auto& r : r0) if (r.req.empty()) return NEG_INF_CHARGE;
            return base + p2b_sum - m2b_sure;
        }
        std::unordered_map<int, int> vp2;
        for (int k = 0; k < nv2; ++k) vp2[v2[k]] = k;
        std::vector<std::vector<std::vector<int>>> cl2(nv2), kp2(nv2), sm2(nv2), km2(nv2);
        for (int k = 0; k < nv2; ++k) {
            cl2[k] = classes_of(v2[k], all2b);
            int nb = (int)cl2[k].size();
            kp2[k].resize(nb); sm2[k].resize(nb); km2[k].resize(nb);
        }
        for (size_t t = 0; t < p2b.size(); ++t)
            for (const auto& cd : p2b[t].conds) {
                int k = vp2[cd.var_code];
                for (int b = 0; b < (int)cl2[k].size(); ++b)
                    if (!(cd.lo <= cl2[k][b][0] && cl2[k][b][0] <= cd.hi)) kp2[k][b].push_back((int)t);
            }
        std::vector<int> rm2(m2b.size());
        for (size_t t = 0; t < m2b.size(); ++t) {
            rm2[t] = (int)m2b[t].conds.size();
            for (const auto& cd : m2b[t].conds) {
                int k = vp2[cd.var_code];
                for (int b = 0; b < (int)cl2[k].size(); ++b) {
                    if (cd.lo <= cl2[k][b][0] && cl2[k][b][0] <= cd.hi) sm2[k][b].push_back((int)t);
                    else km2[k][b].push_back((int)t);
                }
            }
        }
        std::vector<int> dp2(p2b.size(), 0), dm2(m2b.size(), 0);
        int rmax2 = NEG_INF_CHARGE;
        auto dfs2 = [&](auto& s2, int dep, int cp, int cm) -> void {
            int u = base + cp - cm;
            if (u <= rmax2) return;
            if (dep == nv2) { rmax2 = u; return; }
            for (int b = 0; b < (int)cl2[dep].size(); ++b) {
                int np = cp, nm = cm;
                for (int t : kp2[dep][b]) { if (dp2[t] == 0) np -= p2b[t].weight; dp2[t]++; }
                for (int t : sm2[dep][b]) { rm2[t]--; if (rm2[t] == 0 && dm2[t] == 0) nm += m2b[t].weight; }
                for (int t : km2[dep][b]) dm2[t]++;
                s2(s2, dep + 1, np, nm);
                for (int t : kp2[dep][b]) dp2[t]--;
                for (int t : sm2[dep][b]) rm2[t]++;
                for (int t : km2[dep][b]) dm2[t]--;
            }
        };
        dfs2(dfs2, 0, p2b_sum, m2b_sure);
        if ((d <= 6 || d >= 9) && rmax2 <= 0) return rmax2;
        if ((d == 7 || d == 8) && rmax2 <= -30) return rmax2;

        // 2-ball Active-pruned exact max charge (unclamped for d<=8; 0-floor sound upper bound for d>=9)
        auto reqs2 = find_all_active_reqs(W, active_cfgs, &rel2b);
        for (const auto& r : reqs2) if (r.req.empty()) return NEG_INF_CHARGE;
        if (!reqs2.empty()) {
            int nr2 = (int)reqs2.size();
            std::vector<std::vector<std::vector<int>>> sr2(nv2), kr2(nv2);
            for (int k = 0; k < nv2; ++k) {
                sr2[k].resize(cl2[k].size());
                kr2[k].resize(cl2[k].size());
            }
            std::vector<int> rem_r2(nr2), dead_r2(nr2, 0);
            for (int r = 0; r < nr2; ++r) {
                rem_r2[r] = (int)reqs2[r].req.size();
                for (auto [vc, dg] : reqs2[r].req) {
                    int k = vp2.at(vc);
                    for (int b = 0; b < (int)cl2[k].size(); ++b) {
                        const auto& S = cl2[k][b];
                        if (S.size() == 1 && S[0] == dg) sr2[k][b].push_back(r);
                        else kr2[k][b].push_back(r);
                    }
                }
            }
            int best2_act = NEG_INF_CHARGE;
            int prune_floor2 = (d >= 9) ? 0 : NEG_INF_CHARGE;
            auto dfs2a = [&](auto& s2a, int dep, int cp, int cm) -> void {
                int u = base + cp - cm;
                if (u <= std::max(best2_act, prune_floor2)) return;
                for (int r = 0; r < nr2; ++r) if (dead_r2[r] == 0 && rem_r2[r] == 0) return;
                if (dep == nv2) { best2_act = u; return; }
                for (int b = 0; b < (int)cl2[dep].size(); ++b) {
                    int np = cp, nm = cm;
                    for (int t : kp2[dep][b]) { if (dp2[t] == 0) np -= p2b[t].weight; dp2[t]++; }
                    for (int t : sm2[dep][b]) { rm2[t]--; if (rm2[t] == 0 && dm2[t] == 0) nm += m2b[t].weight; }
                    for (int t : km2[dep][b]) dm2[t]++;
                    for (int r : sr2[dep][b]) rem_r2[r]--;
                    for (int r : kr2[dep][b]) dead_r2[r]++;
                    s2a(s2a, dep + 1, np, nm);
                    for (int t : kp2[dep][b]) dp2[t]--;
                    for (int t : sm2[dep][b]) rm2[t]++;
                    for (int t : km2[dep][b]) dm2[t]--;
                    for (int r : sr2[dep][b]) rem_r2[r]++;
                    for (int r : kr2[dep][b]) dead_r2[r]--;
                }
            };
            dfs2a(dfs2a, 0, p2b_sum, m2b_sure);
            if (d >= 9) {
                int res2 = (best2_act > 0) ? best2_act : 0;
                if (!any_has3 || res2 <= 0) return res2;
            } else {
                if (best2_act == NEG_INF_CHARGE) return NEG_INF_CHARGE;
                if (!any_has3) return best2_act;
                if (d <= 6 && best2_act <= 0) return best2_act;
                if ((d == 7 || d == 8) && best2_act <= -24) return best2_act;
            }
        } else {
            if (!any_has3) return rmax2;
            if ((d <= 6 || d >= 9) && rmax2 <= 0) return rmax2;
        }
    }

    std::vector<Inst> allc = plus_t;
    allc.insert(allc.end(), minus_t.begin(), minus_t.end());
    std::set<int> rel_set;
    for (const auto& I : allc) for (const auto& cd : I.conds) rel_set.insert(cd.var_code);

    if (rel_set.empty()) {
        int ip = 0, im = 0;
        for (const auto& x : plus_t) ip += x.weight;
        for (const auto& x : minus_t) im += x.weight;
        return base + ip - im;
    }

    std::vector<int> vars(rel_set.begin(), rel_set.end());
    std::sort(vars.begin(), vars.end(), [](int a, int b) { return site_key(a) < site_key(b); });
    int nv = (int)vars.size();
    std::unordered_map<int, int> vpos;
    for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

    std::vector<std::vector<std::vector<int>>> classes(nv);
    std::vector<std::vector<std::vector<int>>> killed_plus(nv), sat_minus(nv), killed_minus(nv);
    for (int k = 0; k < nv; ++k) {
        classes[k] = classes_of(vars[k], allc);
        int nb = (int)classes[k].size();
        killed_plus[k].resize(nb);
        sat_minus[k].resize(nb);
        killed_minus[k].resize(nb);
    }

    int init_p = 0, init_sure_m = 0;
    for (size_t t = 0; t < plus_t.size(); ++t) {
        init_p += plus_t[t].weight;
        for (const auto& cd : plus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (!(cd.lo <= rep && rep <= cd.hi)) killed_plus[k][b].push_back((int)t);
            }
        }
    }
    std::vector<int> rem_m(minus_t.size());
    for (size_t t = 0; t < minus_t.size(); ++t) {
        rem_m[t] = (int)minus_t[t].conds.size();
        if (rem_m[t] == 0) init_sure_m += minus_t[t].weight;
        for (const auto& cd : minus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (cd.lo <= rep && rep <= cd.hi) sat_minus[k][b].push_back((int)t);
                else killed_minus[k][b].push_back((int)t);
            }
        }
    }

    int ub0 = base + init_p - init_sure_m;
    std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);

    // Pass 1: Fast rule-only max b_A (takes microseconds, zero graph search!)
    int rule_max = NEG_INF_CHARGE;
    auto dfs_rule = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        int ub = base + cur_p - cur_m;
        if (ub <= rule_max) return;
        if (depth == nv) { rule_max = ub; return; }
        int nb = (int)classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : killed_plus[depth][b]) { if (dead_p[t] == 0) np -= plus_t[t].weight; dead_p[t]++; }
            for (int t : sat_minus[depth][b]) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_t[t].weight; }
            for (int t : killed_minus[depth][b]) dead_m[t]++;
            self(self, depth + 1, np, nm);
            for (int t : killed_plus[depth][b]) dead_p[t]--;
            for (int t : sat_minus[depth][b]) rem_m[t]++;
            for (int t : killed_minus[depth][b]) dead_m[t]--;
        }
    };
    (void)ub0;
    dfs_rule(dfs_rule, 0, init_p, init_sure_m);
    if ((d <= 6 || d >= 9) && rule_max <= 0) return rule_max;
    if ((d == 7 || d == 8) && rule_max <= -30) return rule_max;

    // Pass 2: Full 3-ball + 2-ring Active config search (unclamped for d<=8; 0-floor sound upper bound for d>=9)
    auto reqs = find_all_active_reqs(W, active_cfgs, &rel_set);
    for (const auto& r : reqs) if (r.req.empty()) return NEG_INF_CHARGE;
    if (reqs.empty()) return rule_max;

    int nr = (int)reqs.size();
    std::vector<std::vector<std::vector<int>>> sat_req(nv), killed_req(nv);
    for (int k = 0; k < nv; ++k) {
        int nb = (int)classes[k].size();
        sat_req[k].resize(nb);
        killed_req[k].resize(nb);
    }
    std::vector<int> rem_r(nr), dead_r(nr, 0);
    for (int r = 0; r < nr; ++r) {
        rem_r[r] = (int)reqs[r].req.size();
        for (auto [vc, dg] : reqs[r].req) {
            int k = vpos.at(vc);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                const auto& S = classes[k][b];
                if (S.size() == 1 && S[0] == dg) sat_req[k][b].push_back(r);
                else killed_req[k][b].push_back(r);
            }
        }
    }

    int best_ub = NEG_INF_CHARGE;
    int prune_floor = (d >= 9) ? 0 : NEG_INF_CHARGE;
    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        int ub = base + cur_p - cur_m;
        if (ub <= std::max(best_ub, prune_floor)) return;
        for (int r = 0; r < nr; ++r) {
            if (dead_r[r] == 0 && rem_r[r] == 0) return;
        }
        if (depth == nv) {
            best_ub = ub;
            return;
        }
        int nb = (int)classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : killed_plus[depth][b]) { if (dead_p[t] == 0) np -= plus_t[t].weight; dead_p[t]++; }
            for (int t : sat_minus[depth][b]) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_t[t].weight; }
            for (int t : killed_minus[depth][b]) dead_m[t]++;
            for (int r : sat_req[depth][b]) rem_r[r]--;
            for (int r : killed_req[depth][b]) dead_r[r]++;

            self(self, depth + 1, np, nm);

            for (int t : killed_plus[depth][b]) dead_p[t]--;
            for (int t : sat_minus[depth][b]) rem_m[t]++;
            for (int t : killed_minus[depth][b]) dead_m[t]--;
            for (int r : sat_req[depth][b]) rem_r[r]++;
            for (int r : killed_req[depth][b]) dead_r[r]--;
        }
    };
    dfs(dfs, 0, init_p, init_sure_m);
    if (d >= 9) return (best_ub > 0) ? best_ub : 0;
    return best_ub;
}

static long long encode_word(const std::vector<int>& w) {
    long long h = w.size();
    for (int x : w) h = h * 6 + (x - 4);
    return h;
}

static long long encode_cyclic_canon_arr(const int* w, int d) {
    int best_r = 0;
    for (int r = 1; r < d; ++r) {
        for (int i = 0; i < d; ++i) {
            int a = w[(i + r) % d], b = w[(i + best_r) % d];
            if (a < b) { best_r = r; break; }
            if (a > b) break;
        }
    }
    long long h = d;
    for (int i = 0; i < d; ++i) h = h * 6 + (w[(i + best_r) % d] - 4);
    return h;
}

static int encode_arc4(int a, int b, int c, int d) {
    return (((a - 5) * 5 + (b - 5)) * 5 + (c - 5)) * 5 + (d - 5);
}
static int encode_arc3(int a, int b, int c) {
    return ((a - 5) * 5 + (b - 5)) * 5 + (c - 5);
}
static int encode_arc2(int a, int b) {
    return (a - 5) * 5 + (b - 5);
}

int main(int argc, char** argv) {
    std::string pool_path = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt";
    std::string rules_path = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt";
    std::string active_path = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_pass_swaps.txt";
    std::string out_json = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/switchback/cert_diag.json";
    std::string cache_path = "";
    std::string d58_cache_path = "";
    int n_threads = 10;
    int max_word_fails = 64;
    double alpha_k3 = 0.35; // Fixed global budget fraction reserved for R_3 dart absorption on closed S^2

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (arg == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (arg == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_json = argv[++i];
        else if (arg == "--cache" && i + 1 < argc) cache_path = argv[++i];
        else if (arg == "--d58-cache" && i + 1 < argc) d58_cache_path = argv[++i];
        else if (arg == "--max-word-fails" && i + 1 < argc) max_word_fails = std::max(1, std::stoi(argv[++i]));
        else if (arg == "--threads" && i + 1 < argc) n_threads = std::max(1, std::stoi(argv[++i]));
        else if (arg == "--alpha-k3" && i + 1 < argc) alpha_k3 = std::stod(argv[++i]);
    }

    auto t_start = std::chrono::steady_clock::now();
    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool_path");
    std::string hdr;
    int scale_M = 10, nparts = 0;
    fpool >> hdr >> scale_M >> hdr >> nparts;
    std::vector<Part> parts(nparts);
    for (int i = 0; i < nparts; ++i) {
        fpool >> parts[i].tag >> parts[i].n >> parts[i].weight;
        parts[i].subs.resize(parts[i].n);
        for (int j = 0; j < parts[i].n; ++j) {
            int nf = 0;
            fpool >> parts[i].subs[j].sp.lo >> parts[i].subs[j].sp.hi
                  >> parts[i].subs[j].hat.lo >> parts[i].subs[j].hat.hi >> nf;
            parts[i].subs[j].fans.resize(nf);
            for (int f = 0; f < nf; ++f) fpool >> parts[i].subs[j].fans[f].lo >> parts[i].subs[j].fans[f].hi;
        }
    }
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        Config& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m); c.ring_set.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0; fpool >> g; c.deg[u] = g;
            if (g < 16) c.dm_arr[g]++; else c.dm_arr[15]++;
            c.max_deg = std::max(c.max_deg, std::min(g, 15));
            c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        compute_search_order(c);
    }

    if (!rules_path.empty()) {
        std::ifstream fr(rules_path);
        assert(fr && "Cannot open rules_path");
        fr >> hdr >> scale_M >> hdr >> nparts;
        assert(hdr == "PARTS");
        parts.assign(nparts, Part{});
        for (int i = 0; i < nparts; ++i) {
            fr >> parts[i].tag >> parts[i].n >> parts[i].weight;
            parts[i].subs.resize(parts[i].n);
            for (int j = 0; j < parts[i].n; ++j) {
                int nf = 0;
                fr >> parts[i].subs[j].sp.lo >> parts[i].subs[j].sp.hi
                   >> parts[i].subs[j].hat.lo >> parts[i].subs[j].hat.hi >> nf;
                parts[i].subs[j].fans.resize(nf);
                for (int f = 0; f < nf; ++f) fr >> parts[i].subs[j].fans[f].lo >> parts[i].subs[j].fans[f].hi;
            }
        }
    }

    std::set<int> active_set;
    {
        std::ifstream fa(active_path);
        assert(fa && "Cannot open active_path");
        int cid; while (fa >> cid) active_set.insert(cid);
    }
    std::vector<Config> active_cfgs, one_ring_cfgs;
    for (const auto& c : all_cfgs) {
        if (active_set.count(c.id)) {
            active_cfgs.push_back(c);
            if (c.m <= 11) one_ring_cfgs.push_back(c);
        }
    }

    KarpResult kr = solve_karp_potential(scale_M, parts);
    int d_max = std::max(17, kr.tail_d0 - 1);
    std::cout << "[Stage 0] Loaded C=" << active_cfgs.size() << " (1ring=" << one_ring_cfgs.size() << ") R=" << parts.size()
              << " scale=" << scale_M << " max_cp=" << kr.max_cp
              << " lambda*=" << kr.P_num << "/" << kr.Q_den << " tail_d0=" << kr.tail_d0 << std::endl;
    assert(kr.tail_d0 <= 30 && "Karp tail_d0 > 30!");

    std::unordered_map<long long, int> exact_M_map;
    std::vector<std::pair<int, std::vector<int>>> ovf_words; // All cyclic words with M*(d, link) > 0!

    bool loaded_cache = false;
    if (!cache_path.empty()) {
        std::ifstream fcin(cache_path, std::ios::binary);
        if (fcin) {
            uint64_t magic = 0, n_map = 0, n_ovf_c = 0;
            fcin.read(reinterpret_cast<char*>(&magic), sizeof(magic));
            if (magic == 0x5357424B43414348ULL) {
                fcin.read(reinterpret_cast<char*>(&n_map), sizeof(n_map));
                exact_M_map.reserve(n_map * 2);
                for (uint64_t i = 0; i < n_map; ++i) {
                    long long k = 0; int v = 0;
                    fcin.read(reinterpret_cast<char*>(&k), sizeof(k));
                    fcin.read(reinterpret_cast<char*>(&v), sizeof(v));
                    exact_M_map[k] = v;
                }
                fcin.read(reinterpret_cast<char*>(&n_ovf_c), sizeof(n_ovf_c));
                ovf_words.resize(n_ovf_c);
                for (uint64_t i = 0; i < n_ovf_c; ++i) {
                    int d = 0, sz = 0;
                    fcin.read(reinterpret_cast<char*>(&d), sizeof(d));
                    fcin.read(reinterpret_cast<char*>(&sz), sizeof(sz));
                    std::vector<int> w(sz);
                    fcin.read(reinterpret_cast<char*>(w.data()), sz * sizeof(int));
                    ovf_words[i] = {d, std::move(w)};
                }
                loaded_cache = true;
                std::cout << "[Stage 1] Loaded M* cache (" << n_map << " words, " << n_ovf_c << " ovf words) from " << cache_path << std::endl;
            }
        }
    }

    int d_start = 5;
    if (!loaded_cache && !d58_cache_path.empty()) {
        std::ifstream fcin(d58_cache_path, std::ios::binary);
        if (fcin) {
            uint64_t magic = 0, n_map = 0, n_ovf_c = 0;
            fcin.read(reinterpret_cast<char*>(&magic), sizeof(magic));
            if (magic == 0x5357424B43414348ULL) {
                fcin.read(reinterpret_cast<char*>(&n_map), sizeof(n_map));
                exact_M_map.reserve(n_map * 2);
                uint64_t kept = 0;
                for (uint64_t i = 0; i < n_map; ++i) {
                    long long k = 0; int v = 0;
                    fcin.read(reinterpret_cast<char*>(&k), sizeof(k));
                    fcin.read(reinterpret_cast<char*>(&v), sizeof(v));
                    int kd = (int)(k & 31LL);
                    if (kd <= 8) { exact_M_map[k] = v; kept++; }
                }
                fcin.read(reinterpret_cast<char*>(&n_ovf_c), sizeof(n_ovf_c));
                for (uint64_t i = 0; i < n_ovf_c; ++i) {
                    int d = 0, sz = 0;
                    fcin.read(reinterpret_cast<char*>(&d), sizeof(d));
                    fcin.read(reinterpret_cast<char*>(&sz), sizeof(sz));
                    std::vector<int> w(sz);
                    fcin.read(reinterpret_cast<char*>(w.data()), sz * sizeof(int));
                    if (d <= 8) ovf_words.push_back({d, std::move(w)});
                }
                d_start = 9;
                std::cout << "[Stage 1] Loaded d=5..8 M* cache (" << kept << " words, " << ovf_words.size() << " d<=8 ovf) from " << d58_cache_path << std::endl;
            }
        }
    }

    if (!loaded_cache) {
        for (int d = d_start; d <= d_max; ++d) {
            auto td0 = std::chrono::steady_clock::now();
            std::vector<std::vector<int>> words = (d <= 10) ? gen_all_cyclic_words(d)
                                                            : gen_cplus_cyclic_words_karp(d, scale_M, kr);
            int nw = (int)words.size();
            std::vector<int> vals(nw, NEG_INF_CHARGE);
            std::atomic<int> next_i{0};

            auto worker = [&]() {
                while (true) {
                    int i = next_i.fetch_add(1);
                    if (i >= nw) break;
                    const auto& L = words[i];
                    if (d == 9 || d == 10) {
                        int cyc = scale_M * (6 - d);
                        for (int k = 0; k < d; ++k)
                            cyc += kr.CP[L[(k + d - 2) % d] - 5][L[(k + d - 1) % d] - 5][L[k] - 5][L[(k + 1) % d] - 5][L[(k + 2) % d] - 5];
                        if (cyc <= 0) {
                            vals[i] = cyc; // Sound upper bound <= 0 in O(1) without 1-ring search!
                            continue;
                        }
                    }
                    vals[i] = compute_fast_sound_max_bA(d, L, scale_M, parts, active_cfgs, one_ring_cfgs);
                }
            };
            std::vector<std::thread> ths;
            for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
            for (auto& th : ths) th.join();

            int n_ovf = 0;
            for (int i = 0; i < nw; ++i) {
                if (d <= 10) exact_M_map[encode_word(words[i])] = vals[i];
                if (vals[i] > 0) {
                    n_ovf++;
                    ovf_words.push_back({d, words[i]});
                }
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - td0).count();
            std::cout << "  [M* d=" << std::setw(2) << d << "] cyclic_words=" << std::setw(7) << nw
                      << " | ovf_cyclic_words=" << std::setw(5) << n_ovf << " | " << std::fixed << std::setprecision(2) << dt << "s" << std::endl;
        }
        if (!cache_path.empty()) {
            std::ofstream fcout(cache_path, std::ios::binary);
            if (fcout) {
                uint64_t magic = 0x5357424B43414348ULL;
                uint64_t n_map = exact_M_map.size(), n_ovf_c = ovf_words.size();
                fcout.write(reinterpret_cast<const char*>(&magic), sizeof(magic));
                fcout.write(reinterpret_cast<const char*>(&n_map), sizeof(n_map));
                for (const auto& [k, v] : exact_M_map) {
                    fcout.write(reinterpret_cast<const char*>(&k), sizeof(k));
                    fcout.write(reinterpret_cast<const char*>(&v), sizeof(v));
                }
                fcout.write(reinterpret_cast<const char*>(&n_ovf_c), sizeof(n_ovf_c));
                for (const auto& [d, w] : ovf_words) {
                    int sz = (int)w.size();
                    fcout.write(reinterpret_cast<const char*>(&d), sizeof(d));
                    fcout.write(reinterpret_cast<const char*>(&sz), sizeof(sz));
                    fcout.write(reinterpret_cast<const char*>(w.data()), sz * sizeof(int));
                }
            }
        }
    }

    // Build overflow compatibility tables:
    // Every v' in V_ovf has degree d' in ovf_degs; if d' >= 9, its encoded degree in neighbors' links is 9!
    bool ovf_has_enc_deg[10] = {false};
    bool ovf_arc4[10][625] = {{false}}; // [enc_deg][arc4]
    bool ovf_arc3[10][125] = {{false}}; // [enc_deg][arc3]
    bool ovf_arc2[10][25]  = {{false}}; // [enc_deg][arc2]
    std::unordered_set<long long> ovf_exact_canon;
    for (const auto& [d, w] : ovf_words) {
        int ed = std::min(d, 9);
        ovf_has_enc_deg[ed] = true;
        ovf_exact_canon.insert(encode_word(w));
        for (int r = 0; r < d; ++r) {
            int a = w[r], b = w[(r + 1) % d], c = w[(r + 2) % d], e = w[(r + 3) % d];
            ovf_arc4[ed][encode_arc4(a, b, c, e)] = true;
            ovf_arc3[ed][encode_arc3(a, b, c)] = true;
            ovf_arc2[ed][encode_arc2(a, b)] = true;
        }
    }

    // Step 2: Build exact worst-case upper bound on b_A(u) for D >= 11 given any 4-arc, 3-arc, or 2-arc!
    // Using 625-state de Bruijn graph of CP[a][b][c][d][e]:
    // Around a cycle of length D >= 11: L[0..D-1], state_t = (L[t], L[t+1], L[t+2], L[t+3]),
    // edge state_t -> state_{t+1} has weight CP[L[t]][L[t+1]][L[t+2]][L[t+3]][L[t+4]] (which is spoke L[t+2]!).
    // For D >= 11..16 we compute exact cycle max; for D >= 17, kr.tail_d0 <= 17 gives <= scale_M*(6-17) + 17*P/Q <= -48!
    int d11plus_arc4_max[625];
    int d11plus_arc3_max[125];
    int d11plus_arc2_max[25];
    for (int i = 0; i < 625; ++i) d11plus_arc4_max[i] = NEG_INF_CHARGE;
    for (int i = 0; i < 125; ++i) d11plus_arc3_max[i] = NEG_INF_CHARGE;
    for (int i = 0; i < 25; ++i) d11plus_arc2_max[i] = NEG_INF_CHARGE;

    int tail17_ub = (int)std::floor((double)scale_M * (6 - 17) + 17.0 * (double)kr.P_num / (double)kr.Q_den);
    for (int x0 = 0; x0 < 625; ++x0) {
        // Run 16 steps from x0
        const int N = 625;
        std::vector<int> cur(N, NEG_INF_CHARGE), nxt(N, NEG_INF_CHARGE);
        cur[x0] = 0;
        int best_ge11 = tail17_ub;
        for (int step = 1; step <= 16; ++step) {
            std::fill(nxt.begin(), nxt.end(), NEG_INF_CHARGE);
            for (int x = 0; x < N; ++x) {
                if (cur[x] == NEG_INF_CHARGE) continue;
                int a = (x / 125) % 5, b = (x / 25) % 5, c = (x / 5) % 5, d = x % 5;
                for (int e = 0; e < 5; ++e) {
                    int y = b * 125 + c * 25 + d * 5 + e;
                    int w = kr.CP[a][b][c][d][e];
                    if (cur[x] + w > nxt[y]) nxt[y] = cur[x] + w;
                }
            }
            cur.swap(nxt);
            if (step >= 11 && cur[x0] > NEG_INF_CHARGE / 2) {
                int val = scale_M * (6 - step) + cur[x0];
                if (val > best_ge11) best_ge11 = val;
            }
        }
        d11plus_arc4_max[x0] = best_ge11;
        int a = (x0 / 125) % 5 + 5, b = (x0 / 25) % 5 + 5, c = (x0 / 5) % 5 + 5;
        int a3 = encode_arc3(a, b, c);
        int a2 = encode_arc2(a, b);
        d11plus_arc3_max[a3] = std::max(d11plus_arc3_max[a3], best_ge11);
        d11plus_arc2_max[a2] = std::max(d11plus_arc2_max[a2], best_ge11);
    }

    // Step 3: For every cyclic word (d_u, link_u) of d_u = 5..10, compute:
    //   - slack_unpart = max(0, -M*(d_u, link_u))
    //   - m1_bound(d_u, link_u) = max number of 1-ring spokes of u that can be in V_ovf
    //   - m2_bound(d_u, link_u) = max number of (1-ring spokes + 2-ring vertices via deg<=8 spokes) of u in V_ovf!
    // Wait: let's compute m2_bound(d_u, link_u) conservatively & tightly from link_u:
    //   - 1-ring spoke j is eligible for V_ovf iff ovf_has_enc_deg[link_u[j]] AND ovf_arc3[link_u[j]][(link_u[j+1], min(d_u,9), link_u[j-1])]!
    //   - shared 2-ring s_j (between spoke j and spoke j+1, reachable via deg<=8 spoke iff link_u[j]<=8 or link_u[j+1]<=8):
    //     s_j has 2-arc (link_u[j+1], link_u[j]) in its CCW link! Eligible iff exists ed with ovf_has_enc_deg[ed] and ovf_arc2[ed][(link_u[j+1], link_u[j])]!
    //   - private 2-ring p_{j,q} on a deg<=8 spoke j (link_u[j] in {6,7,8}):
    //     has link_u[j] in its link! Wait: can p_{j,q} ALSO be constrained inside B_2(u)?
    //     Even simpler: let's check BOTH this O(1) word-level m2_bound AND exact leaf-level m2_bound!
    // Let's build fast lookup tables indexed by (enc_deg_u in 5..9, arc4 / arc3 / arc2):
    //   min_unpart_arc4[ed][625], min_part2_arc4[ed][625], alive_arc4[ed][625]
    //   min_unpart_arc3[ed][125], min_part2_arc3[ed][125], alive_arc3[ed][125]
    //   min_dart3_arc3[ed][125], min_dart3_arc2[ed][25] (for k=3 3-ring vertices!)

    double min_unpart_arc4[10][625], min_part2_arc4[10][625];
    double min_unpart_arc3[10][125], min_part2_arc3[10][125];
    double min_dart3_arc3[10][125], min_dart3_arc2[10][25];
    bool alive_arc4[10][625] = {{false}}, alive_arc3[10][125] = {{false}}, alive_arc2[10][25] = {{false}};

    for (int ed = 5; ed <= 9; ++ed) {
        for (int i = 0; i < 625; ++i) min_unpart_arc4[ed][i] = min_part2_arc4[ed][i] = 1e18;
        for (int i = 0; i < 125; ++i) min_unpart_arc3[ed][i] = min_part2_arc3[ed][i] = min_dart3_arc3[ed][i] = 1e18;
        for (int i = 0; i < 25; ++i)  min_dart3_arc2[ed][i] = 1e18;
    }

    auto word_m2_upper_arr = [&](int d_u, const int* L) -> int {
        int m = 0;
        int edu = std::min(d_u, 9);
        for (int j = 0; j < d_u; ++j) {
            int lj = L[j];
            int lprev = L[(j + d_u - 1) % d_u];
            int lnxt  = L[(j + 1) % d_u];
            if (ovf_has_enc_deg[lj] && ovf_arc3[lj][encode_arc3(lnxt, edu, lprev)]) m++;
            if (lj <= 8 || lnxt <= 8) {
                bool sj_can = false;
                for (int ed = 5; ed <= 9; ++ed) {
                    if (ovf_has_enc_deg[ed] && ovf_arc2[ed][encode_arc2(lnxt, lj)]) { sj_can = true; break; }
                }
                if (sj_can) m++;
            }
            if (6 <= lj && lj <= 8) {
                bool pj_can = false;
                for (int ed = 5; ed <= 9; ++ed) {
                    if (!ovf_has_enc_deg[ed]) continue;
                    for (int b = 5; b <= 9; ++b)
                        if (ovf_arc2[ed][encode_arc2(lj, b)]) { pj_can = true; break; }
                }
                if (pj_can) m += (lj - 5);
            }
        }
        return std::max(1, m);
    };
    auto word_m2_upper = [&](int d_u, const std::vector<int>& L) -> int {
        return word_m2_upper_arr(d_u, L.data());
    };

    // Populate arc tables from all Active-free words of d_u = 5..10 + D >= 11!
    for (int d_u = 5; d_u <= 10; ++d_u) {
        int ed = std::min(d_u, 9);
        auto words = gen_all_cyclic_words(d_u);
        for (const auto& w : words) {
            int mb = exact_M_map.at(encode_word(w));
            if (mb == NEG_INF_CHARGE) continue; // Killed by Active!
            double s_unp = (mb < 0) ? (double)(-mb) : 0.0;
            int m2u = word_m2_upper(d_u, w);
            double s_p2 = s_unp / (double)m2u;
            // For k=3 dart quota: each incoming dart (r -> z) gets (-b_A(z)) / (d_z * max_m2_of_relay_r)
            // Wait: if we divide by d_u here, and at the relay r in R_2(v) divide by m1_bound(r) (number of V_ovf neighbors of r, which is <= d_r!),
            // let's check: sum_{v' in V_ovf} f^{(v')}(r -> z) <= m1(r) * cap(v' -> r -> z)!
            // Even cleaner: if each hub v in V_ovf sends at most cap_dart3(z) := (-b_A(z)) / (d_u * m3_per_dart) along dart (r -> z),
            // how many hubs v' in V_ovf can use THE SAME DART (r -> z) in 3 hops (v' -> w' -> r -> z)?
            // That's literally |V_ovf \cap B_2(r)| <= m2_upper(r)!!
            // Let's double check that! Fix directed dart (r -> z). Which hubs v' in V_ovf can send flow along (r -> z) in <= 3 hops?
            // Any path of length <= 3 ending with dart (r -> z) has prefix of length <= 2 ending at r!
            // So v' MUST lie in V_ovf \cap B_2(r)!!
            // Therefore, the number of hubs v' in V_ovf that can EVER use directed dart (r -> z) is AT MOST m2_upper(r)!!
            // And z has ONLY d_z incoming darts (r -> z)!
            // So if hub v' uses at most [ (-b_A(z)) / d_z ] / m2_upper(r) on dart (r -> z), then:
            //   sum_{r in N_1(z)} sum_{v' in V_ovf \cap B_2(r)} flow^{(v')}(r -> z)
            //     <= sum_{r in N_1(z)} m2_upper(r) * [ (-b_A(z)) / (d_z * m2_upper(r)) ]
            //     = sum_{r in N_1(z)} (-b_A(z)) / d_z = -b_A(z)!!
            // THAT IS 100% EXACT, ZERO-GAP, AND IMMUNE TO ALL 6-CYCLE IDENTIFICATIONS IN R_3(v)!!
            double s_per_dart_z = s_unp / (double)d_u;

            for (int r = 0; r < d_u; ++r) {
                int a = w[r], b = w[(r + 1) % d_u], c = w[(r + 2) % d_u], e = w[(r + 3) % d_u];
                int k4 = encode_arc4(a, b, c, e);
                int k3 = encode_arc3(a, b, c);
                int k2 = encode_arc2(a, b);
                alive_arc4[ed][k4] = true;
                alive_arc3[ed][k3] = true;
                alive_arc2[ed][k2] = true;
                min_unpart_arc4[ed][k4] = std::min(min_unpart_arc4[ed][k4], s_unp);
                min_part2_arc4[ed][k4]  = std::min(min_part2_arc4[ed][k4], s_p2);
                min_unpart_arc3[ed][k3] = std::min(min_unpart_arc3[ed][k3], s_unp);
                min_part2_arc3[ed][k3]  = std::min(min_part2_arc3[ed][k3], s_p2);
                min_dart3_arc3[ed][k3]  = std::min(min_dart3_arc3[ed][k3], s_per_dart_z);
                min_dart3_arc2[ed][k2]  = std::min(min_dart3_arc2[ed][k2], s_per_dart_z);
            }
        }
    }
    // Also incorporate D >= 11 into ed = 9!
    // For D >= 11: max b_A <= d11plus_arc4_max[k4]. And what is m2_upper for D >= 11?
    // Notice each spoke of u (deg D) contributes at most: 1 (if L_j=9) + 1 (for s_j) + 3 (if L_j=8) <= 4 to m2_upper, i.e. m2_upper <= 4 * D!
    // For D >= 11, let's check max_{D >= 11}: since for D >= 11, b_A <= scale_M*(6-D) + D*36 = 360 - 24*D (at scale 60),
    // (-b_A) / (4*D) >= (24*D - 360) / (4*D) = 6 - 90/D, which is MINIMIZED at D = 11 (or exact DP step D in 11..16)!
    {
        const int N = 625;
        for (int x0 = 0; x0 < N; ++x0) {
            int a = (x0 / 125) % 5 + 5, b = (x0 / 25) % 5 + 5, c = (x0 / 5) % 5 + 5, d = x0 % 5 + 5;
            int k4 = encode_arc4(a, b, c, d);
            int k3 = encode_arc3(a, b, c);
            int k2 = encode_arc2(a, b);
            alive_arc4[9][k4] = true; alive_arc3[9][k3] = true; alive_arc2[9][k2] = true;

            std::vector<int> cur(N, NEG_INF_CHARGE), nxt(N, NEG_INF_CHARGE);
            cur[x0] = 0;
            for (int step = 1; step <= 17; ++step) {
                std::fill(nxt.begin(), nxt.end(), NEG_INF_CHARGE);
                for (int x = 0; x < N; ++x) {
                    if (cur[x] == NEG_INF_CHARGE) continue;
                    int xa = (x / 125) % 5, xb = (x / 25) % 5, xc = (x / 5) % 5, xd = x % 5;
                    for (int xe = 0; xe < 5; ++xe) {
                        int y = xb * 125 + xc * 25 + xd * 5 + xe;
                        int w = kr.CP[xa][xb][xc][xd][xe];
                        if (cur[x] + w > nxt[y]) nxt[y] = cur[x] + w;
                    }
                }
                cur.swap(nxt);
                if (step >= 11 && cur[x0] > NEG_INF_CHARGE / 2) {
                    int ub = scale_M * (6 - step) + cur[x0];
                    double s_unp = (ub < 0) ? (double)(-ub) : 0.0;
                    double s_p2  = s_unp / (double)(4 * step);
                    double s_d3  = s_unp / (double)step;
                    min_unpart_arc4[9][k4] = std::min(min_unpart_arc4[9][k4], s_unp);
                    min_part2_arc4[9][k4]  = std::min(min_part2_arc4[9][k4], s_p2);
                    min_unpart_arc3[9][k3] = std::min(min_unpart_arc3[9][k3], s_unp);
                    min_part2_arc3[9][k3]  = std::min(min_part2_arc3[9][k3], s_p2);
                    min_dart3_arc3[9][k3]  = std::min(min_dart3_arc3[9][k3], s_d3);
                    min_dart3_arc2[9][k2]  = std::min(min_dart3_arc2[9][k2], s_d3);
                }
            }
            // Tail D >= 18: ub <= scale_M*(6-D) + D*P/Q => (-ub) >= D*(scale_M - P/Q) - 6*scale_M,
            // (-ub)/D >= (scale_M - P/Q) - 6*scale_M/D, increasing in D, so D=18 is minimum!
            double ub18 = (double)scale_M * (6 - 18) + 18.0 * (double)kr.P_num / (double)kr.Q_den;
            double s_unp18 = std::max(0.0, -ub18);
            min_unpart_arc4[9][k4] = std::min(min_unpart_arc4[9][k4], s_unp18);
            min_part2_arc4[9][k4]  = std::min(min_part2_arc4[9][k4], s_unp18 / (4.0 * 18.0));
            min_unpart_arc3[9][k3] = std::min(min_unpart_arc3[9][k3], s_unp18);
            min_part2_arc3[9][k3]  = std::min(min_part2_arc3[9][k3], s_unp18 / (4.0 * 18.0));
            min_dart3_arc3[9][k3]  = std::min(min_dart3_arc3[9][k3], s_unp18 / 18.0);
            min_dart3_arc2[9][k2]  = std::min(min_dart3_arc2[9][k2], s_unp18 / 18.0);
        }
    }

    // Step 3b: Precompute exact joint (r_t + outer R_3) combined k=2/k=3 lower bounds min_comb3_arc3/4!
    std::vector<std::vector<bool>> alive_comb3_arc3(10, std::vector<bool>(125, false));
    std::vector<std::vector<bool>> alive_comb3_arc4(10, std::vector<bool>(625, false));
    std::vector<std::vector<double>> min_comb3_arc3(10, std::vector<double>(125, 1e18));
    std::vector<std::vector<double>> min_comb3_arc4(10, std::vector<double>(625, 1e18));
    {
        for (int dr = 5; dr <= 8; ++dr) {
            int n_out3 = dr - 3;
            int tot_m3 = 1;
            for (int q = 0; q < n_out3; ++q) tot_m3 *= 5;
            std::vector<int> full_lr(dr);
            for (int k3 = 0; k3 < 125; ++k3) {
                if (!alive_arc3[dr][k3]) continue;
                full_lr[0] = (k3 / 25) % 5 + 5;
                full_lr[1] = (k3 / 5) % 5 + 5;
                full_lr[2] = (k3 % 5) + 5;
                for (int mask = 0; mask < tot_m3; ++mask) {
                    int tmp = mask;
                    for (int q = 0; q < n_out3; ++q) { full_lr[3 + q] = 5 + (tmp % 5); tmp /= 5; }
                    int mb_r = exact_M_map.at(encode_word(cyclic_canon(full_lr)));
                    if (mb_r == NEG_INF_CHARGE) continue;
                    bool ok_o = true;
                    double raw_d3 = 0.0;
                    for (int oi = 0; oi < n_out3; ++oi) {
                        int dz = full_lr[3 + oi];
                        int d_nb = full_lr[2 + oi];
                        int k2a = encode_arc2(dr, d_nb), k2b = encode_arc2(d_nb, dr);
                        if (!alive_arc2[dz][k2a] && !alive_arc2[dz][k2b]) { ok_o = false; break; }
                        if (dz >= 7) {
                            double d3 = 1e18;
                            if (alive_arc2[dz][k2a]) d3 = std::min(d3, min_dart3_arc2[dz][k2a]);
                            if (alive_arc2[dz][k2b]) d3 = std::min(d3, min_dart3_arc2[dz][k2b]);
                            raw_d3 += d3;
                        }
                    }
                    if (!ok_o) continue;
                    int m2_r = word_m2_upper(dr, full_lr);
                    double p2_r = (dr >= 7 && mb_r < 0) ? (double)(-mb_r) / (double)m2_r : 0.0;
                    double comb = (1.0 - alpha_k3) * p2_r + alpha_k3 * (raw_d3 / (double)m2_r);
                    alive_comb3_arc3[dr][k3] = true;
                    min_comb3_arc3[dr][k3] = std::min(min_comb3_arc3[dr][k3], comb);
                }
            }

            int n_out4 = dr - 4;
            int tot_m4 = 1;
            for (int q = 0; q < n_out4; ++q) tot_m4 *= 5;
            for (int k4 = 0; k4 < 625; ++k4) {
                if (!alive_arc4[dr][k4]) continue;
                full_lr[0] = (k4 / 125) % 5 + 5;
                full_lr[1] = (k4 / 25) % 5 + 5;
                full_lr[2] = (k4 / 5) % 5 + 5;
                full_lr[3] = (k4 % 5) + 5;
                for (int mask = 0; mask < tot_m4; ++mask) {
                    int tmp = mask;
                    for (int q = 0; q < n_out4; ++q) { full_lr[4 + q] = 5 + (tmp % 5); tmp /= 5; }
                    int mb_r = exact_M_map.at(encode_word(cyclic_canon(full_lr)));
                    if (mb_r == NEG_INF_CHARGE) continue;
                    bool ok_o = true;
                    double raw_d3 = 0.0;
                    for (int oi = 0; oi < n_out4; ++oi) {
                        int dz = full_lr[4 + oi];
                        int d_nb = full_lr[3 + oi];
                        int k2a = encode_arc2(dr, d_nb), k2b = encode_arc2(d_nb, dr);
                        if (!alive_arc2[dz][k2a] && !alive_arc2[dz][k2b]) { ok_o = false; break; }
                        if (dz >= 7) {
                            double d3 = 1e18;
                            if (alive_arc2[dz][k2a]) d3 = std::min(d3, min_dart3_arc2[dz][k2a]);
                            if (alive_arc2[dz][k2b]) d3 = std::min(d3, min_dart3_arc2[dz][k2b]);
                            raw_d3 += d3;
                        }
                    }
                    if (!ok_o) continue;
                    int m2_r = word_m2_upper(dr, full_lr);
                    double p2_r = (dr >= 7 && mb_r < 0) ? (double)(-mb_r) / (double)m2_r : 0.0;
                    double comb = (1.0 - alpha_k3) * p2_r + alpha_k3 * (raw_d3 / (double)m2_r);
                    alive_comb3_arc4[dr][k4] = true;
                    min_comb3_arc4[dr][k4] = std::min(min_comb3_arc4[dr][k4], comb);
                }
            }
        }
        for (int k3 = 0; k3 < 125; ++k3) if (alive_arc3[9][k3]) {
            alive_comb3_arc3[9][k3] = true;
            min_comb3_arc3[9][k3] = (1.0 - alpha_k3) * min_part2_arc3[9][k3];
        }
        for (int k4 = 0; k4 < 625; ++k4) if (alive_arc4[9][k4]) {
            alive_comb3_arc4[9][k4] = true;
            min_comb3_arc4[9][k4] = (1.0 - alpha_k3) * min_part2_arc4[9][k4];
        }
    }

    auto check_rot_ok_rf = [&](const Config& cfg, const std::vector<int>& phi,
                               const std::vector<std::vector<int>>& rf) -> bool {
        std::set<int> phi_set(phi.begin(), phi.end());
        if ((int)phi_set.size() != cfg.m) return false;
        for (int sg : {1, -1}) {
            std::vector<int> rho(cfg.ring, -1);
            auto dfs_rot = [&](auto& self, int step) -> bool {
                if (step == cfg.m) return true;
                int a = cfg.order[step];
                int g = cfg.deg[a];
                const auto& rc = cfg.rot[a];
                const auto& rfa = rf[a];
                if ((int)rfa.size() != g) return false;
                std::vector<int> cand_shifts;
                int first_i_pos = -1, first_i_nb = -1;
                for (int k = 0; k < g; ++k) {
                    if (rc[k].kind == 0) { first_i_pos = k; first_i_nb = rc[k].val; break; }
                }
                if (first_i_pos != -1) {
                    int target = phi[first_i_nb];
                    for (int idx = 0; idx < g; ++idx)
                        if (rfa[idx] == target) cand_shifts.push_back(((idx - sg * first_i_pos) % g + g) % g);
                } else {
                    for (int sh = 0; sh < g; ++sh) cand_shifts.push_back(sh);
                }
                for (int sh : cand_shifts) {
                    bool ok = true;
                    std::vector<std::pair<int, int>> added_rho;
                    for (int k = 0; k < g; ++k) {
                        int fv = rfa[((sh + sg * k) % g + g) % g];
                        if (rc[k].kind == 0) {
                            if (fv != phi[rc[k].val]) { ok = false; break; }
                        } else {
                            if (phi_set.count(fv)) { ok = false; break; }
                            int r_idx = rc[k].val;
                            if (rho[r_idx] == -1) { rho[r_idx] = fv; added_rho.push_back({r_idx, -1}); }
                            else if (rho[r_idx] != fv) { ok = false; break; }
                        }
                    }
                    if (ok && self(self, step + 1)) return true;
                    for (auto [ri, oldv] : added_rho) rho[ri] = oldv;
                }
                return false;
            };
            if (dfs_rot(dfs_rot, 0)) return true;
        }
        return false;
    };

    auto map_spoke_rot_into_window = [&](const Window& Wu, int center_id, const std::vector<int>& u_ids,
                                         int q, const std::vector<int>& rot_spoke,
                                         std::unordered_map<int, int>& out_var_to_global_id) {
        int du = Wu.d;
        int sz = (int)rot_spoke.size();
        int pos = -1;
        for (int idx = 0; idx < sz; ++idx) if (rot_spoke[idx] == center_id) { pos = idx; break; }
        if (pos == -1) return;
        int exp_prev_u = u_ids[(q + du - 1) % du];
        int exp_nxt_u  = u_ids[(q + 1) % du];
        assert(rot_spoke[(pos + 1) % sz] == exp_prev_u);
        assert(rot_spoke[(pos + sz - 1) % sz] == exp_nxt_u);
        if (Wu.link[q] <= 8) {
            assert(sz == Wu.link[q]);
            const auto& sg = Wu.seg[q];
            assert((int)sg.size() == sz - 3);
            for (int k = 0; k < sz - 3; ++k) {
                int gid = rot_spoke[(pos + 2 + k) % sz];
                if (gid != -1) {
                    auto [kd, vc] = Wu.deg_info(sg[k]);
                    if (kd == 1) out_var_to_global_id[vc] = gid;
                }
            }
        } else {
            // Spoke has encoded degree 9 (actual sz >= 8 with possible -1 sentinel)
            const auto& sg = Wu.seg[q]; // [s'_{q-1}, p'_{q,1}, p'_{q,2}(sentinel), p'_{q,3}, s'_q]
            if (sz >= 5) {
                int g_s_prev = rot_spoke[(pos + 2) % sz];
                int g_p1     = rot_spoke[(pos + 3) % sz];
                int g_p3     = rot_spoke[(pos + sz - 3) % sz];
                int g_s_cur  = rot_spoke[(pos + sz - 2) % sz];
                if (g_s_prev != -1) out_var_to_global_id[Wu.deg_info(sg[0]).second] = g_s_prev;
                if (g_p1 != -1)     out_var_to_global_id[Wu.deg_info(sg[1]).second] = g_p1;
                if (g_p3 != -1)     out_var_to_global_id[Wu.deg_info(sg[3]).second] = g_p3;
                if (g_s_cur != -1)  out_var_to_global_id[Wu.deg_info(sg[4]).second] = g_s_cur;
            }
        }
    };

    auto eval_window_2b_with_fixed = [&](const Window& Wu,
                                         const std::unordered_map<int, int>& fixed_var_deg) -> int {
        std::vector<Inst> plus_u, minus_u;
        build_ub_terms(Wu, parts, plus_u, minus_u);
        int base_u = scale_M * (6 - Wu.d);
        std::vector<Inst> p2b, m2b;
        std::set<int> free_vars;
        int p_sum = 0, m_sure = 0;
        for (const auto& I : plus_u) {
            std::vector<Cond> rem_c;
            bool dead = false;
            for (const auto& c : I.conds) {
                if (c.var_code >= 300) continue; // sound 2-ball projection
                auto it = fixed_var_deg.find(c.var_code);
                if (it != fixed_var_deg.end()) {
                    if (!(c.lo <= it->second && it->second <= c.hi)) { dead = true; break; }
                } else {
                    rem_c.push_back(c);
                    free_vars.insert(c.var_code);
                }
            }
            if (!dead) {
                p_sum += I.weight;
                p2b.push_back(Inst{std::move(rem_c), false, 0, I.weight});
            }
        }
        for (const auto& I : minus_u) {
            bool has3 = false, dead = false;
            std::vector<Cond> rem_c;
            for (const auto& c : I.conds) {
                if (c.var_code >= 300) { has3 = true; break; }
                auto it = fixed_var_deg.find(c.var_code);
                if (it != fixed_var_deg.end()) {
                    if (!(c.lo <= it->second && it->second <= c.hi)) { dead = true; break; }
                } else {
                    rem_c.push_back(c);
                    free_vars.insert(c.var_code);
                }
            }
            if (!has3 && !dead) {
                if (rem_c.empty()) m_sure += I.weight;
                else m2b.push_back(Inst{std::move(rem_c), false, 0, I.weight});
            }
        }
        if (free_vars.empty()) return base_u + p_sum - m_sure;
        std::vector<Inst> all2 = p2b;
        all2.insert(all2.end(), m2b.begin(), m2b.end());
        std::unordered_map<int, int> freq;
        for (const auto& I : all2) for (const auto& cd : I.conds) freq[cd.var_code] += I.weight;
        std::vector<int> fv(free_vars.begin(), free_vars.end());
        std::sort(fv.begin(), fv.end(), [&](int a, int b) { return freq[a] > freq[b]; });
        int nfv = (int)fv.size();
        std::unordered_map<int, int> fpos;
        for (int k = 0; k < nfv; ++k) fpos[fv[k]] = k;
        std::vector<std::vector<std::vector<int>>> cl(nfv), kp(nfv), sm(nfv), km(nfv);
        for (int k = 0; k < nfv; ++k) {
            cl[k] = classes_of(fv[k], all2);
            int nb = (int)cl[k].size();
            kp[k].resize(nb); sm[k].resize(nb); km[k].resize(nb);
        }
        for (size_t t = 0; t < p2b.size(); ++t)
            for (const auto& cd : p2b[t].conds) {
                int k = fpos[cd.var_code];
                for (int b = 0; b < (int)cl[k].size(); ++b)
                    if (!(cd.lo <= cl[k][b][0] && cl[k][b][0] <= cd.hi)) kp[k][b].push_back((int)t);
            }
        std::vector<int> rm(m2b.size());
        for (size_t t = 0; t < m2b.size(); ++t) {
            rm[t] = (int)m2b[t].conds.size();
            for (const auto& cd : m2b[t].conds) {
                int k = fpos[cd.var_code];
                for (int b = 0; b < (int)cl[k].size(); ++b) {
                    if (cd.lo <= cl[k][b][0] && cl[k][b][0] <= cd.hi) sm[k][b].push_back((int)t);
                    else km[k][b].push_back((int)t);
                }
            }
        }
        std::vector<int> dp_cnt(p2b.size(), 0), dm_cnt(m2b.size(), 0);
        int best = NEG_INF_CHARGE;
        auto dfs_f = [&](auto& sf, int dep, int cp, int cm) -> void {
            int u = base_u + cp - cm;
            if (u <= best) return;
            if (dep == nfv) { best = u; return; }
            for (int b = 0; b < (int)cl[dep].size(); ++b) {
                int np = cp, nm = cm;
                for (int t : kp[dep][b]) { if (dp_cnt[t] == 0) np -= p2b[t].weight; dp_cnt[t]++; }
                for (int t : sm[dep][b]) { rm[t]--; if (rm[t] == 0 && dm_cnt[t] == 0) nm += m2b[t].weight; }
                for (int t : km[dep][b]) dm_cnt[t]++;
                sf(sf, dep + 1, np, nm);
                for (int t : kp[dep][b]) dp_cnt[t]--;
                for (int t : sm[dep][b]) rm[t]++;
                for (int t : km[dep][b]) dm_cnt[t]--;
            }
        };
        dfs_f(dfs_f, 0, p_sum, m_sure);
        return best;
    };

    auto compute_tight_m2 = [&](const Window& Wu, const std::vector<int>& u_ids,
                                const std::unordered_map<int, int>& var_to_gid,
                                auto&& deg_of_gid) -> int {
        int du = Wu.d;
        const auto& L = Wu.link;
        std::set<int> known_ovf_gids;
        std::set<int> unknown_ovf_gids;
        int anon_ovf_slots = 0;

        for (int j = 0; j < du; ++j) {
            int lj = L[j];
            int lprev = L[(j + du - 1) % du];
            int lnxt  = L[(j + 1) % du];
            int gid_1 = u_ids[j];
            if (gid_1 == 0) {
                known_ovf_gids.insert(0);
            } else if (ovf_has_enc_deg[lj] && ovf_arc3[lj][encode_arc3(lnxt, std::min(du, 9), lprev)]) {
                known_ovf_gids.insert(gid_1);
            }

            if (lj <= 8 || lnxt <= 8) {
                int sc = 100 + j;
                auto it = var_to_gid.find(sc);
                if (it != var_to_gid.end()) {
                    int gs = it->second;
                    int ds = deg_of_gid(gs);
                    if (gs == 0) known_ovf_gids.insert(0);
                    else if (ds >= 5) {
                        if (ovf_has_enc_deg[ds] && ovf_arc2[ds][encode_arc2(lnxt, lj)]) known_ovf_gids.insert(gs);
                    } else {
                        bool sj_can = false;
                        for (int ed = 5; ed <= 9; ++ed)
                            if (ovf_has_enc_deg[ed] && ovf_arc2[ed][encode_arc2(lnxt, lj)]) { sj_can = true; break; }
                        if (sj_can) unknown_ovf_gids.insert(gs);
                    }
                } else {
                    bool sj_can = false;
                    for (int ed = 5; ed <= 9; ++ed)
                        if (ovf_has_enc_deg[ed] && ovf_arc2[ed][encode_arc2(lnxt, lj)]) { sj_can = true; break; }
                    if (sj_can) anon_ovf_slots++;
                }
            }

            if (6 <= lj && lj <= 8) {
                bool arc_can_any = false;
                for (int ed = 5; ed <= 9 && !arc_can_any; ++ed) {
                    if (!ovf_has_enc_deg[ed]) continue;
                    for (int b = 5; b <= 9; ++b)
                        if (ovf_arc2[ed][encode_arc2(lj, b)]) { arc_can_any = true; break; }
                }
                for (int q = 1; q <= lj - 5; ++q) {
                    int pc = 200 + 3 * j + (q - 1);
                    auto it = var_to_gid.find(pc);
                    if (it != var_to_gid.end()) {
                        int gp = it->second;
                        int dp_g = deg_of_gid(gp);
                        if (gp == 0) known_ovf_gids.insert(0);
                        else if (dp_g >= 5) {
                            if (ovf_has_enc_deg[dp_g]) {
                                bool okp = false;
                                for (int b = 5; b <= 9; ++b)
                                    if (ovf_arc2[dp_g][encode_arc2(lj, b)]) { okp = true; break; }
                                if (okp) known_ovf_gids.insert(gp);
                            }
                        } else if (arc_can_any) {
                            unknown_ovf_gids.insert(gp);
                        }
                    } else if (arc_can_any) {
                        anon_ovf_slots++;
                    }
                }
            }
        }
        return std::max(1, (int)known_ovf_gids.size() + (int)unknown_ovf_gids.size() + anon_ovf_slots);
    };

    struct FastM2Map {
        int s_gid[12];
        int priv_gid[12][3];
        FastM2Map() {
            for (int j = 0; j < 12; ++j) {
                s_gid[j] = -2; // -2 = unmapped
                for (int k = 0; k < 3; ++k) priv_gid[j][k] = -2;
            }
        }
    };

    auto map_spoke_rot_fast = [&](int du, int center_id, const int* u_ids, int q, int lq,
                                  const std::vector<int>& rot_spoke, FastM2Map& fm) {
        int sz = (int)rot_spoke.size();
        int pos = -1;
        for (int idx = 0; idx < sz; ++idx) if (rot_spoke[idx] == center_id) { pos = idx; break; }
        if (pos == -1) return;
        assert(rot_spoke[(pos + 1) % sz] == u_ids[(q + du - 1) % du]);
        assert(rot_spoke[(pos + sz - 1) % sz] == u_ids[(q + 1) % du]);
        int prev_j = (q + du - 1) % du;
        if (lq <= 8) {
            assert(sz == lq);
            int g0 = rot_spoke[(pos + 2) % sz];
            if (g0 != -1) fm.s_gid[prev_j] = g0;
            for (int k = 0; k < sz - 5; ++k) {
                int gp = rot_spoke[(pos + 3 + k) % sz];
                if (gp != -1) fm.priv_gid[q][k] = gp;
            }
            int gl = rot_spoke[(pos + sz - 2) % sz];
            if (gl != -1) fm.s_gid[q] = gl;
        } else if (sz >= 5) {
            int g0 = rot_spoke[(pos + 2) % sz];
            int gl = rot_spoke[(pos + sz - 2) % sz];
            if (g0 != -1) fm.s_gid[prev_j] = g0;
            if (gl != -1) fm.s_gid[q] = gl;
        }
    };

    auto eval_fast_tight_m2 = [&](int du, const int* L, const int* u_ids, const FastM2Map& fm, auto&& deg_of_gid) -> int {
        int kovf[32], uovf[32];
        int nk = 0, nu = 0, anon = 0;
        auto add_set = [](int* arr, int& n, int g) {
            for (int i = 0; i < n; ++i) if (arr[i] == g) return;
            arr[n++] = g;
        };
        int edu = std::min(du, 9);
        for (int j = 0; j < du; ++j) {
            int lj = L[j];
            int lprev = L[(j + du - 1) % du];
            int lnxt  = L[(j + 1) % du];
            int gid_1 = u_ids[j];
            if (gid_1 == 0) add_set(kovf, nk, 0);
            else if (ovf_has_enc_deg[lj] && ovf_arc3[lj][encode_arc3(lnxt, edu, lprev)]) {
                if (gid_1 >= 0) add_set(kovf, nk, gid_1);
                else anon++;
            }

            if (lj <= 8 || lnxt <= 8) {
                int gs = fm.s_gid[j];
                if (gs != -2) {
                    int ds = deg_of_gid(gs);
                    if (gs == 0) add_set(kovf, nk, 0);
                    else if (ds >= 5) {
                        if (ovf_has_enc_deg[ds] && ovf_arc2[ds][encode_arc2(lnxt, lj)]) add_set(kovf, nk, gs);
                    } else {
                        for (int ed = 5; ed <= 9; ++ed)
                            if (ovf_has_enc_deg[ed] && ovf_arc2[ed][encode_arc2(lnxt, lj)]) { add_set(uovf, nu, gs); break; }
                    }
                } else {
                    for (int ed = 5; ed <= 9; ++ed)
                        if (ovf_has_enc_deg[ed] && ovf_arc2[ed][encode_arc2(lnxt, lj)]) { anon++; break; }
                }
            }

            if (6 <= lj && lj <= 8) {
                bool arc_can_any = false;
                for (int ed = 5; ed <= 9 && !arc_can_any; ++ed) {
                    if (!ovf_has_enc_deg[ed]) continue;
                    for (int b = 5; b <= 9; ++b)
                        if (ovf_arc2[ed][encode_arc2(lj, b)]) { arc_can_any = true; break; }
                }
                for (int q = 0; q < lj - 5; ++q) {
                    int gp = fm.priv_gid[j][q];
                    if (gp != -2) {
                        int dp_g = deg_of_gid(gp);
                        if (gp == 0) add_set(kovf, nk, 0);
                        else if (dp_g >= 5) {
                            if (ovf_has_enc_deg[dp_g]) {
                                for (int b = 5; b <= 9; ++b)
                                    if (ovf_arc2[dp_g][encode_arc2(lj, b)]) { add_set(kovf, nk, gp); break; }
                            }
                        } else if (arc_can_any) add_set(uovf, nu, gp);
                    } else if (arc_can_any) anon++;
                }
            }
        }
        return std::max(1, nk + nu + anon);
    };

    // Step 4: Two-stage Box-then-Refine Exhaustive Verifier across all ovf_words!
    std::cout << "[Stage B] Certifying " << ovf_words.size() << " overflow cyclic words (alpha_k3=" << alpha_k3 << ")...\n";

    std::atomic<long long> stageA_ovf_boxes{0};
    std::atomic<long long> fast_cleared_boxes{0};
    std::atomic<long long> refined_boxes{0};
    std::atomic<long long> tot_singleton_leaves{0};
    std::atomic<long long> killed_in_B3_1ring{0};
    std::atomic<long long> surviving_ovf_leaves{0};

    std::atomic<long long> fail_k1_unpart_ge7{0}, fail_k1_part_ge7{0};
    std::atomic<long long> fail_k2_unpart_ge7{0}, fail_k2_part_ge7{0};
    std::atomic<long long> fail_k2_unpart_all{0}, fail_k2_part_all{0};
    std::atomic<long long> fail_k3_unpart_ge7{0}, fail_k3_part_ge7{0};

    double worst_def_k1_part = 0.0, worst_def_k2_unpart_ge7 = 0.0, worst_def_k2_part_ge7 = 0.0;
    double worst_def_k2_part_all = 0.0, worst_def_k3_part_ge7 = 0.0;
    std::string witness_k2_part_ge7, witness_k3_part_ge7;
    std::mutex stat_mtx;

    std::atomic<int> next_w{0}, done_w{0};
    int n_ovf_w = (int)ovf_words.size();

    auto cert_worker = [&]() {
        while (true) {
            int wi_idx = next_w.fetch_add(1);
            if (wi_idx >= n_ovf_w) break;
            int d = ovf_words[wi_idx].first;
            const auto& link = ovf_words[wi_idx].second;

            auto tw0 = std::chrono::steady_clock::now();
            Window W(d, link);
            std::vector<Inst> plus_t, minus_t;
            build_ub_terms(W, parts, plus_t, minus_t);
            auto reqs = find_all_active_reqs(W, active_cfgs);
            double treq = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
            if (wi_idx < 3 || treq > 0.5) {
                std::lock_guard<std::mutex> lk(stat_mtx);
                std::cout << "  [Word " << wi_idx << "] d=" << d << " reqs=" << reqs.size() << " treq=" << treq << "s" << std::endl;
            }
            bool killed_1ring = false;
            for (const auto& r : reqs) if (r.req.empty()) killed_1ring = true;
            if (killed_1ring) continue;

            // Collect ALL B_2(0) variables in W.R2 cyclic order for instant incremental pruning!
            int nR2 = (int)W.R2.size();
            std::vector<int> vars;
            vars.reserve(nR2);
            for (int t = 0; t < nR2; ++t) {
                auto [kd, vc] = W.deg_info(W.R2[t]);
                if (kd == 1) vars.push_back(vc);
            }
            int nv = (int)vars.size();
            std::unordered_map<int, int> vpos;
            for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

            // Index full reqs on singleton values {5..9} across all B_2(0) vars
            int nr = (int)reqs.size();
            std::vector<std::vector<std::vector<int>>> sat_req(nv, std::vector<std::vector<int>>(5));
            std::vector<std::vector<std::vector<int>>> killed_req(nv, std::vector<std::vector<int>>(5));
            std::vector<int> init_rem_r(nr);
            for (int r = 0; r < nr; ++r) {
                init_rem_r[r] = (int)reqs[r].req.size();
                for (auto [vc, dg] : reqs[r].req) {
                    int k = vpos.at(vc);
                    for (int b = 0; b < 5; ++b) {
                        if (5 + b == dg) sat_req[k][b].push_back(r);
                        else killed_req[k][b].push_back(r);
                    }
                }
            }

            std::vector<int> spoke_last_depth(d, -1);
            for (int i = 0; i < d; ++i) {
                if (link[i] <= 8) {
                    int last_d = vpos.at(100 + ((i + d - 1) % d));
                    last_d = std::max(last_d, vpos.at(100 + i));
                    for (int j = 1; j <= link[i] - 5; ++j)
                        last_d = std::max(last_d, vpos.at(200 + 3 * i + (j - 1)));
                    spoke_last_depth[i] = last_d;
                } else {
                    spoke_last_depth[i] = vpos.at(100 + ((i + d - 1) % d));
                }
            }
            std::vector<std::vector<int>> check_spokes_at(nv);
            for (int i = 0; i < d; ++i)
                if (spoke_last_depth[i] >= 0) check_spokes_at[spoke_last_depth[i]].push_back(i);

            std::vector<bool> r2_adj_prev(nR2, false), r2_adj_nxt(nR2, false), r2_reach_le8(nR2, false);
            std::vector<std::vector<int>> check_r2_at(nv);
            for (int t = 0; t < nR2; ++t) {
                int rv = W.R2[t];
                auto [kd, vc] = W.deg_info(rv);
                if (kd != 1) continue;
                int prev_v = W.R2[(t + nR2 - 1) % nR2];
                int nxt_v  = W.R2[(t + 1) % nR2];
                bool ap = (W.deg_info(prev_v).first == 1);
                bool an = (W.deg_info(nxt_v).first == 1);
                if (rv >= 1 + 2 * d) {
                    int q = rv - 1 - 2 * d;
                    int spi = q / 3, jj = (q % 3) + 1;
                    if (link[spi] >= 9 && jj == 1) an = false;
                    if (link[spi] >= 9 && jj == 3) ap = false;
                    if (link[spi] <= 8) r2_reach_le8[t] = true;
                } else {
                    int spi = rv - 1 - d;
                    if (link[spi] <= 8 || link[(spi + 1) % d] <= 8) r2_reach_le8[t] = true;
                }
                r2_adj_prev[t] = ap;
                r2_adj_nxt[t]  = an;
                int ld = vpos.at(vc);
                if (ap) ld = std::max(ld, vpos.at(W.deg_info(prev_v).second));
                if (an) ld = std::max(ld, vpos.at(W.deg_info(nxt_v).second));
                check_r2_at[ld].push_back(t);
            }

            int base = scale_M * (6 - d);
            std::vector<int> val_of_var(600, 0);

            auto get_v_deg = [&](int wid_v) -> int {
                auto [kd, vc] = W.deg_info(wid_v);
                if (kd == 2) return -1;
                if (kd == 0) return vc;
                return val_of_var[vc];
            };

            auto eval_r2_slot = [&](int t) -> std::tuple<bool, double, double, double> {
                int rv = W.R2[t];
                int dr = get_v_deg(rv);
                if (dr == -1) return {true, 0.0, 0.0, 0.0};
                int prev_v = W.R2[(t + nR2 - 1) % nR2];
                int nxt_v  = W.R2[(t + 1) % nR2];
                bool adj_prev = r2_adj_prev[t], adj_nxt = r2_adj_nxt[t];
                if (rv >= 1 + d && rv <= 2 * d) {
                    int spi = rv - 1 - d;
                    int w1 = link[(spi + 1) % d], w0 = link[spi];
                    if (adj_prev && adj_nxt) {
                        int k4 = encode_arc4(get_v_deg(nxt_v), w1, w0, get_v_deg(prev_v));
                        if (!alive_comb3_arc4[dr][k4]) return {false, 0.0, 0.0, 0.0};
                        return {true, min_unpart_arc4[dr][k4], min_part2_arc4[dr][k4], min_comb3_arc4[dr][k4]};
                    } else if (adj_prev) {
                        int k3 = encode_arc3(w1, w0, get_v_deg(prev_v));
                        if (!alive_comb3_arc3[dr][k3]) return {false, 0.0, 0.0, 0.0};
                        return {true, min_unpart_arc3[dr][k3], min_part2_arc3[dr][k3], min_comb3_arc3[dr][k3]};
                    } else if (adj_nxt) {
                        int k3 = encode_arc3(get_v_deg(nxt_v), w1, w0);
                        if (!alive_comb3_arc3[dr][k3]) return {false, 0.0, 0.0, 0.0};
                        return {true, min_unpart_arc3[dr][k3], min_part2_arc3[dr][k3], min_comb3_arc3[dr][k3]};
                    } else {
                        double u_best = 1e18, p_best = 1e18, c3_best = 1e18;
                        bool any_a = false;
                        for (int c = 5; c <= 9; ++c) {
                            int k3 = encode_arc3(w1, w0, c);
                            if (alive_comb3_arc3[dr][k3]) {
                                any_a = true;
                                u_best  = std::min(u_best,  min_unpart_arc3[dr][k3]);
                                p_best  = std::min(p_best,  min_part2_arc3[dr][k3]);
                                c3_best = std::min(c3_best, min_comb3_arc3[dr][k3]);
                            }
                        }
                        if (!any_a) return {false, 0.0, 0.0, 0.0};
                        return {true, u_best, p_best, c3_best};
                    }
                } else {
                    int q = rv - 1 - 2 * d;
                    int spi = q / 3;
                    int wi_deg = link[spi];
                    if (adj_prev && adj_nxt) {
                        int k3 = encode_arc3(get_v_deg(nxt_v), wi_deg, get_v_deg(prev_v));
                        if (!alive_comb3_arc3[dr][k3]) return {false, 0.0, 0.0, 0.0};
                        return {true, min_unpart_arc3[dr][k3], min_part2_arc3[dr][k3], min_comb3_arc3[dr][k3]};
                    } else if (adj_prev) {
                        double u_best = 1e18, p_best = 1e18, c3_best = 1e18; bool any_a = false;
                        for (int a = 5; a <= 9; ++a) {
                            int k3 = encode_arc3(a, wi_deg, get_v_deg(prev_v));
                            if (alive_comb3_arc3[dr][k3]) { any_a = true; u_best = std::min(u_best, min_unpart_arc3[dr][k3]); p_best = std::min(p_best, min_part2_arc3[dr][k3]); c3_best = std::min(c3_best, min_comb3_arc3[dr][k3]); }
                        }
                        if (!any_a) return {false, 0.0, 0.0, 0.0};
                        return {true, u_best, p_best, c3_best};
                    } else {
                        double u_best = 1e18, p_best = 1e18, c3_best = 1e18; bool any_a = false;
                        for (int c = 5; c <= 9; ++c) {
                            int k3 = encode_arc3(get_v_deg(nxt_v), wi_deg, c);
                            if (alive_comb3_arc3[dr][k3]) { any_a = true; u_best = std::min(u_best, min_unpart_arc3[dr][k3]); p_best = std::min(p_best, min_part2_arc3[dr][k3]); c3_best = std::min(c3_best, min_comb3_arc3[dr][k3]); }
                        }
                        if (!any_a) return {false, 0.0, 0.0, 0.0};
                        return {true, u_best, p_best, c3_best};
                    }
                }
            };

            auto eval_singleton_leaf = [&](int ub) -> bool {
                    tot_singleton_leaves.fetch_add(1, std::memory_order_relaxed);

                    std::vector<double> r2_unpart(nR2, 0.0), r2_part2(nR2, 0.0), r2_comb3(nR2, 0.0);
                    std::vector<int> r2_deg(nR2, -1);
                    for (int t = 0; t < nR2; ++t) {
                        int rv = W.R2[t];
                        int dr = get_v_deg(rv);
                        r2_deg[t] = dr;
                        if (dr == -1) continue;
                        auto [alive, u_val, p_val, c3_val] = eval_r2_slot(t);
                        if (!alive) { killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed); return false; }
                        r2_unpart[t] = u_val;
                        r2_part2[t]  = p_val;
                        r2_comb3[t]  = c3_val;
                    }

                    // Build canonical s_j == 5 union-find and B_2(0) / R_3(0) boundary structure
                    auto is_s5_slot = [&](int u) -> bool {
                        int rvu = W.R2[u];
                        return (1 + d <= rvu && rvu <= 2 * d && r2_deg[u] == 5);
                    };
                    std::vector<int> uf_p(nR2);
                    std::iota(uf_p.begin(), uf_p.end(), 0);
                    auto uf_f = [&](auto& sf, int x) -> int {
                        return uf_p[x] == x ? x : (uf_p[x] = sf(sf, uf_p[x]));
                    };
                    for (int u = 0; u < nR2; ++u) {
                        if (is_s5_slot(u)) {
                            int a = uf_f(uf_f, (u + nR2 - 1) % nR2), b = uf_f(uf_f, u);
                            if (a != b) uf_p[b] = a;
                        }
                    }

                    std::vector<std::vector<int>> outer_ids(nR2);
                    std::unordered_map<int, std::vector<int>> rot_b2;
                    rot_b2[0] = W.rot_u;
                    for (int i = 0; i < d; ++i) {
                        if (link[i] <= 8) rot_b2[1 + i] = W.rot_w[i];
                    }
                    for (int u = 0; u < nR2; ++u) {
                        int rvu = W.R2[u];
                        int du = r2_deg[u];
                        if (du < 5 || du > 8) continue;
                        int dp_u = r2_deg[(u + nR2 - 1) % nR2], dn_u = r2_deg[(u + 1) % nR2];
                        bool isu = (1 + d <= rvu && rvu <= 2 * d);
                        if (!isu && (dp_u == -1 || dn_u == -1)) continue;
                        int nou = du - (isu ? 4 : 3);
                        if (nou == 1) {
                            outer_ids[u] = {2000 + uf_f(uf_f, u)};
                        } else {
                            int cL = uf_f(uf_f, (u + nR2 - 1) % nR2), cR = uf_f(uf_f, u);
                            if (cL == cR) { killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed); return false; }
                            outer_ids[u].push_back(2000 + cL);
                            for (int k = 0; k < nou - 2; ++k) outer_ids[u].push_back(3000 + u * 8 + k);
                            outer_ids[u].push_back(2000 + cR);
                        }
                        std::vector<int> rb;
                        rb.push_back(W.R2[(u + 1) % nR2]);
                        if (isu) {
                            int spi = rvu - 1 - d;
                            rb.push_back(1 + ((spi + 1) % d));
                            rb.push_back(1 + spi);
                        } else {
                            int spi = (rvu - 1 - 2 * d) / 3;
                            rb.push_back(1 + spi);
                        }
                        rb.push_back(W.R2[(u + nR2 - 1) % nR2]);
                        rb.insert(rb.end(), outer_ids[u].begin(), outer_ids[u].end());
                        std::set<int> uq(rb.begin(), rb.end());
                        if ((int)uq.size() != du) { killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed); return false; }
                        rot_b2[rvu] = std::move(rb);
                    }

                    std::vector<std::vector<int>> chain_u(nR2);
                    std::vector<int> min_deg_uf(nR2, 5), z_right_uf(nR2, -1), z_left_uf(nR2, -1);
                    bool all_s5 = true;
                    for (int u = 0; u < nR2; ++u) if (!is_s5_slot(u)) all_s5 = false;
                    for (int m0 = 0; m0 < nR2; ++m0) {
                        if (!all_s5 && is_s5_slot(m0)) continue;
                        if (all_s5 && m0 > 0) continue;
                        int c = uf_f(uf_f, m0);
                        std::vector<int> fwd = {m0};
                        int cur = (m0 + 1) % nR2;
                        while (cur != m0 && is_s5_slot(cur)) {
                            fwd.push_back(cur);
                            cur = (cur + 1) % nR2;
                        }
                        if (cur != m0) fwd.push_back(cur);
                        chain_u[c].assign(fwd.rbegin(), fwd.rend());
                        min_deg_uf[c] = std::min(9, std::max(5, (int)chain_u[c].size() + 2));
                        int uR = chain_u[c].front(), uL = chain_u[c].back();
                        z_right_uf[c] = ((int)outer_ids[uR].size() >= 2) ? outer_ids[uR][1] : (4500 + c);
                        z_left_uf[c]  = ((int)outer_ids[uL].size() >= 2) ? outer_ids[uL][outer_ids[uL].size() - 2] : (4700 + c);
                    }

                    auto deg_of_b2_gid = [&](int gid) -> int {
                        if (gid == 0) return std::min(d, 9);
                        if (gid >= 1 && gid < 2000) return get_v_deg(gid);
                        return -1;
                    };

                    // Compute B_2(0)-constrained 1-ring slacks (k=1 and k=2)
                    double sum_k1_unpart_ge7 = 0.0, sum_k1_part_ge7 = 0.0;
                    double sum_k1_unpart_all = 0.0, sum_k1_part_all = 0.0;
                    double k1_ge7_part_m2 = 0.0;
                    for (int i = 0; i < d; ++i) {
                        int li = link[i];
                        double su = 0.0, sp = 0.0;
                        if (li <= 8) {
                            std::vector<int> lw;
                            for (int wid_nb : W.rot_w[i]) lw.push_back(get_v_deg(wid_nb));
                            int mb = exact_M_map.at(encode_word(cyclic_canon(lw)));
                            if (mb == NEG_INF_CHARGE) { killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed); return false; }

                            int m2w = word_m2_upper(li, lw);
                            if (li >= 7) {
                                Window Ww(li, lw);
                                std::unordered_map<int, int> var_to_gid;
                                for (int q = 0; q < li; ++q) {
                                    int uq = W.rot_w[i][q];
                                    if (uq == 0) {
                                        map_spoke_rot_into_window(Ww, 1 + i, W.rot_w[i], q, W.rot_u, var_to_gid);
                                    } else if (1 <= uq && uq <= d) {
                                        int jsp = uq - 1;
                                        std::vector<int> rw_clean = W.rot_w[jsp];
                                        for (int& x : rw_clean) if (W.deg_info(x).first == 2) x = -1;
                                        map_spoke_rot_into_window(Ww, 1 + i, W.rot_w[i], q, rw_clean, var_to_gid);
                                    } else {
                                        auto it_rb = rot_b2.find(uq);
                                        if (it_rb != rot_b2.end())
                                            map_spoke_rot_into_window(Ww, 1 + i, W.rot_w[i], q, it_rb->second, var_to_gid);
                                    }
                                }
                                std::unordered_map<int, int> fixed_var_deg;
                                for (auto [vc, gid] : var_to_gid) {
                                    int dg = deg_of_b2_gid(gid);
                                    if (dg >= 5) fixed_var_deg[vc] = dg;
                                }
                                int mb_tight = eval_window_2b_with_fixed(Ww, fixed_var_deg);
                                mb = std::min(mb, mb_tight);
                                m2w = std::min(m2w, compute_tight_m2(Ww, W.rot_w[i], var_to_gid, deg_of_b2_gid));
                            }

                            su = (mb < 0) ? (double)(-mb) : 0.0;
                            int m1w = 0;
                            for (int nb_idx = 0; nb_idx < li; ++nb_idx) {
                                int gid_nb = W.rot_w[i][nb_idx];
                                int nb_d = lw[nb_idx];
                                int p_d = lw[(nb_idx + li - 1) % li], n_d = lw[(nb_idx + 1) % li];
                                if (gid_nb == 0 || (ovf_has_enc_deg[nb_d] && ovf_arc3[nb_d][encode_arc3(n_d, li, p_d)])) m1w++;
                            }
                            sp = su / (double)m2w;
                            if (li >= 7) {
                                sum_k1_unpart_ge7 += su;
                                sum_k1_part_ge7   += su / (double)std::max(1, m1w);
                                k1_ge7_part_m2    += sp;
                            }
                        } else {
                            int k4 = encode_arc4(link[(i + 1) % d], std::min(d, 9), link[(i + d - 1) % d], get_v_deg(1 + d + ((i + d - 1) % d)));
                            if (!alive_arc4[9][k4]) { killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed); return false; }
                            su = min_unpart_arc4[9][k4];
                            sp = min_part2_arc4[9][k4];
                            sum_k1_unpart_ge7 += su;
                            sum_k1_part_ge7   += sp;
                            k1_ge7_part_m2    += sp;
                        }
                        sum_k1_unpart_all += su;
                        sum_k1_part_all   += sp;
                    }

                    // Extract 6-cycle-immune local L_t Active clauses and tight R_2 evaluations for each R_2 slot t
                    struct TupleMetrics {
                        bool alive = false;
                        double r_unp = 0.0;
                        double r_p2  = 0.0;
                        double dart_unp = 0.0;
                        double dart_p3  = 0.0;
                    };
                    std::vector<std::vector<TupleMetrics>> slot_tuples(nR2);

                    for (int t = 0; t < nR2; ++t) {
                        if (outer_ids[t].empty()) continue;
                        int rv = W.R2[t];
                        int dr = r2_deg[t];
                        bool is_si = (1 + d <= rv && rv <= 2 * d);
                        int spi = is_si ? (rv - 1 - d) : ((rv - 1 - 2 * d) / 3);
                        int n_out = (int)outer_ids[t].size();

                        // Local 3-spoke R_2 window around spi (separating <=5-cycle protected in internally 6-connected G)
                        std::vector<bool> in_loc_u(nR2, false);
                        int sp_m1 = (spi + d - 1) % d, sp_p1 = (spi + 1) % d, sp_p2 = (spi + 2) % d;
                        for (int u = 0; u < nR2; ++u) {
                            int rvu = W.R2[u];
                            int spu = (1 + d <= rvu && rvu <= 2 * d) ? (rvu - 1 - d) : ((rvu - 1 - 2 * d) / 3);
                            if (spu == sp_m1 || spu == spi || spu == sp_p1 || (is_si && spu == sp_p2)) in_loc_u[u] = true;
                        }

                        // Build compact host list for L_t
                        std::vector<int> lt_gids;
                        std::unordered_map<int, int> gid_to_lt;
                        std::vector<uint32_t> lt_dmask;
                        std::vector<int> lt_z_pos; // -1 for fixed B_2 hosts, 0..n_out-1 for outer_ids[t]
                        auto add_lt_host = [&](int gid, uint32_t dmsk, int zpos) {
                            if (dmsk == 0 || gid_to_lt.count(gid)) return;
                            int idx = (int)lt_gids.size();
                            gid_to_lt[gid] = idx;
                            lt_gids.push_back(gid);
                            lt_dmask.push_back(dmsk);
                            lt_z_pos.push_back(zpos);
                        };
                        if (d < 32) add_lt_host(0, (1u << d), -1);
                        for (int j = 0; j < d; ++j) if (link[j] <= 8) add_lt_host(1 + j, (1u << link[j]), -1);
                        for (int u = 0; u < nR2; ++u) {
                            if (in_loc_u[u] && !outer_ids[u].empty()) {
                                add_lt_host(W.R2[u], (1u << r2_deg[u]), -1);
                            }
                        }
                        for (int p = 0; p < n_out; ++p) {
                            int zg = outer_ids[t][p];
                            if (zg >= 3000) {
                                add_lt_host(zg, (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8), p);
                            } else {
                                int c = zg - 2000;
                                bool chain_ok = (min_deg_uf[c] <= 8);
                                for (int cu : chain_u[c]) if (!in_loc_u[cu] || outer_ids[cu].empty()) chain_ok = false;
                                if (chain_ok) {
                                    uint32_t msk = 0;
                                    for (int dg = min_deg_uf[c]; dg <= 8; ++dg) msk |= (1u << dg);
                                    add_lt_host(zg, msk, p);
                                }
                            }
                        }

                        int VLT = (int)lt_gids.size();
                        std::vector<uint8_t> lt_adj(VLT * VLT, 0);
                        std::vector<std::vector<int>> lt_adj_vec(VLT);
                        auto add_lt_edge_gid = [&](int ga, int gb) {
                            auto ita = gid_to_lt.find(ga), itb = gid_to_lt.find(gb);
                            if (ita == gid_to_lt.end() || itb == gid_to_lt.end()) return;
                            int ia = ita->second, ib = itb->second;
                            if (ia != ib && !lt_adj[ia * VLT + ib]) {
                                lt_adj[ia * VLT + ib] = lt_adj[ib * VLT + ia] = 1;
                                lt_adj_vec[ia].push_back(ib);
                                lt_adj_vec[ib].push_back(ia);
                            }
                        };
                        for (int ia = 0; ia < VLT; ++ia) {
                            int ga = lt_gids[ia];
                            if (lt_z_pos[ia] == -1) {
                                for (int nb_g : rot_b2.at(ga)) add_lt_edge_gid(ga, nb_g);
                            } else {
                                int p = lt_z_pos[ia];
                                if (ga >= 3000) {
                                    add_lt_edge_gid(ga, outer_ids[t][p + 1]);
                                    add_lt_edge_gid(ga, rv);
                                    add_lt_edge_gid(ga, outer_ids[t][p - 1]);
                                } else {
                                    int c = ga - 2000;
                                    add_lt_edge_gid(ga, z_right_uf[c]);
                                    for (int cu : chain_u[c]) add_lt_edge_gid(ga, W.R2[cu]);
                                    add_lt_edge_gid(ga, z_left_uf[c]);
                                }
                            }
                        }

                        int hc_lt[16] = {0};
                        for (int ia = 0; ia < VLT; ++ia)
                            for (int dg = 5; dg < 16; ++dg) if (lt_dmask[ia] & (1u << dg)) hc_lt[dg]++;

                        std::set<std::vector<std::pair<int, int>>> uniq_z_reqs;
                        std::vector<std::vector<std::pair<int, int>>> z_reqs;
                        std::vector<uint8_t> used_lt(VLT, 0);
                        std::vector<int> phi_lt;
                        int anc_lt[16];
                        uint32_t cadj_lt[16];
                        bool leaf_killed_here = false;

                        for (const auto& cfg : active_cfgs) {
                            if (leaf_killed_here) break;
                            if (cfg.m > VLT || cfg.m > 16) continue;
                            bool deg_ok = true;
                            for (int dg = 5; dg <= cfg.max_deg; ++dg) if (cfg.dm_arr[dg] > hc_lt[dg]) { deg_ok = false; break; }
                            if (!deg_ok) continue;

                            for (int u = 0; u < cfg.m; ++u) {
                                uint32_t msk = 0;
                                for (int nb : cfg.int_adj[u]) msk |= (1u << nb);
                                cadj_lt[u] = msk;
                            }
                            for (int k = 0; k < cfg.m; ++k) {
                                int x = cfg.order[k];
                                anc_lt[k] = -1;
                                for (int p = 0; p < k; ++p) {
                                    int y = cfg.order[p];
                                    if (cadj_lt[x] & (1u << y)) { anc_lt[k] = y; break; }
                                }
                            }
                            phi_lt.assign(cfg.m, -1);
                            auto rec_lt = [&](auto& s_lt, int k) -> void {
                                if (leaf_killed_here) return;
                                if (k == cfg.m) {
                                    std::vector<std::pair<int, int>> rq;
                                    for (int u = 0; u < cfg.m; ++u) {
                                        int zp = lt_z_pos[phi_lt[u]];
                                        if (zp != -1) rq.push_back({zp, cfg.deg[u]});
                                    }
                                    std::sort(rq.begin(), rq.end());
                                    if (uniq_z_reqs.count(rq)) return;

                                    std::vector<int> phi_gid(cfg.m);
                                    std::vector<std::vector<int>> rf(cfg.m);
                                    for (int u = 0; u < cfg.m; ++u) {
                                        int ia = phi_lt[u];
                                        int ga = lt_gids[ia];
                                        int gu = cfg.deg[u];
                                        phi_gid[u] = ga;
                                        if (lt_z_pos[ia] == -1) {
                                            rf[u] = rot_b2.at(ga);
                                        } else {
                                            int p = lt_z_pos[ia];
                                            if (ga >= 3000) {
                                                rf[u].push_back(outer_ids[t][p + 1]);
                                                rf[u].push_back(rv);
                                                rf[u].push_back(outer_ids[t][p - 1]);
                                                for (int f = 0; f < gu - 3; ++f) rf[u].push_back(5000 + p * 16 + f);
                                            } else {
                                                int c = ga - 2000;
                                                rf[u].push_back(z_right_uf[c]);
                                                for (int cu : chain_u[c]) rf[u].push_back(W.R2[cu]);
                                                rf[u].push_back(z_left_uf[c]);
                                                int n_fr = gu - ((int)chain_u[c].size() + 2);
                                                if (n_fr < 0) return;
                                                for (int f = 0; f < n_fr; ++f) rf[u].push_back(5000 + p * 16 + f);
                                            }
                                            std::set<int> uq_r(rf[u].begin(), rf[u].end());
                                            if ((int)uq_r.size() != gu) return;
                                        }
                                    }
                                    if (check_rot_ok_rf(cfg, phi_gid, rf)) {
                                        if (rq.empty()) { leaf_killed_here = true; return; }
                                        uniq_z_reqs.insert(rq);
                                        z_reqs.push_back(std::move(rq));
                                    }
                                    return;
                                }
                                int x = cfg.order[k];
                                int gx = cfg.deg[x];
                                if (gx >= 32) return;
                                uint32_t gx_bit = (1u << gx);
                                int anb = anc_lt[k];
                                const auto& cands = (anb == -1) ? lt_adj_vec[0] : lt_adj_vec[phi_lt[anb]];
                                uint32_t x_msk = cadj_lt[x];
                                int n_iter = (anb == -1) ? VLT : (int)cands.size();
                                for (int ci = 0; ci < n_iter; ++ci) {
                                    int cand = (anb == -1) ? ci : cands[ci];
                                    if (used_lt[cand] || !(lt_dmask[cand] & gx_bit)) continue;
                                    bool ind_ok = true;
                                    int row = cand * VLT;
                                    for (int p = 0; p < k; ++p) {
                                        int y = cfg.order[p];
                                        bool in_E = (x_msk & (1u << y)) != 0;
                                        bool in_H = lt_adj[row + phi_lt[y]] != 0;
                                        if (in_E != in_H) { ind_ok = false; break; }
                                    }
                                    if (!ind_ok) continue;
                                    phi_lt[x] = cand;
                                    used_lt[cand] = 1;
                                    s_lt(s_lt, k + 1);
                                    used_lt[cand] = 0;
                                    phi_lt[x] = -1;
                                    if (leaf_killed_here) return;
                                }
                            };
                            rec_lt(rec_lt, 0);
                        }
                        if (leaf_killed_here) {
                            killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed);
                            return false;
                        }

                        // Precompute all 5^n_out outer degree tuples for slot t
                        int d_prev_r2 = r2_deg[(t + nR2 - 1) % nR2];
                        int d_nxt_r2  = r2_deg[(t + 1) % nR2];
                        std::vector<int> inner_arc, inner_gids;
                        inner_arc.push_back(d_nxt_r2);
                        inner_gids.push_back(W.R2[(t + 1) % nR2]);
                        if (is_si) {
                            inner_arc.push_back(link[(spi + 1) % d]);
                            inner_gids.push_back(1 + ((spi + 1) % d));
                            inner_arc.push_back(link[spi]);
                            inner_gids.push_back(1 + spi);
                        } else {
                            inner_arc.push_back(link[spi]);
                            inner_gids.push_back(1 + spi);
                        }
                        inner_arc.push_back(d_prev_r2);
                        inner_gids.push_back(W.R2[(t + nR2 - 1) % nR2]);

                        int r_u_ids_arr[12] = {-1};
                        int n_in_arc = (int)inner_arc.size();
                        for (int q = 0; q < n_in_arc; ++q) r_u_ids_arr[q] = inner_gids[q];
                        for (int p = 0; p < n_out; ++p) r_u_ids_arr[n_in_arc + p] = outer_ids[t][p];
                        FastM2Map fm_rt;
                        if (r2_reach_le8[t]) {
                            for (int q = 0; q < n_in_arc; ++q) {
                                int uq = inner_gids[q];
                                if (1 <= uq && uq <= d && link[uq - 1] >= 9) {
                                    std::vector<int> rw_clean = W.rot_w[uq - 1];
                                    for (int& x : rw_clean) if (W.deg_info(x).first == 2) x = -1;
                                    map_spoke_rot_fast(dr, rv, r_u_ids_arr, q, inner_arc[q], rw_clean, fm_rt);
                                } else {
                                    auto it_rb = rot_b2.find(uq);
                                    if (it_rb != rot_b2.end())
                                        map_spoke_rot_fast(dr, rv, r_u_ids_arr, q, inner_arc[q], it_rb->second, fm_rt);
                                }
                            }
                        }

                        int tot_tup = 1;
                        for (int p = 0; p < n_out; ++p) tot_tup *= 5;
                        slot_tuples[t].resize(tot_tup);

                        int min_z0 = (outer_ids[t][0] < 3000) ? min_deg_uf[outer_ids[t][0] - 2000] : 5;
                        int min_zlast = (outer_ids[t].back() < 3000) ? min_deg_uf[outer_ids[t].back() - 2000] : 5;

                        int full_lr_arr[12];
                        for (int q = 0; q < n_in_arc; ++q) full_lr_arr[q] = inner_arc[q];

                        for (int tup = 0; tup < tot_tup; ++tup) {
                            int tmp = tup;
                            int outer[6];
                            for (int p = 0; p < n_out; ++p) {
                                outer[p] = 5 + (tmp % 5);
                                full_lr_arr[n_in_arc + p] = outer[p];
                                tmp /= 5;
                            }
                            if (outer[0] < min_z0 || outer[n_out - 1] < min_zlast) continue;

                            bool hit_clause = false;
                            for (const auto& rq : z_reqs) {
                                bool all_m = true;
                                for (auto [zp, dg] : rq) if (outer[zp] != dg) { all_m = false; break; }
                                if (all_m) { hit_clause = true; break; }
                            }
                            if (hit_clause) continue;

                            int mb_r = exact_M_map.at(encode_cyclic_canon_arr(full_lr_arr, dr));
                            if (mb_r == NEG_INF_CHARGE) continue;

                            bool outer_alive = true;
                            for (int oi = 0; oi < n_out; ++oi) {
                                int dz = outer[oi];
                                int d_tri_nb = full_lr_arr[n_in_arc + oi - 1];
                                int k2a = encode_arc2(dr, d_tri_nb), k2b = encode_arc2(d_tri_nb, dr);
                                if (!alive_arc2[dz][k2a] && !alive_arc2[dz][k2b]) { outer_alive = false; break; }
                            }
                            if (!outer_alive) continue;

                            int m2_r = word_m2_upper_arr(dr, full_lr_arr);
                            if (r2_reach_le8[t]) {
                                auto deg_of_rt_gid = [&](int gid) -> int {
                                    int db2 = deg_of_b2_gid(gid);
                                    if (db2 >= 5) return db2;
                                    for (int p = 0; p < n_out; ++p) if (outer_ids[t][p] == gid) return outer[p];
                                    return -1;
                                };
                                m2_r = std::min(m2_r, eval_fast_tight_m2(dr, full_lr_arr, r_u_ids_arr, fm_rt, deg_of_rt_gid));
                            }

                            double r_unp = (r2_reach_le8[t] && dr >= 7 && mb_r < 0) ? (double)(-mb_r) : 0.0;
                            double r_p2  = (r2_reach_le8[t] && dr >= 7 && mb_r < 0) ? (double)(-mb_r) / (double)m2_r : 0.0;
                            double d_unp = 0.0, d_p3 = 0.0;
                            if (r2_reach_le8[t]) {
                                for (int oi = 0; oi < n_out; ++oi) {
                                    int dz = outer[oi];
                                    if (dz >= 7) {
                                        int d_tri_nb = full_lr_arr[n_in_arc + oi - 1];
                                        int k2a = encode_arc2(dr, d_tri_nb), k2b = encode_arc2(d_tri_nb, dr);
                                        double d3 = 1e18;
                                        if (alive_arc2[dz][k2a]) d3 = std::min(d3, min_dart3_arc2[dz][k2a]);
                                        if (alive_arc2[dz][k2b]) d3 = std::min(d3, min_dart3_arc2[dz][k2b]);
                                        d_unp += d3;
                                        d_p3  += d3 / (double)m2_r;
                                    }
                                }
                            }
                            slot_tuples[t][tup] = TupleMetrics{true, r_unp, r_p2, d_unp, d_p3};
                        }
                    }

                    // Exact 5-state cyclic DP around R_2(0) for BOTH k=2 (alpha=0) and k=3 (alpha=alpha_k3)
                    const double INF_D = 1e18;
                    double best_k2_r2_unp = INF_D, best_k2_r2_part = INF_D;
                    double best_k3_r23_unp = INF_D, best_k3_r23_part = INF_D;

                    for (int first_t_deg = 5; first_t_deg <= 9; ++first_t_deg) {
                        double dp_k2u[10], dp_k2p[10], dp_k3u[10], dp_k3p[10];
                        for (int x = 5; x <= 9; ++x) dp_k2u[x] = dp_k2p[x] = dp_k3u[x] = dp_k3p[x] = INF_D;
                        dp_k2u[first_t_deg] = dp_k2p[first_t_deg] = dp_k3u[first_t_deg] = dp_k3p[first_t_deg] = 0.0;

                        for (int t = 0; t < nR2; ++t) {
                            int rv = W.R2[t];
                            int dr = r2_deg[t];
                            if (dr == -1) {
                                double m2u = INF_D, m2p = INF_D, m3u = INF_D, m3p = INF_D;
                                for (int x = 5; x <= 9; ++x) {
                                    m2u = std::min(m2u, dp_k2u[x]); m2p = std::min(m2p, dp_k2p[x]);
                                    m3u = std::min(m3u, dp_k3u[x]); m3p = std::min(m3p, dp_k3p[x]);
                                }
                                for (int x = 5; x <= 9; ++x) {
                                    dp_k2u[x] = m2u; dp_k2p[x] = m2p; dp_k3u[x] = m3u; dp_k3p[x] = m3p;
                                }
                                continue;
                            }
                            int d_prev_r2 = r2_deg[(t + nR2 - 1) % nR2];
                            int d_nxt_r2  = r2_deg[(t + 1) % nR2];
                            bool is_si = (rv >= 1 + d && rv <= 2 * d);
                            if (!is_si && (d_prev_r2 == -1 || d_nxt_r2 == -1)) {
                                if (t == nR2 - 1) {
                                    for (int x = 5; x <= 9; ++x)
                                        if (x != first_t_deg) dp_k2u[x] = dp_k2p[x] = dp_k3u[x] = dp_k3p[x] = INF_D;
                                }
                                continue;
                            }

                            double nk2u[10], nk2p[10], nk3u[10], nk3p[10];
                            for (int x = 5; x <= 9; ++x) nk2u[x] = nk2p[x] = nk3u[x] = nk3p[x] = INF_D;

                            if (dr >= 9) {
                                double add_u  = r2_reach_le8[t] ? r2_unpart[t] : 0.0;
                                double add_p2 = r2_reach_le8[t] ? r2_part2[t]  : 0.0;
                                double add_p3 = (1.0 - alpha_k3) * add_p2;
                                for (int dp_prev = 5; dp_prev <= 9; ++dp_prev) {
                                    if (dp_k3p[dp_prev] >= INF_D / 2) continue;
                                    for (int dp_cur = 5; dp_cur <= 9; ++dp_cur) {
                                        if (t == nR2 - 1 && dp_cur != first_t_deg) continue;
                                        nk2u[dp_cur] = std::min(nk2u[dp_cur], dp_k2u[dp_prev] + add_u);
                                        nk2p[dp_cur] = std::min(nk2p[dp_cur], dp_k2p[dp_prev] + add_p2);
                                        nk3u[dp_cur] = std::min(nk3u[dp_cur], dp_k3u[dp_prev] + add_u);
                                        nk3p[dp_cur] = std::min(nk3p[dp_cur], dp_k3p[dp_prev] + add_p3);
                                    }
                                }
                            } else {
                                int n_out = (int)outer_ids[t].size();
                                int n_mid = std::max(0, n_out - 2);
                                int tot_mid = 1;
                                for (int q = 0; q < n_mid; ++q) tot_mid *= 5;
                                int pow5_last = 1;
                                for (int q = 0; q < n_out - 1; ++q) pow5_last *= 5;

                                for (int dp_prev = 5; dp_prev <= 9; ++dp_prev) {
                                    if (dp_k3p[dp_prev] >= INF_D / 2) continue;
                                    for (int dp_cur = 5; dp_cur <= 9; ++dp_cur) {
                                        if (n_out == 1 && dp_prev != dp_cur) continue;
                                        if (t == nR2 - 1 && dp_cur != first_t_deg) continue;
                                        for (int mid_m = 0; mid_m < tot_mid; ++mid_m) {
                                            int tup = (n_out == 1)
                                                      ? (dp_cur - 5)
                                                      : ((dp_prev - 5) + 5 * mid_m + pow5_last * (dp_cur - 5));
                                            const auto& tm = slot_tuples[t][tup];
                                            if (!tm.alive) continue;
                                            nk2u[dp_cur] = std::min(nk2u[dp_cur], dp_k2u[dp_prev] + tm.r_unp);
                                            nk2p[dp_cur] = std::min(nk2p[dp_cur], dp_k2p[dp_prev] + tm.r_p2);
                                            nk3u[dp_cur] = std::min(nk3u[dp_cur], dp_k3u[dp_prev] + tm.r_unp + tm.dart_unp);
                                            nk3p[dp_cur] = std::min(nk3p[dp_cur], dp_k3p[dp_prev] + (1.0 - alpha_k3) * tm.r_p2 + alpha_k3 * tm.dart_p3);
                                        }
                                    }
                                }
                            }
                            for (int x = 5; x <= 9; ++x) {
                                dp_k2u[x] = nk2u[x]; dp_k2p[x] = nk2p[x];
                                dp_k3u[x] = nk3u[x]; dp_k3p[x] = nk3p[x];
                            }
                        }
                        best_k2_r2_unp   = std::min(best_k2_r2_unp,   dp_k2u[first_t_deg]);
                        best_k2_r2_part  = std::min(best_k2_r2_part,  dp_k2p[first_t_deg]);
                        best_k3_r23_unp  = std::min(best_k3_r23_unp,  dp_k3u[first_t_deg]);
                        best_k3_r23_part = std::min(best_k3_r23_part, dp_k3p[first_t_deg]);
                    }

                    if (best_k3_r23_part >= INF_D / 2) {
                        killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed);
                        return false;
                    }

                    double tot_k2_unpart_ge7 = sum_k1_unpart_ge7 + best_k2_r2_unp;
                    double tot_k2_part_ge7   = k1_ge7_part_m2 + best_k2_r2_part;
                    double tot_k2_unpart_all = tot_k2_unpart_ge7;
                    double tot_k2_part_all   = tot_k2_part_ge7;
                    double min_extra_k3_unpart_ge7 = best_k3_r23_unp;
                    double min_extra_k3_part_ge7   = best_k3_r23_part;

                    surviving_ovf_leaves.fetch_add(1, std::memory_order_relaxed);

                    if (sum_k1_unpart_ge7 + 1e-9 < ub) fail_k1_unpart_ge7.fetch_add(1, std::memory_order_relaxed);
                    if (sum_k1_part_ge7 + 1e-9 < ub) {
                        fail_k1_part_ge7.fetch_add(1, std::memory_order_relaxed);
                        std::lock_guard<std::mutex> lk(stat_mtx);
                        worst_def_k1_part = std::max(worst_def_k1_part, (double)ub - sum_k1_part_ge7);
                    }

                    if (tot_k2_unpart_ge7 + 1e-9 < ub) {
                        fail_k2_unpart_ge7.fetch_add(1, std::memory_order_relaxed);
                        std::lock_guard<std::mutex> lk(stat_mtx);
                        worst_def_k2_unpart_ge7 = std::max(worst_def_k2_unpart_ge7, (double)ub - tot_k2_unpart_ge7);
                    }
                    if (tot_k2_unpart_all + 1e-9 < ub) fail_k2_unpart_all.fetch_add(1, std::memory_order_relaxed);
                    if (tot_k2_part_all + 1e-9 < ub) {
                        fail_k2_part_all.fetch_add(1, std::memory_order_relaxed);
                        std::lock_guard<std::mutex> lk(stat_mtx);
                        worst_def_k2_part_all = std::max(worst_def_k2_part_all, (double)ub - tot_k2_part_all);
                    }

                    if (tot_k2_part_ge7 + 1e-9 < ub) {
                        fail_k2_part_ge7.fetch_add(1, std::memory_order_relaxed);
                        double def2 = (double)ub - tot_k2_part_ge7;
                        {
                            std::lock_guard<std::mutex> lk(stat_mtx);
                            if (def2 > worst_def_k2_part_ge7) {
                                worst_def_k2_part_ge7 = def2;
                                std::ostringstream oss;
                                oss << "d=" << d << " link=";
                                for (int x : link) oss << x;
                                oss << " ub=" << ub << " k2_part_ge7_cap=" << tot_k2_part_ge7 << " vars=[";
                                for (int k = 0; k < nv; ++k) { if (k) oss << ","; oss << vars[k] << ":" << val_of_var[vars[k]]; }
                                oss << "]";
                                witness_k2_part_ge7 = oss.str();
                            }
                        }
                    }

                    double tot_k3_unpart_ge7 = sum_k1_unpart_ge7 + min_extra_k3_unpart_ge7;
                    double tot_k3_part_ge7   = (1.0 - alpha_k3) * k1_ge7_part_m2 + min_extra_k3_part_ge7;
                    if (tot_k3_unpart_ge7 + 1e-9 < ub) {
                        fail_k3_unpart_ge7.fetch_add(1, std::memory_order_relaxed);
                    }
                    bool failed_k3 = false;
                    if (tot_k3_part_ge7 + 1e-9 < ub) {
                        failed_k3 = true;
                        fail_k3_part_ge7.fetch_add(1, std::memory_order_relaxed);
                        double def3 = (double)ub - tot_k3_part_ge7;
                        std::lock_guard<std::mutex> lk(stat_mtx);
                        if (def3 > worst_def_k3_part_ge7) {
                            worst_def_k3_part_ge7 = def3;
                            std::ostringstream oss;
                            oss << "d=" << d << " link=";
                            for (int x : link) oss << x;
                            oss << " ub=" << ub << " k2_cap=" << tot_k2_part_ge7 << " r23_comb=" << min_extra_k3_part_ge7 << " tot_k3=" << tot_k3_part_ge7 << " vars=[";
                            for (int k = 0; k < nv; ++k) { if (k) oss << ","; oss << vars[k] << ":" << val_of_var[vars[k]]; }
                            oss << "]";
                            witness_k3_part_ge7 = oss.str();
                        }
                    }
                    return (alpha_k3 == 0.0) ? (tot_k2_part_ge7 + 1e-9 < ub) : failed_k3;
            };

            // Stage B.1: Coarsened DFS over rule-referenced variables pd_vars (matching fast_compress)
            std::vector<Inst> allc = plus_t;
            allc.insert(allc.end(), minus_t.begin(), minus_t.end());
            std::set<int> pd_set;
            for (const auto& I : allc) for (const auto& cd : I.conds) pd_set.insert(cd.var_code);
            decltype(reqs) reqs_S;
            for (const auto& r : reqs) {
                bool sub = true;
                for (auto [vc, _] : r.req) if (!pd_set.count(vc)) { sub = false; break; }
                if (sub) reqs_S.push_back(r);
            }
            std::vector<int> pd_vars(pd_set.begin(), pd_set.end());
            std::sort(pd_vars.begin(), pd_vars.end(), [](int a, int b) {
                return site_key(a) < site_key(b);
            });
            int npd = (int)pd_vars.size();
            std::vector<int> r2_pd_indices;
            for (int k = 0; k < npd; ++k) {
                if (pd_vars[k] < 300) r2_pd_indices.push_back(k);
            }
            int npd_r2 = (int)r2_pd_indices.size();
            std::unordered_map<int, int> pd_pos;
            for (int k = 0; k < npd; ++k) pd_pos[pd_vars[k]] = k;

            std::vector<std::vector<std::vector<int>>> pd_classes(npd);
            std::vector<std::vector<std::vector<int>>> pd_kp(npd), pd_sm(npd), pd_km(npd), pd_sr(npd), pd_kr(npd);
            for (int k = 0; k < npd; ++k) {
                pd_classes[k] = classes_of(pd_vars[k], allc);
                int nb = (int)pd_classes[k].size();
                pd_kp[k].resize(nb); pd_sm[k].resize(nb); pd_km[k].resize(nb); pd_sr[k].resize(nb); pd_kr[k].resize(nb);
            }
            int init_p = 0, init_sure_m = 0;
            for (size_t t = 0; t < plus_t.size(); ++t) {
                init_p += plus_t[t].weight;
                for (const auto& cd : plus_t[t].conds) {
                    int k = pd_pos.at(cd.var_code);
                    for (int b = 0; b < (int)pd_classes[k].size(); ++b) {
                        int rep = pd_classes[k][b][0];
                        if (!(cd.lo <= rep && rep <= cd.hi)) pd_kp[k][b].push_back((int)t);
                    }
                }
            }
            std::vector<int> pd_rem_m(minus_t.size());
            for (size_t t = 0; t < minus_t.size(); ++t) {
                pd_rem_m[t] = (int)minus_t[t].conds.size();
                if (pd_rem_m[t] == 0) init_sure_m += minus_t[t].weight;
                for (const auto& cd : minus_t[t].conds) {
                    int k = pd_pos.at(cd.var_code);
                    for (int b = 0; b < (int)pd_classes[k].size(); ++b) {
                        int rep = pd_classes[k][b][0];
                        if (cd.lo <= rep && rep <= cd.hi) pd_sm[k][b].push_back((int)t);
                        else pd_km[k][b].push_back((int)t);
                    }
                }
            }
            int nr_S = (int)reqs_S.size();
            std::vector<int> pd_rem_r(nr_S);
            for (int r = 0; r < nr_S; ++r) {
                pd_rem_r[r] = (int)reqs_S[r].req.size();
                for (auto [vc, dg] : reqs_S[r].req) {
                    int k = pd_pos.at(vc);
                    for (int b = 0; b < (int)pd_classes[k].size(); ++b) {
                        const auto& S = pd_classes[k][b];
                        if (S.size() == 1 && S[0] == dg) pd_sr[k][b].push_back(r);
                        else pd_kr[k][b].push_back(r);
                    }
                }
            }

            std::vector<int> pd_dead_p(plus_t.size(), 0), pd_dead_m(minus_t.size(), 0), pd_dead_r(nr_S, 0);
            std::vector<int> pd_choice(npd, 0);
            bool has_ge7_spoke = false;
            for (int x : link) {
                if (x >= 7) has_ge7_spoke = true;
            }
            const bool word_all_spokes_le8 = true; // Unified 125-state Coupled DP handles ALL words (including link[i]==9)!

            // Precompute exact coupled (R_2 + R_3) 5x5 transfer matrices ONCE per word (heap-allocated for macOS 512KB worker thread stack)!
            const double INF_DP = 1e18;
            using Mat5 = std::array<std::array<double, 5>, 5>;
            Mat5 inf_mat5;
            for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) inf_mat5[a][b] = INF_DP;
            std::vector<Mat5> word_r2_tmat(d * 2 * 125, inf_mat5);
            auto tmat_idx = [&](int spi, int is_si, int b_pr, int b_dr, int b_nx) -> int {
                return (((spi * 2 + is_si) * 5 + b_pr) * 5 + b_dr) * 5 + b_nx;
            };
            {
                for (int spi = 0; spi < d; ++spi)
                for (int is_si = 0; is_si < 2; ++is_si) {
                    if (!is_si && link[spi] >= 9) continue; // handled via sentinel gap reset
                    bool reach_slot = is_si ? (link[spi] <= 8 || link[(spi + 1) % d] <= 8) : (link[spi] <= 8);
                    for (int b_pr = 0; b_pr < 5; ++b_pr)
                    for (int b_dr = 0; b_dr < 5; ++b_dr)
                    for (int b_nx = 0; b_nx < 5; ++b_nx) {
                        auto& tm = word_r2_tmat[tmat_idx(spi, is_si, b_pr, b_dr, b_nx)];

                        int dr = 5 + b_dr;
                        int d_prev_r2 = 5 + b_pr;
                        int d_nxt_r2  = 5 + b_nx;
                        if (dr >= 9) {
                            bool alive9 = false;
                            double p2_9 = 0.0;
                            if (is_si) {
                                int k4 = encode_arc4(d_nxt_r2, link[(spi + 1) % d], link[spi], d_prev_r2);
                                alive9 = alive_comb3_arc4[9][k4];
                                p2_9   = min_part2_arc4[9][k4];
                            } else {
                                int k3 = encode_arc3(d_nxt_r2, link[spi], d_prev_r2);
                                alive9 = alive_comb3_arc3[9][k3];
                                p2_9   = min_part2_arc3[9][k3];
                            }
                            if (alive9) {
                                double add_p = reach_slot ? (1.0 - alpha_k3) * p2_9 : 0.0;
                                for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) tm[a][b] = add_p;
                            }
                            continue;
                        }

                        int full_lr[12];
                        int n_in = 0;
                        if (is_si) {
                            full_lr[0] = d_nxt_r2; full_lr[1] = link[(spi + 1) % d];
                            full_lr[2] = link[spi]; full_lr[3] = d_prev_r2;
                            n_in = 4;
                        } else {
                            full_lr[0] = d_nxt_r2; full_lr[1] = link[spi]; full_lr[2] = d_prev_r2;
                            n_in = 3;
                        }

                        int n_outer = dr - n_in;
                        if (n_outer < 1) continue;
                        int n_mid = std::max(0, n_outer - 2);
                        int total_mid = 1;
                        for (int q = 0; q < n_mid; ++q) total_mid *= 5;

                        auto eval_pair = [&](int dp_prev, int dp_cur) -> double {
                            double best_val = INF_DP;
                            for (int mask = 0; mask < total_mid; ++mask) {
                                if (n_outer == 1) {
                                    full_lr[n_in] = dp_cur;
                                } else {
                                    full_lr[n_in] = dp_prev;
                                    int tmp = mask;
                                    for (int q = 0; q < n_mid; ++q) { full_lr[n_in + 1 + q] = 5 + (tmp % 5); tmp /= 5; }
                                    full_lr[n_in + n_outer - 1] = dp_cur;
                                }
                                int mb_r = exact_M_map.at(encode_cyclic_canon_arr(full_lr, dr));
                                if (mb_r == NEG_INF_CHARGE) continue;

                                int m2_r = word_m2_upper_arr(dr, full_lr);
                                double r_p2 = (reach_slot && dr >= 7 && mb_r < 0) ? (double)(-mb_r) / (double)m2_r : 0.0;
                                double dart_part_sum = 0.0;
                                bool outer_alive = true;
                                for (int oi = 0; oi < n_outer; ++oi) {
                                    int dz = full_lr[n_in + oi];
                                    int d_tri_nb = full_lr[n_in + oi - 1];
                                    int k2a = encode_arc2(dr, d_tri_nb);
                                    int k2b = encode_arc2(d_tri_nb, dr);
                                    if (!alive_arc2[dz][k2a] && !alive_arc2[dz][k2b]) { outer_alive = false; break; }
                                    if (reach_slot && dz >= 7) {
                                        double d3 = 1e18;
                                        if (alive_arc2[dz][k2a]) d3 = std::min(d3, min_dart3_arc2[dz][k2a]);
                                        if (alive_arc2[dz][k2b]) d3 = std::min(d3, min_dart3_arc2[dz][k2b]);
                                        dart_part_sum += d3 / (double)m2_r;
                                    }
                                }
                                if (!outer_alive) continue;
                                best_val = std::min(best_val, (1.0 - alpha_k3) * r_p2 + alpha_k3 * dart_part_sum);
                            }
                            return best_val;
                        };

                        if (n_outer == 1) {
                            for (int bt_out = 0; bt_out < 5; ++bt_out) {
                                double v = eval_pair(5 + bt_out, 5 + bt_out);
                                if (is_si && dr == 5) tm[bt_out][bt_out] = v;
                                else {
                                    for (int bt_in = 0; bt_in < 5; ++bt_in) tm[bt_in][bt_out] = v;
                                }
                            }
                        } else {
                            for (int bt_in = 0; bt_in < 5; ++bt_in) {
                                for (int bt_out = 0; bt_out < 5; ++bt_out) {
                                    if (is_si && dr == 5 && bt_in != bt_out) continue;
                                    tm[bt_in][bt_out] = eval_pair(5 + bt_in, 5 + bt_out);
                                }
                            }
                        }
                    }
                }
            }

            // Precompute segment geometry & ALL valid WordSpokeTrans ONCE per word!
            struct WordSpokeTrans {
                uint8_t st_in;
                uint8_t st_out;
                uint8_t b_pr;
                uint8_t b_sp;
                uint8_t b_sc;
                uint8_t np;
                uint8_t priv_b[3];
                double comb3;
                Mat5 tmat;
            };

            int vc_prev_s[20], vc_s_prev[20], vc_s_cur[20];
            std::vector<int> seg_priv_vcs[20], seg_r2_priv_slots[20], seg_local_reqs[20], seg_only_reqs[20];
            int vc_spoke_step[600];
            for (int k = 0; k < 600; ++k) vc_spoke_step[k] = 999;

            for (int i = 0; i < d; ++i) {
                const auto& prev_seg = W.seg[(i + d - 1) % d];
                vc_prev_s[i] = W.deg_info(prev_seg[prev_seg.size() - 2]).second;
                vc_s_prev[i] = 100 + ((i + d - 1) % d);
                vc_s_cur[i]  = 100 + i;
                std::set<int> only_set = {vc_s_prev[i], vc_s_cur[i]};
                for (size_t j = 1; j + 1 < W.seg[i].size(); ++j) {
                    auto [kd, vc] = W.deg_info(W.seg[i][j]);
                    if (kd == 1) {
                        seg_priv_vcs[i].push_back(vc);
                        seg_r2_priv_slots[i].push_back(W.r2idx.at(W.seg[i][j]));
                        only_set.insert(vc);
                    }
                }
                std::set<int> loc_set = only_set;
                loc_set.insert(vc_prev_s[i]);
                for (int r = 0; r < nr; ++r) {
                    bool sub_loc = true, sub_only = true;
                    for (auto [vc, _] : reqs[r].req) {
                        if (!loc_set.count(vc)) { sub_loc = false; sub_only = false; break; }
                        if (!only_set.count(vc)) sub_only = false;
                    }
                    if (sub_loc) seg_local_reqs[i].push_back(r);
                    if (sub_only) seg_only_reqs[i].push_back(r);
                }
            }
            vc_spoke_step[vc_s_prev[0]] = -1;
            for (int i = 0; i < d; ++i) {
                for (int vc : seg_priv_vcs[i]) vc_spoke_step[vc] = i;
                if (vc_spoke_step[vc_s_cur[i]] == 999) vc_spoke_step[vc_s_cur[i]] = i;
            }
            std::vector<int> walk_reqs_at_spoke[20];
            for (int r = 0; r < nr; ++r) {
                int mx_i = 0;
                for (auto [rvc, _] : reqs[r].req) mx_i = std::max(mx_i, vc_spoke_step[rvc]);
                if (mx_i >= 0 && mx_i < d) walk_reqs_at_spoke[mx_i].push_back(r);
            }

            // 6-cycle-immune 1-spoke L_t^{(1)} + tight m2_r evaluator for R_2 slot rv inside build_seg
            auto eval_local_rt_tmat = [&](int rv, int dr, bool is_si, int spi,
                                          int d_prev_r2, int gid_prev_r2,
                                          int d_nxt_r2,  int gid_nxt_r2,
                                          const std::unordered_map<int, std::vector<int>>& known_rots,
                                          auto&& deg_of_known_gid,
                                          Mat5& out_tm) -> bool {
                out_tm = inf_mat5;
                bool reach_slot = is_si ? (link[spi] <= 8 || link[(spi + 1) % d] <= 8) : (link[spi] <= 8);
                if (dr >= 9) {
                    out_tm = word_r2_tmat[tmat_idx(spi, is_si ? 1 : 0, d_prev_r2 - 5, 4, d_nxt_r2 - 5)];
                    for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) if (out_tm[a][b] < INF_DP / 2) return true;
                    return false;
                }
                int n_in = is_si ? 4 : 3;
                int n_out = dr - n_in;
                if (n_out < 1) return false;

                int inner_arc[4], inner_gids[4];
                inner_arc[0] = d_nxt_r2; inner_gids[0] = gid_nxt_r2;
                if (is_si) {
                    inner_arc[1] = link[(spi + 1) % d]; inner_gids[1] = 1 + ((spi + 1) % d);
                    inner_arc[2] = link[spi];           inner_gids[2] = 1 + spi;
                    inner_arc[3] = d_prev_r2;           inner_gids[3] = gid_prev_r2;
                } else {
                    inner_arc[1] = link[spi];           inner_gids[1] = 1 + spi;
                    inner_arc[2] = d_prev_r2;           inner_gids[2] = gid_prev_r2;
                }

                int out_gids[6];
                for (int p = 0; p < n_out; ++p) out_gids[p] = 6000 + p;

                bool isu_prev = (1 + d <= gid_prev_r2 && gid_prev_r2 <= 2 * d);
                int spi_prev  = isu_prev ? (gid_prev_r2 - 1 - d) : ((gid_prev_r2 - 1 - 2 * d) / 3);
                int nou_prev  = (d_prev_r2 <= 8) ? (d_prev_r2 - (isu_prev ? 4 : 3)) : -1;
                int r_prev2   = W.r2prev.at(gid_prev_r2);

                bool isu_nxt  = (1 + d <= gid_nxt_r2 && gid_nxt_r2 <= 2 * d);
                int spi_nxt   = isu_nxt ? (gid_nxt_r2 - 1 - d) : ((gid_nxt_r2 - 1 - 2 * d) / 3);
                int nou_nxt   = (d_nxt_r2 <= 8) ? (d_nxt_r2 - (isu_nxt ? 4 : 3)) : -1;
                int r_nxt2    = W.r2next.at(gid_nxt_r2);

                std::unordered_map<int, std::vector<int>> loc_rot = known_rots;
                {
                    std::vector<int> rb;
                    for (int q = 0; q < n_in; ++q) rb.push_back(inner_gids[q]);
                    for (int p = 0; p < n_out; ++p) rb.push_back(out_gids[p]);
                    loc_rot[rv] = std::move(rb);
                }
                if (d_prev_r2 <= 8 && !loc_rot.count(gid_prev_r2) && nou_prev >= 1) {
                    std::vector<int> rp;
                    rp.push_back(rv);
                    if (isu_prev) rp.push_back(1 + ((spi_prev + 1) % d));
                    rp.push_back(1 + spi_prev);
                    rp.push_back(r_prev2);
                    for (int f = 0; f < nou_prev - 1; ++f) rp.push_back(7100 + f);
                    rp.push_back(out_gids[0]);
                    loc_rot[gid_prev_r2] = std::move(rp);
                }
                if (d_nxt_r2 <= 8 && !loc_rot.count(gid_nxt_r2) && nou_nxt >= 1) {
                    std::vector<int> rn;
                    rn.push_back(r_nxt2);
                    if (isu_nxt) rn.push_back(1 + ((spi_nxt + 1) % d));
                    rn.push_back(1 + spi_nxt);
                    rn.push_back(rv);
                    rn.push_back(out_gids[n_out - 1]);
                    for (int f = 0; f < nou_nxt - 1; ++f) rn.push_back(7200 + f);
                    loc_rot[gid_nxt_r2] = std::move(rn);
                }

                // Determine exact shared left/right face corners of z_0 and z_{n_out-1} with gid_prev_r2 and gid_nxt_r2
                int z0_left_corner = -1;
                if (loc_rot.count(gid_prev_r2)) {
                    const auto& rp = loc_rot[gid_prev_r2];
                    int szp = (int)rp.size();
                    for (int idx = 0; idx < szp; ++idx) {
                        if (rp[idx] == rv) {
                            // rp = [..., rv, ..., out_gids[0]] -> corner before out_gids[0] is at (idx - 2 + szp) % szp
                            assert(rp[(idx + szp - 1) % szp] == out_gids[0]);
                            z0_left_corner = rp[(idx + szp - 2) % szp];
                            break;
                        }
                    }
                }
                int zlast_right_corner = -1;
                if (loc_rot.count(gid_nxt_r2)) {
                    const auto& rn = loc_rot[gid_nxt_r2];
                    int szn = (int)rn.size();
                    for (int idx = 0; idx < szn; ++idx) {
                        if (rn[idx] == rv) {
                            assert(rn[(idx + 1) % szn] == out_gids[n_out - 1]);
                            zlast_right_corner = rn[(idx + 2) % szn];
                            break;
                        }
                    }
                }

                // Build compact host list for L_t^{(1)}
                std::vector<int> lt_gids;
                std::unordered_map<int, int> gid_to_lt;
                std::vector<uint32_t> lt_dmask;
                std::vector<int> lt_z_pos;
                auto add_lt_h = [&](int gid, uint32_t msk, int zp) {
                    if (msk == 0 || gid_to_lt.count(gid)) return;
                    int idx = (int)lt_gids.size();
                    gid_to_lt[gid] = idx;
                    lt_gids.push_back(gid);
                    lt_dmask.push_back(msk);
                    lt_z_pos.push_back(zp);
                };
                for (const auto& [gid, rot_vec] : loc_rot) {
                    int sz = (int)rot_vec.size();
                    if (sz >= 5 && sz < 32) add_lt_h(gid, (1u << sz), -1);
                }
                for (int p = 0; p < n_out; ++p) {
                    add_lt_h(out_gids[p], (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8), p);
                }

                int VLT = (int)lt_gids.size();
                std::vector<uint8_t> lt_adj(VLT * VLT, 0);
                std::vector<std::vector<int>> lt_adj_vec(VLT);
                auto add_e = [&](int ga, int gb) {
                    auto ita = gid_to_lt.find(ga), itb = gid_to_lt.find(gb);
                    if (ita == gid_to_lt.end() || itb == gid_to_lt.end()) return;
                    int ia = ita->second, ib = itb->second;
                    if (ia != ib && !lt_adj[ia * VLT + ib]) {
                        lt_adj[ia * VLT + ib] = lt_adj[ib * VLT + ia] = 1;
                        lt_adj_vec[ia].push_back(ib);
                        lt_adj_vec[ib].push_back(ia);
                    }
                };
                for (int ia = 0; ia < VLT; ++ia) {
                    int ga = lt_gids[ia];
                    if (lt_z_pos[ia] == -1) {
                        for (int nb : loc_rot.at(ga)) add_e(ga, nb);
                    } else {
                        int p = lt_z_pos[ia];
                        int right_nb = (p + 1 < n_out) ? out_gids[p + 1] : gid_nxt_r2;
                        int left_nb  = (p > 0)         ? out_gids[p - 1] : gid_prev_r2;
                        add_e(ga, right_nb);
                        add_e(ga, rv);
                        add_e(ga, left_nb);
                        if (p == n_out - 1 && zlast_right_corner != -1) add_e(ga, zlast_right_corner);
                        if (p == 0 && z0_left_corner != -1)             add_e(ga, z0_left_corner);
                    }
                }

                int hc_lt[16] = {0};
                for (int ia = 0; ia < VLT; ++ia)
                    for (int dg = 5; dg < 16; ++dg) if (lt_dmask[ia] & (1u << dg)) hc_lt[dg]++;

                std::set<std::vector<std::pair<int, int>>> uniq_z_reqs;
                std::vector<std::vector<std::pair<int, int>>> z_reqs;
                std::vector<uint8_t> used_lt(VLT, 0);
                std::vector<int> phi_lt;
                int anc_lt[16];
                uint32_t cadj_lt[16];
                bool slot_dead = false;

                for (const auto& cfg : active_cfgs) {
                    if (slot_dead) break;
                    if (cfg.m > VLT || cfg.m > 16) continue;
                    bool deg_ok = true;
                    for (int dg = 5; dg <= cfg.max_deg; ++dg) if (cfg.dm_arr[dg] > hc_lt[dg]) { deg_ok = false; break; }
                    if (!deg_ok) continue;

                    for (int u = 0; u < cfg.m; ++u) {
                        uint32_t msk = 0;
                        for (int nb : cfg.int_adj[u]) msk |= (1u << nb);
                        cadj_lt[u] = msk;
                    }
                    for (int k = 0; k < cfg.m; ++k) {
                        int x = cfg.order[k];
                        anc_lt[k] = -1;
                        for (int p = 0; p < k; ++p) {
                            int y = cfg.order[p];
                            if (cadj_lt[x] & (1u << y)) { anc_lt[k] = y; break; }
                        }
                    }
                    phi_lt.assign(cfg.m, -1);
                    auto rec_lt = [&](auto& s_lt, int k) -> void {
                        if (slot_dead) return;
                        if (k == cfg.m) {
                            std::vector<std::pair<int, int>> rq;
                            for (int u = 0; u < cfg.m; ++u) {
                                int zp = lt_z_pos[phi_lt[u]];
                                if (zp != -1) rq.push_back({zp, cfg.deg[u]});
                            }
                            std::sort(rq.begin(), rq.end());
                            if (uniq_z_reqs.count(rq)) return;

                            std::vector<int> phi_gid(cfg.m);
                            std::vector<std::vector<int>> rf(cfg.m);
                            for (int u = 0; u < cfg.m; ++u) {
                                int ia = phi_lt[u];
                                int ga = lt_gids[ia];
                                int gu = cfg.deg[u];
                                phi_gid[u] = ga;
                                if (lt_z_pos[ia] == -1) {
                                    rf[u] = loc_rot.at(ga);
                                } else {
                                    int p = lt_z_pos[ia];
                                    int right_nb = (p + 1 < n_out) ? out_gids[p + 1] : gid_nxt_r2;
                                    int left_nb  = (p > 0)         ? out_gids[p - 1] : gid_prev_r2;
                                    if (p == n_out - 1 && zlast_right_corner != -1) rf[u].push_back(zlast_right_corner);
                                    rf[u].push_back(right_nb);
                                    rf[u].push_back(rv);
                                    rf[u].push_back(left_nb);
                                    if (p == 0 && z0_left_corner != -1) rf[u].push_back(z0_left_corner);
                                    int n_fr = gu - (int)rf[u].size();
                                    if (n_fr < 0) return;
                                    for (int f = 0; f < n_fr; ++f) rf[u].push_back(8000 + p * 16 + f);
                                    std::set<int> uq_r(rf[u].begin(), rf[u].end());
                                    if ((int)uq_r.size() != gu) return;
                                }
                            }
                            if (check_rot_ok_rf(cfg, phi_gid, rf)) {
                                if (rq.empty()) { slot_dead = true; return; }
                                uniq_z_reqs.insert(rq);
                                z_reqs.push_back(std::move(rq));
                            }
                            return;
                        }
                        int x = cfg.order[k];
                        int gx = cfg.deg[x];
                        if (gx >= 32) return;
                        uint32_t gx_bit = (1u << gx);
                        int anb = anc_lt[k];
                        const auto& cands = (anb == -1) ? lt_adj_vec[0] : lt_adj_vec[phi_lt[anb]];
                        uint32_t x_msk = cadj_lt[x];
                        int n_iter = (anb == -1) ? VLT : (int)cands.size();
                        for (int ci = 0; ci < n_iter; ++ci) {
                            int cand = (anb == -1) ? ci : cands[ci];
                            if (used_lt[cand] || !(lt_dmask[cand] & gx_bit)) continue;
                            bool ind_ok = true;
                            int row = cand * VLT;
                            for (int p = 0; p < k; ++p) {
                                int y = cfg.order[p];
                                bool in_E = (x_msk & (1u << y)) != 0;
                                bool in_H = lt_adj[row + phi_lt[y]] != 0;
                                if (in_E != in_H) { ind_ok = false; break; }
                            }
                            if (!ind_ok) continue;
                            phi_lt[x] = cand;
                            used_lt[cand] = 1;
                            s_lt(s_lt, k + 1);
                            used_lt[cand] = 0;
                            phi_lt[x] = -1;
                            if (slot_dead) return;
                        }
                    };
                    rec_lt(rec_lt, 0);
                }
                if (slot_dead) return false;

                int r_u_ids_arr[12] = {-1};
                for (int q = 0; q < n_in; ++q) r_u_ids_arr[q] = inner_gids[q];
                for (int p = 0; p < n_out; ++p) r_u_ids_arr[n_in + p] = out_gids[p];
                FastM2Map fm_rt;
                if (reach_slot) {
                    for (int q = 0; q < n_in; ++q) {
                        int uq = inner_gids[q];
                        if (1 <= uq && uq <= d && link[uq - 1] >= 9) {
                            std::vector<int> rw_clean = W.rot_w[uq - 1];
                            for (int& x : rw_clean) if (W.deg_info(x).first == 2) x = -1;
                            map_spoke_rot_fast(dr, rv, r_u_ids_arr, q, inner_arc[q], rw_clean, fm_rt);
                        } else {
                            auto it_lr = loc_rot.find(uq);
                            if (it_lr != loc_rot.end())
                                map_spoke_rot_fast(dr, rv, r_u_ids_arr, q, inner_arc[q], it_lr->second, fm_rt);
                        }
                    }
                }

                int full_lr[12];
                for (int q = 0; q < n_in; ++q) full_lr[q] = inner_arc[q];
                int n_mid = std::max(0, n_out - 2);
                int total_mid = 1;
                for (int q = 0; q < n_mid; ++q) total_mid *= 5;

                auto eval_pair_loc = [&](int dp_prev, int dp_cur) -> double {
                    double best_val = INF_DP;
                    int outer[6];
                    for (int mask = 0; mask < total_mid; ++mask) {
                        if (n_out == 1) {
                            outer[0] = dp_cur;
                            full_lr[n_in] = dp_cur;
                        } else {
                            outer[0] = dp_prev;
                            full_lr[n_in] = dp_prev;
                            int tmp = mask;
                            for (int q = 0; q < n_mid; ++q) {
                                int v = 5 + (tmp % 5);
                                outer[1 + q] = v;
                                full_lr[n_in + 1 + q] = v;
                                tmp /= 5;
                            }
                            outer[n_out - 1] = dp_cur;
                            full_lr[n_in + n_out - 1] = dp_cur;
                        }
                        bool hit_c = false;
                        for (const auto& rq : z_reqs) {
                            bool all_m = true;
                            for (auto [zp, dg] : rq) if (outer[zp] != dg) { all_m = false; break; }
                            if (all_m) { hit_c = true; break; }
                        }
                        if (hit_c) continue;

                        int mb_r = exact_M_map.at(encode_cyclic_canon_arr(full_lr, dr));
                        if (mb_r == NEG_INF_CHARGE) continue;

                        bool outer_alive = true;
                        for (int oi = 0; oi < n_out; ++oi) {
                            int dz = outer[oi];
                            int d_tri_nb = full_lr[n_in + oi - 1];
                            int k2a = encode_arc2(dr, d_tri_nb), k2b = encode_arc2(d_tri_nb, dr);
                            if (!alive_arc2[dz][k2a] && !alive_arc2[dz][k2b]) { outer_alive = false; break; }
                        }
                        if (!outer_alive) continue;

                        int m2_r = word_m2_upper_arr(dr, full_lr);
                        if (reach_slot) {
                            auto deg_fn = [&](int gid) -> int {
                                int dk = deg_of_known_gid(gid);
                                if (dk >= 5) return dk;
                                for (int p = 0; p < n_out; ++p) if (out_gids[p] == gid) return outer[p];
                                return -1;
                            };
                            m2_r = std::min(m2_r, eval_fast_tight_m2(dr, full_lr, r_u_ids_arr, fm_rt, deg_fn));
                        }
                        double r_p2 = (reach_slot && dr >= 7 && mb_r < 0) ? (double)(-mb_r) / (double)m2_r : 0.0;
                        double dart_part_sum = 0.0;
                        if (reach_slot) {
                            for (int oi = 0; oi < n_out; ++oi) {
                                int dz = outer[oi];
                                if (dz >= 7) {
                                    int d_tri_nb = full_lr[n_in + oi - 1];
                                    int k2a = encode_arc2(dr, d_tri_nb), k2b = encode_arc2(d_tri_nb, dr);
                                    double d3 = 1e18;
                                    if (alive_arc2[dz][k2a]) d3 = std::min(d3, min_dart3_arc2[dz][k2a]);
                                    if (alive_arc2[dz][k2b]) d3 = std::min(d3, min_dart3_arc2[dz][k2b]);
                                    dart_part_sum += d3 / (double)m2_r;
                                }
                            }
                        }
                        best_val = std::min(best_val, (1.0 - alpha_k3) * r_p2 + alpha_k3 * dart_part_sum);
                    }
                    return best_val;
                };

                bool any_finite = false;
                if (n_out == 1) {
                    for (int bt_out = 0; bt_out < 5; ++bt_out) {
                        double v = eval_pair_loc(5 + bt_out, 5 + bt_out);
                        if (v < INF_DP / 2) any_finite = true;
                        if (is_si && dr == 5) out_tm[bt_out][bt_out] = v;
                        else for (int bt_in = 0; bt_in < 5; ++bt_in) out_tm[bt_in][bt_out] = v;
                    }
                } else {
                    for (int bt_in = 0; bt_in < 5; ++bt_in) {
                        for (int bt_out = 0; bt_out < 5; ++bt_out) {
                            if (is_si && dr == 5 && bt_in != bt_out) continue;
                            double v = eval_pair_loc(5 + bt_in, 5 + bt_out);
                            if (v < INF_DP / 2) any_finite = true;
                            out_tm[bt_in][bt_out] = v;
                        }
                    }
                }
                return any_finite;
            };

            std::vector<std::vector<WordSpokeTrans>> word_seg_trans(d);
            for (int i = 0; i < d; ++i) {
                int np_i = (int)seg_priv_vcs[i].size();
                int cur_priv_b[3] = {0, 0, 0};
                int spi_s = (i + d - 1) % d;

                auto build_seg = [&](auto& s_seg, int pidx, int b_sp, int b_sc) -> void {
                    if (pidx < np_i) {
                        for (int bp = 0; bp < 5; ++bp) {
                            cur_priv_b[pidx] = bp;
                            val_of_var[seg_priv_vcs[i][pidx]] = 5 + bp;
                            s_seg(s_seg, pidx + 1, b_sp, b_sc);
                        }
                        return;
                    }
                    for (int r : seg_only_reqs[i]) {
                        bool all_m = true;
                        for (auto [rvc, rdg] : reqs[r].req) if (val_of_var[rvc] != rdg) { all_m = false; break; }
                        if (all_m) return;
                    }

                    std::unordered_map<int, std::vector<int>> seg_rots;
                    seg_rots[0] = W.rot_u;
                    int li = link[i];
                    if (li <= 8) seg_rots[1 + i] = W.rot_w[i];

                    auto deg_seg_gid = [&](int gid) -> int {
                        if (gid == 0) return std::min(d, 9);
                        if (1 <= gid && gid <= d) return link[gid - 1];
                        if (gid == 1 + d + spi_s) return 5 + b_sp;
                        if (gid == 1 + d + i)     return 5 + b_sc;
                        for (int q = 0; q < np_i; ++q)
                            if (gid == W.seg[i][1 + q]) return 5 + cur_priv_b[q];
                        return -1;
                    };

                    double spoke_c3 = 0.0;
                    if (li <= 8) {
                        int lw_arr[12], uw_arr[12];
                        for (int k = 0; k < li; ++k) {
                            uw_arr[k] = W.rot_w[i][k];
                            lw_arr[k] = get_v_deg(uw_arr[k]);
                        }
                        int mb = exact_M_map.at(encode_cyclic_canon_arr(lw_arr, li));
                        if (mb == NEG_INF_CHARGE) return;
                        if (li >= 7) {
                            std::vector<int> lw_vec(lw_arr, lw_arr + li);
                            Window Ww(li, lw_vec);
                            std::unordered_map<int, int> var_to_gid;
                            map_spoke_rot_into_window(Ww, 1 + i, W.rot_w[i], 0, W.rot_u, var_to_gid);
                            std::unordered_map<int, int> fixed_var_deg;
                            for (auto [vc, gid] : var_to_gid) {
                                int dg = deg_seg_gid(gid);
                                if (dg >= 5) fixed_var_deg[vc] = dg;
                            }
                            mb = std::min(mb, eval_window_2b_with_fixed(Ww, fixed_var_deg));
                            if (mb < 0) {
                                FastM2Map fmw;
                                map_spoke_rot_fast(li, 1 + i, uw_arr, 0, std::min(d, 9), W.rot_u, fmw);
                                int m2w = std::min(word_m2_upper_arr(li, lw_arr),
                                                   eval_fast_tight_m2(li, lw_arr, uw_arr, fmw, deg_seg_gid));
                                spoke_c3 += (1.0 - alpha_k3) * ((double)(-mb) / (double)m2w);
                            }
                        }
                    } else {
                        int k4 = encode_arc4(link[(i + 1) % d], std::min(d, 9), link[(i + d - 1) % d], 5 + b_sp);
                        if (!alive_arc4[9][k4]) return;
                        spoke_c3 += (1.0 - alpha_k3) * min_part2_arc4[9][k4];
                    }

                    int b_out_prev = (np_i == 0) ? b_sp : cur_priv_b[np_i - 1];
                    int st_out = b_out_prev * 5 + b_sc;

                    double priv_mat[5][5];
                    if (li >= 9) {
                        for (int q = 0; q < np_i; ++q) {
                            auto [alive_q, uq, pq, c3q] = eval_r2_slot(seg_r2_priv_slots[i][q]);
                            if (!alive_q) return;
                        }
                        for (int x = 0; x < 5; ++x)
                            for (int y = 0; y < 5; ++y)
                                priv_mat[x][y] = spoke_c3;
                    } else {
                        for (int x = 0; x < 5; ++x)
                            for (int y = 0; y < 5; ++y)
                                priv_mat[x][y] = (x == y) ? spoke_c3 : INF_DP;

                        for (int q = 0; q < np_i; ++q) {
                            int bp_prev = (q == 0) ? b_sp : cur_priv_b[q - 1];
                            int bp_cur  = cur_priv_b[q];
                            int bp_nxt  = (q + 1 == np_i) ? b_sc : cur_priv_b[q + 1];
                            int rv_q    = W.seg[i][1 + q];
                            int gp_prev = W.seg[i][q];
                            int gp_nxt  = W.seg[i][2 + q];
                            Mat5 qm;
                            if (!eval_local_rt_tmat(rv_q, 5 + bp_cur, false, i,
                                                    5 + bp_prev, gp_prev, 5 + bp_nxt, gp_nxt,
                                                    seg_rots, deg_seg_gid, qm)) return;
                            double nxt_m[5][5];
                            bool any_ok = false;
                            for (int x = 0; x < 5; ++x) {
                                for (int y = 0; y < 5; ++y) {
                                    double best = INF_DP;
                                    for (int z = 0; z < 5; ++z) {
                                        if (priv_mat[x][z] < INF_DP / 2 && qm[z][y] < INF_DP / 2)
                                            best = std::min(best, priv_mat[x][z] + qm[z][y]);
                                    }
                                    nxt_m[x][y] = best;
                                    if (best < INF_DP / 2) any_ok = true;
                                }
                            }
                            if (!any_ok) return;
                            for (int x = 0; x < 5; ++x) for (int y = 0; y < 5; ++y) priv_mat[x][y] = nxt_m[x][y];
                        }
                    }

                    int b_s_nxt = (np_i == 0) ? b_sc : cur_priv_b[0];
                    int gp_s_nxt = W.seg[i][1];
                    int gp_s_prv = W.r2prev.at(1 + d + spi_s);
                    for (int b_pr = 0; b_pr < 5; ++b_pr) {
                        val_of_var[vc_prev_s[i]] = 5 + b_pr;
                        bool hit_loc = false;
                        for (int r : seg_local_reqs[i]) {
                            bool all_m = true;
                            for (auto [rvc, rdg] : reqs[r].req) if (val_of_var[rvc] != rdg) { all_m = false; break; }
                            if (all_m) { hit_loc = true; break; }
                        }
                        if (hit_loc) continue;

                        auto all_rots = seg_rots;
                        if (link[spi_s] == 5) all_rots[1 + spi_s] = W.rot_w[spi_s];
                        auto deg_all_gid = [&](int gid) -> int {
                            if (gid == gp_s_prv) return 5 + b_pr;
                            return deg_seg_gid(gid);
                        };
                        Mat5 sm;
                        if (!eval_local_rt_tmat(1 + d + spi_s, 5 + b_sp, true, spi_s,
                                                5 + b_pr, gp_s_prv, 5 + b_s_nxt, gp_s_nxt,
                                                all_rots, deg_all_gid, sm)) continue;

                        WordSpokeTrans tr;
                        tr.st_in  = (uint8_t)(b_pr * 5 + b_sp);
                        tr.st_out = (uint8_t)st_out;
                        tr.b_pr   = (uint8_t)b_pr;
                        tr.b_sp   = (uint8_t)b_sp;
                        tr.b_sc   = (uint8_t)b_sc;
                        tr.np     = (uint8_t)np_i;
                        for (int q = 0; q < 3; ++q) tr.priv_b[q] = (uint8_t)cur_priv_b[q];
                        tr.comb3  = INF_DP;

                        bool any_ok = false;
                        for (int x = 0; x < 5; ++x) {
                            for (int y = 0; y < 5; ++y) {
                                if (np_i == 0 && b_sp == 0 && b_sc == 0 && (x == 0 || y == 0)) {
                                    tr.tmat[x][y] = INF_DP;
                                    continue;
                                }
                                double best = INF_DP;
                                for (int z = 0; z < 5; ++z) {
                                    if (sm[x][z] < INF_DP / 2 && priv_mat[z][y] < INF_DP / 2)
                                        best = std::min(best, sm[x][z] + priv_mat[z][y]);
                                }
                                tr.tmat[x][y] = best;
                                if (best < INF_DP / 2) {
                                    any_ok = true;
                                    tr.comb3 = std::min(tr.comb3, best);
                                }
                            }
                        }
                        if (!any_ok) continue;
                        word_seg_trans[i].push_back(tr);
                    }
                    val_of_var[vc_prev_s[i]] = 0;
                };

                for (int b_sp = 0; b_sp < 5; ++b_sp) {
                    val_of_var[vc_s_prev[i]] = 5 + b_sp;
                    for (int b_sc = 0; b_sc < 5; ++b_sc) {
                        val_of_var[vc_s_cur[i]] = 5 + b_sc;
                        build_seg(build_seg, 0, b_sp, b_sc);
                    }
                }
                val_of_var[vc_s_prev[i]] = 0;
                val_of_var[vc_s_cur[i]]  = 0;
                for (int vc : seg_priv_vcs[i]) val_of_var[vc] = 0;
            }

            // Reusable per-word buffers on the heap (zero allocations per box!)
            using IntMat5 = std::array<std::array<int, 5>, 5>;
            std::vector<Mat5> min_tmat_125(d * 625, inf_mat5);
            std::vector<IntMat5> min_tmat_ti(d * 625);
            std::vector<Mat5> dp_mat(25, inf_mat5), ndp_mat(25, inf_mat5);
            auto e25_idx = [&](int i, int a, int b) -> int { return (i * 25 + a) * 25 + b; };

            // Ultra-fast reachability-pruned coupled 125-state Cyclic Spoke DP over any domain mask dom[600],
            // returning exact minimum Closed-S^2 Slack-Partitioned capacity and reconstructing witness out_wit[600].
            uint32_t adj_out_mask[20][25], adj_in_mask[20][25];
            auto eval_dom_cyclic_dp = [&](const uint8_t* dom, int* out_wit) -> double {
                for (int i = 0; i < d; ++i) {
                    for (int a = 0; a < 25; ++a) {
                        adj_out_mask[i][a] = 0;
                        adj_in_mask[i][a]  = 0;
                    }
                    uint8_t m_pr = dom[vc_prev_s[i]];
                    uint8_t m_sp = dom[vc_s_prev[i]];
                    uint8_t m_sc = dom[vc_s_cur[i]];
                    uint8_t m_pv[3] = {31, 31, 31};
                    int np_i = (int)seg_priv_vcs[i].size();
                    for (int q = 0; q < np_i; ++q) m_pv[q] = dom[seg_priv_vcs[i][q]];

                    const auto& wtr = word_seg_trans[i];
                    int ntr = (int)wtr.size();
                    for (int ti = 0; ti < ntr; ++ti) {
                        const auto& tr = wtr[ti];
                        if (!((m_pr >> tr.b_pr) & 1u)) continue;
                        if (!((m_sp >> tr.b_sp) & 1u)) continue;
                        if (!((m_sc >> tr.b_sc) & 1u)) continue;
                        if (np_i >= 1 && !((m_pv[0] >> tr.priv_b[0]) & 1u)) continue;
                        if (np_i >= 2 && !((m_pv[1] >> tr.priv_b[1]) & 1u)) continue;
                        if (np_i >= 3 && !((m_pv[2] >> tr.priv_b[2]) & 1u)) continue;

                        int a = tr.st_in, b = tr.st_out;
                        int eidx = e25_idx(i, a, b);
                        if (!((adj_out_mask[i][a] >> b) & 1u)) {
                            adj_out_mask[i][a] |= (1u << b);
                            adj_in_mask[i][b]  |= (1u << a);
                            min_tmat_125[eidx]  = tr.tmat;
                            auto& tim = min_tmat_ti[eidx];
                            for (int x = 0; x < 5; ++x)
                                for (int y = 0; y < 5; ++y) tim[x][y] = ti;
                        } else {
                            auto& em = min_tmat_125[eidx];
                            auto& tim = min_tmat_ti[eidx];
                            for (int x = 0; x < 5; ++x) {
                                for (int y = 0; y < 5; ++y) {
                                    if (tr.tmat[x][y] < em[x][y]) {
                                        em[x][y]  = tr.tmat[x][y];
                                        tim[x][y] = ti;
                                    }
                                }
                            }
                        }
                    }
                }

                double global_min = INF_DP;
                int best_init_st = -1, best_x0 = -1;
                for (int init_st = 0; init_st < 25; ++init_st) {
                    if (adj_out_mask[0][init_st] == 0 || adj_in_mask[d - 1][init_st] == 0) continue;

                    uint32_t reach[21], breach[21];
                    reach[0] = (1u << init_st);
                    for (int i = 0; i < d; ++i) {
                        uint32_t nxt = 0, cur = reach[i];
                        while (cur) {
                            int a = __builtin_ctz(cur);
                            cur &= cur - 1;
                            nxt |= adj_out_mask[i][a];
                        }
                        reach[i + 1] = nxt;
                        if (!nxt) break;
                    }
                    if (!((reach[d] >> init_st) & 1u)) continue;

                    breach[d] = (1u << init_st);
                    for (int i = d - 1; i >= 0; --i) {
                        uint32_t prv = 0, cur = breach[i + 1];
                        while (cur) {
                            int b = __builtin_ctz(cur);
                            cur &= cur - 1;
                            prv |= adj_in_mask[i][b];
                        }
                        breach[i] = prv & reach[i];
                    }

                    dp_mat[init_st] = inf_mat5;
                    for (int x = 0; x < 5; ++x) dp_mat[init_st][x][x] = 0.0;

                    for (int i = 0; i < d; ++i) {
                        uint32_t dst_mask = breach[i + 1];
                        uint32_t tmp_d = dst_mask;
                        while (tmp_d) {
                            int b = __builtin_ctz(tmp_d);
                            tmp_d &= tmp_d - 1;
                            ndp_mat[b] = inf_mat5;
                        }
                        uint32_t src_mask = breach[i];
                        while (src_mask) {
                            int a = __builtin_ctz(src_mask);
                            src_mask &= src_mask - 1;
                            const auto& da = dp_mat[a];
                            uint32_t edges = adj_out_mask[i][a] & dst_mask;
                            while (edges) {
                                int b = __builtin_ctz(edges);
                                edges &= edges - 1;
                                const auto& em = min_tmat_125[e25_idx(i, a, b)];
                                auto& db = ndp_mat[b];
                                for (int x = 0; x < 5; ++x) {
                                    for (int z = 0; z < 5; ++z) {
                                        if (da[x][z] >= INF_DP / 2) continue;
                                        double daz = da[x][z];
                                        for (int y = 0; y < 5; ++y) {
                                            if (em[z][y] < INF_DP / 2 && daz + em[z][y] < db[x][y])
                                                db[x][y] = daz + em[z][y];
                                        }
                                    }
                                }
                            }
                        }
                        tmp_d = dst_mask;
                        while (tmp_d) {
                            int b = __builtin_ctz(tmp_d);
                            tmp_d &= tmp_d - 1;
                            dp_mat[b] = ndp_mat[b];
                        }
                    }

                    for (int x = 0; x < 5; ++x) {
                        if (dp_mat[init_st][x][x] < global_min) {
                            global_min   = dp_mat[init_st][x][x];
                            best_init_st = init_st;
                            best_x0      = x;
                        }
                    }
                }

                if (out_wit != nullptr && global_min < INF_DP / 2 && best_init_st != -1) {
                    double dp_v[25][5], ndp_v[25][5];
                    uint8_t pst[20][25][5], pz[20][25][5];
                    for (int a = 0; a < 25; ++a)
                        for (int z = 0; z < 5; ++z) dp_v[a][z] = INF_DP;
                    dp_v[best_init_st][best_x0] = 0.0;

                    for (int i = 0; i < d; ++i) {
                        for (int b = 0; b < 25; ++b)
                            for (int y = 0; y < 5; ++y) ndp_v[b][y] = INF_DP;
                        for (int a = 0; a < 25; ++a) {
                            uint32_t edges = adj_out_mask[i][a];
                            if (!edges) continue;
                            while (edges) {
                                int b = __builtin_ctz(edges);
                                edges &= edges - 1;
                                const auto& em = min_tmat_125[e25_idx(i, a, b)];
                                for (int z = 0; z < 5; ++z) {
                                    if (dp_v[a][z] >= INF_DP / 2) continue;
                                    for (int y = 0; y < 5; ++y) {
                                        if (em[z][y] < INF_DP / 2 && dp_v[a][z] + em[z][y] < ndp_v[b][y]) {
                                            ndp_v[b][y]  = dp_v[a][z] + em[z][y];
                                            pst[i][b][y] = (uint8_t)a;
                                            pz[i][b][y]  = (uint8_t)z;
                                        }
                                    }
                                }
                            }
                        }
                        for (int b = 0; b < 25; ++b)
                            for (int y = 0; y < 5; ++y) dp_v[b][y] = ndp_v[b][y];
                    }

                    int cur_b = best_init_st, cur_y = best_x0;
                    for (int i = d - 1; i >= 0; --i) {
                        int a = pst[i][cur_b][cur_y];
                        int z = pz[i][cur_b][cur_y];
                        int ti = min_tmat_ti[e25_idx(i, a, cur_b)][z][cur_y];
                        const auto& tr = word_seg_trans[i][ti];
                        out_wit[vc_s_cur[i]] = 5 + tr.b_sc;
                        for (int q = 0; q < tr.np; ++q) out_wit[seg_priv_vcs[i][q]] = 5 + tr.priv_b[q];
                        cur_b = a;
                        cur_y = z;
                    }
                    assert(cur_b == best_init_st && cur_y == best_x0);
                }
                return global_min;
            };

            auto range_mask5 = [](int lo, int hi) -> uint8_t {
                uint8_t m = 0;
                for (int v = lo; v <= hi; ++v) m |= (uint8_t)(1u << (v - 5));
                return m;
            };

            std::vector<std::vector<std::pair<int, uint8_t>>> plus_r2_masks(plus_t.size()), minus_r2_masks(minus_t.size());
            std::vector<std::vector<Cond>> plus_r3_conds(plus_t.size()), minus_r3_conds(minus_t.size());
            for (size_t t = 0; t < plus_t.size(); ++t) {
                for (const auto& cd : plus_t[t].conds) {
                    if (cd.var_code >= 300) plus_r3_conds[t].push_back(cd);
                    else plus_r2_masks[t].push_back({cd.var_code, range_mask5(cd.lo, cd.hi)});
                }
            }
            for (size_t t = 0; t < minus_t.size(); ++t) {
                for (const auto& cd : minus_t[t].conds) {
                    if (cd.var_code >= 300) minus_r3_conds[t].push_back(cd);
                    else minus_r2_masks[t].push_back({cd.var_code, range_mask5(cd.lo, cd.hi)});
                }
            }

            auto propagate_reqs = [&](uint8_t* dom) -> bool {
                bool changed = true;
                while (changed) {
                    changed = false;
                    for (int r = 0; r < nr; ++r) {
                        int undet_cnt = 0;
                        int last_vc = -1, last_dg = -1;
                        bool dead = false;
                        for (auto [vc, dg] : reqs[r].req) {
                            uint8_t bit = (uint8_t)(1u << (dg - 5));
                            if ((dom[vc] & bit) == 0) { dead = true; break; }
                            if (dom[vc] != bit) {
                                undet_cnt++;
                                last_vc = vc;
                                last_dg = dg;
                                if (undet_cnt >= 2) break;
                            }
                        }
                        if (dead) continue;
                        if (undet_cnt == 0) return false;
                        if (undet_cnt == 1) {
                            dom[last_vc] &= (uint8_t)~(1u << (last_dg - 5));
                            if (dom[last_vc] == 0) return false;
                            changed = true;
                        }
                    }
                }
                return true;
            };

            auto compute_box_ub = [&](const uint8_t* dom) -> int {
                int max_pos_p = 0, fixed_p = 0, sure_m = 0;
                bool any_r3_p = false, any_r3_m = false;
                for (size_t t = 0; t < plus_t.size(); ++t) {
                    bool ok = true;
                    for (auto [vc, m] : plus_r2_masks[t]) {
                        if ((dom[vc] & m) == 0) { ok = false; break; }
                    }
                    if (!ok) continue;
                    max_pos_p += plus_t[t].weight;
                    if (plus_r3_conds[t].empty()) fixed_p += plus_t[t].weight;
                    else any_r3_p = true;
                }
                for (size_t t = 0; t < minus_t.size(); ++t) {
                    bool sure = true;
                    for (auto [vc, m] : minus_r2_masks[t]) {
                        if ((dom[vc] & (uint8_t)(~m & 31u)) != 0) { sure = false; break; }
                    }
                    if (!sure) continue;
                    if (minus_r3_conds[t].empty()) sure_m += minus_t[t].weight;
                    else any_r3_m = true;
                }
                if (base + max_pos_p - sure_m <= 0) return base + max_pos_p - sure_m;
                if (!any_r3_p && !any_r3_m) return base + fixed_p - sure_m;

                std::vector<Inst> rem_plus_r3, rem_minus_r3;
                if (any_r3_p) {
                    for (size_t t = 0; t < plus_t.size(); ++t) {
                        if (plus_r3_conds[t].empty()) continue;
                        bool ok = true;
                        for (auto [vc, m] : plus_r2_masks[t]) if ((dom[vc] & m) == 0) { ok = false; break; }
                        if (ok) rem_plus_r3.push_back(Inst{plus_r3_conds[t], false, 0, plus_t[t].weight});
                    }
                }
                if (any_r3_m) {
                    for (size_t t = 0; t < minus_t.size(); ++t) {
                        if (minus_r3_conds[t].empty()) continue;
                        bool sure = true;
                        for (auto [vc, m] : minus_r2_masks[t]) if ((dom[vc] & (uint8_t)(~m & 31u)) != 0) { sure = false; break; }
                        if (sure) rem_minus_r3.push_back(Inst{minus_r3_conds[t], false, 0, minus_t[t].weight});
                    }
                }
                return base + fixed_p - sure_m + maxsat_signed(rem_plus_r3, rem_minus_r3);
            };

            int word_fail_count = 0;
            auto cdcl_branch = [&](auto& self_c, const uint8_t* in_dom) -> void {
                if (word_fail_count >= max_word_fails) return;
                uint8_t dom[600];
                std::copy_n(in_dom, 600, dom);
                if (!propagate_reqs(dom)) return;

                int ub_box = compute_box_ub(dom);
                if (ub_box <= 0) return;

                stageA_ovf_boxes.fetch_add(1, std::memory_order_relaxed);
                int wit_val[600] = {0};
                double min_slack = eval_dom_cyclic_dp(dom, wit_val);
                if (min_slack >= INF_DP / 2) {
                    killed_in_B3_1ring.fetch_add(1, std::memory_order_relaxed);
                    return;
                }
                if (min_slack >= (double)ub_box - 1e-9) {
                    fast_cleared_boxes.fetch_add(1, std::memory_order_relaxed);
                    if (!has_ge7_spoke) {
                        fail_k1_unpart_ge7.fetch_add(1, std::memory_order_relaxed);
                        fail_k1_part_ge7.fetch_add(1, std::memory_order_relaxed);
                        std::lock_guard<std::mutex> lk(stat_mtx);
                        worst_def_k1_part = std::max(worst_def_k1_part, (double)ub_box);
                    }
                    return;
                }

                refined_boxes.fetch_add(1, std::memory_order_relaxed);

                // Check 1: Does wit_val trigger any Active config r in reqs?
                int hit_r = -1;
                int best_undet = 999;
                for (int r = 0; r < nr; ++r) {
                    bool all_m = true;
                    int ucnt = 0;
                    for (auto [vc, dg] : reqs[r].req) {
                        if (wit_val[vc] != dg) { all_m = false; break; }
                        if (__builtin_popcount(dom[vc]) > 1) ucnt++;
                    }
                    if (all_m && ucnt < best_undet) {
                        best_undet = ucnt;
                        hit_r = r;
                    }
                }
                if (hit_r != -1) {
                    int split_vc = -1, split_dg = -1;
                    for (auto [vc, dg] : reqs[hit_r].req) {
                        if (__builtin_popcount(dom[vc]) > 1) {
                            split_vc = vc;
                            split_dg = dg;
                            break;
                        }
                    }
                    assert(split_vc != -1);
                    uint8_t bit = (uint8_t)(1u << (split_dg - 5));
                    uint8_t d1[600], d2[600];
                    std::copy_n(dom, 600, d1);
                    std::copy_n(dom, 600, d2);
                    d1[split_vc] = bit;
                    d2[split_vc] = (uint8_t)(dom[split_vc] & ~bit);
                    self_c(self_c, d1);
                    self_c(self_c, d2);
                    return;
                }

                // Check 2: wit_val is 100% Active-free in B_2(0); compute exact Stage-A charge ub_wit
                uint8_t wit_dom[600];
                std::copy_n(dom, 600, wit_dom);
                for (int vc : vars) wit_dom[vc] = (uint8_t)(1u << (wit_val[vc] - 5));
                int ub_wit = compute_box_ub(wit_dom);

                if (ub_wit > 0 && min_slack < (double)ub_wit - 1e-9) {
                    for (int vc : vars) val_of_var[vc] = wit_val[vc];
                    if (eval_singleton_leaf(ub_wit)) word_fail_count++;
                    for (int vc : vars) val_of_var[vc] = 0;
                    if (word_fail_count >= max_word_fails) return;

                    // Exhaustively partition dom \ {wit_val} into disjoint sub-boxes
                    uint8_t cur_d[600];
                    std::copy_n(dom, 600, cur_d);
                    for (int vc : vars) {
                        if (__builtin_popcount(cur_d[vc]) > 1) {
                            uint8_t bit = (uint8_t)(1u << (wit_val[vc] - 5));
                            uint8_t branch_d[600];
                            std::copy_n(cur_d, 600, branch_d);
                            branch_d[vc] = (uint8_t)(cur_d[vc] & ~bit);
                            self_c(self_c, branch_d);
                            if (word_fail_count >= max_word_fails) return;
                            cur_d[vc] = bit;
                        }
                    }
                    return;
                }

                // Check 3: ub_wit <= min_slack < ub_box -> split on an undecided R_2 rule condition!
                int split_vc = -1;
                uint8_t split_mask = 0;
                for (size_t t = 0; t < plus_t.size() && split_vc == -1; ++t) {
                    bool box_alive = true, wit_alive = true;
                    for (auto [vc, m] : plus_r2_masks[t]) {
                        if ((dom[vc] & m) == 0) { box_alive = false; break; }
                        if ((wit_dom[vc] & m) == 0) wit_alive = false;
                    }
                    if (box_alive && !wit_alive) {
                        for (auto [vc, m] : plus_r2_masks[t]) {
                            if ((wit_dom[vc] & m) == 0) {
                                split_vc = vc;
                                split_mask = (uint8_t)(dom[vc] & m);
                                break;
                            }
                        }
                    }
                }
                for (size_t t = 0; t < minus_t.size() && split_vc == -1; ++t) {
                    bool box_sure = true, wit_sure = true;
                    for (auto [vc, m] : minus_r2_masks[t]) {
                        if ((dom[vc] & (uint8_t)(~m & 31u)) != 0) box_sure = false;
                        if ((wit_dom[vc] & m) == 0) { wit_sure = false; break; }
                    }
                    if (wit_sure && !box_sure) {
                        for (auto [vc, m] : minus_r2_masks[t]) {
                            if ((dom[vc] & (uint8_t)(~m & 31u)) != 0) {
                                split_vc = vc;
                                split_mask = (uint8_t)(dom[vc] & m);
                                break;
                            }
                        }
                    }
                }
                assert(split_vc != -1 && split_mask != 0 && split_mask != dom[split_vc]);
                uint8_t d1[600], d2[600];
                std::copy_n(dom, 600, d1);
                std::copy_n(dom, 600, d2);
                d1[split_vc] = split_mask;
                d2[split_vc] = (uint8_t)(dom[split_vc] & ~split_mask);
                self_c(self_c, d1);
                self_c(self_c, d2);
            };

            uint8_t root_dom[600];
            for (int k = 0; k < 600; ++k) root_dom[k] = 31u;
            cdcl_branch(cdcl_branch, root_dom);
            double twtot = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
            int cur_done = done_w.fetch_add(1) + 1;
            if (cur_done <= 5 || cur_done % 10 == 0 || cur_done == n_ovf_w || twtot > 1.0) {
                std::lock_guard<std::mutex> lk(stat_mtx);
                std::cout << "  [Stage B] " << cur_done << "/" << n_ovf_w << " (w=" << wi_idx << " " << twtot << "s) | boxes=" << stageA_ovf_boxes.load()
                          << " fast=" << fast_cleared_boxes.load() << " ref=" << refined_boxes.load()
                          << " fail_k2=" << fail_k2_part_ge7.load() << " fail_k3=" << fail_k3_part_ge7.load() << std::endl;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(cert_worker);
    for (auto& th : ths) th.join();

    double total_secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\n================ SWITCHBACK DEDUCTIVE SUMMARY ================\n"
              << "  C = " << active_cfgs.size() << " | R = " << parts.size() << " | scale_M = " << scale_M << " | alpha_k3 = " << alpha_k3 << "\n"
              << "  ovf_cyclic_words        = " << ovf_words.size() << "\n"
              << "  stageA_ovf_boxes        = " << stageA_ovf_boxes.load() << "\n"
              << "  fast_cleared_boxes      = " << fast_cleared_boxes.load() << "\n"
              << "  refined_boxes           = " << refined_boxes.load() << "\n"
              << "  raw_B2_singleton_leaves = " << tot_singleton_leaves.load() << "\n"
              << "  killed_in_B3_or_B4      = " << killed_in_B3_1ring.load() << "\n"
              << "  surviving_ovf_leaves    = " << surviving_ovf_leaves.load() << "\n"
              << "  ------------------------------------------------------------\n"
              << "  fail_k1_unpart_ge7      = " << fail_k1_unpart_ge7.load() << "\n"
              << "  fail_k1_part_ge7        = " << fail_k1_part_ge7.load() << " (worst_def=" << worst_def_k1_part << ")\n"
              << "  fail_k2_unpart_ge7      = " << fail_k2_unpart_ge7.load() << " (worst_def=" << worst_def_k2_unpart_ge7 << ")\n"
              << "  fail_k2_part_ge7 (S^2)  = " << fail_k2_part_ge7.load() << " (worst_def=" << worst_def_k2_part_ge7 << ")\n"
              << "  fail_k2_unpart_all      = " << fail_k2_unpart_all.load() << "\n"
              << "  fail_k2_part_all (S^2)  = " << fail_k2_part_all.load() << " (worst_def=" << worst_def_k2_part_all << ")\n"
              << "  fail_k3_unpart_ge7      = " << fail_k3_unpart_ge7.load() << "\n"
              << "  fail_k3_part_ge7 (S^2)  = " << fail_k3_part_ge7.load() << " (worst_def=" << worst_def_k3_part_ge7 << ")\n"
              << "  elapsed_secs            = " << std::fixed << std::setprecision(2) << total_secs << "s\n";
    if (!witness_k2_part_ge7.empty()) std::cout << "  witness_k2_part_ge7: " << witness_k2_part_ge7 << "\n";
    if (!witness_k3_part_ge7.empty()) std::cout << "  witness_k3_part_ge7: " << witness_k3_part_ge7 << "\n";

    std::ofstream fj(out_json);
    fj << "{\n"
       << "  \"C\": " << active_cfgs.size() << ",\n"
       << "  \"R\": " << parts.size() << ",\n"
       << "  \"scale_M\": " << scale_M << ",\n"
       << "  \"alpha_k3\": " << alpha_k3 << ",\n"
       << "  \"tail_d0\": " << kr.tail_d0 << ",\n"
       << "  \"ovf_cyclic_words\": " << ovf_words.size() << ",\n"
       << "  \"stageA_ovf_boxes\": " << stageA_ovf_boxes.load() << ",\n"
       << "  \"fast_cleared_boxes\": " << fast_cleared_boxes.load() << ",\n"
       << "  \"refined_boxes\": " << refined_boxes.load() << ",\n"
       << "  \"raw_B2_singleton_leaves\": " << tot_singleton_leaves.load() << ",\n"
       << "  \"killed_in_B3_or_B4\": " << killed_in_B3_1ring.load() << ",\n"
       << "  \"surviving_ovf_leaves\": " << surviving_ovf_leaves.load() << ",\n"
       << "  \"fail_k1_unpart_ge7\": " << fail_k1_unpart_ge7.load() << ",\n"
       << "  \"fail_k1_part_ge7\": " << fail_k1_part_ge7.load() << ",\n"
       << "  \"fail_k2_unpart_ge7\": " << fail_k2_unpart_ge7.load() << ",\n"
       << "  \"fail_k2_part_ge7\": " << fail_k2_part_ge7.load() << ",\n"
       << "  \"fail_k2_unpart_all\": " << fail_k2_unpart_all.load() << ",\n"
       << "  \"fail_k2_part_all\": " << fail_k2_part_all.load() << ",\n"
       << "  \"fail_k3_unpart_ge7\": " << fail_k3_unpart_ge7.load() << ",\n"
       << "  \"fail_k3_part_ge7\": " << fail_k3_part_ge7.load() << ",\n"
       << "  \"worst_def_k1_part\": " << worst_def_k1_part << ",\n"
       << "  \"worst_def_k2_unpart_ge7\": " << worst_def_k2_unpart_ge7 << ",\n"
       << "  \"worst_def_k2_part_ge7\": " << worst_def_k2_part_ge7 << ",\n"
       << "  \"worst_def_k2_part_all\": " << worst_def_k2_part_all << ",\n"
       << "  \"worst_def_k3_part_ge7\": " << worst_def_k3_part_ge7 << ",\n"
       << "  \"witness_k2_part_ge7\": \"" << witness_k2_part_ge7 << "\",\n"
       << "  \"witness_k3_part_ge7\": \"" << witness_k3_part_ge7 << "\",\n"
       << "  \"elapsed_secs\": " << total_secs << "\n"
       << "}\n";
    return 0;
}
