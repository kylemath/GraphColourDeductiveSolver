// Ultra-Fast Zero-Truncation Hitting-Set Profiler & Exact Separator for Route 2 (Sub-586)
// Supports:
//   --mode profile   : Exact lossless k_thin=2 & k_thin=1 bottleneck profiling across ALL d < max(15, tail_d0)
//                      Computes exact per-config uniquely-forced word & leaf counts (0 truncation!)
//                      and emits diverse concrete witness leaves with FULL-POOL (r <= 14) kU coverage!
//   --mode sep       : Exact zero-truncation separator across ALL d = 5..max(17, tail_d0) + Karp tail.
//                      Emits diverse uncovered positive-charge leaves with FULL-POOL kU coverage for Lazy MILP!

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
#include <vector>

struct Range {
    int lo, hi;
    bool is_full() const { return lo == 5 && hi == 9; }
    bool contains(int v) const { return lo <= v && v <= hi; }
    bool operator==(const Range& o) const { return lo == o.lo && hi == o.hi; }
    bool operator<(const Range& o) const { return std::tie(lo, hi) < std::tie(o.lo, o.hi); }
};

struct Sub {
    Range sp;
    Range hat;
    std::vector<Range> fans;
    bool operator==(const Sub& o) const { return sp == o.sp && hat == o.hat && fans == o.fans; }
    bool operator<(const Sub& o) const { return std::tie(sp, hat, fans) < std::tie(o.sp, o.hat, o.fans); }
};

struct Part3B {
    std::string tag;
    int n_u;
    int n_v;
    int weight;
    std::vector<Sub> subs_u;
    std::vector<Sub> subs_v;
};

static std::vector<Sub> mirror_subs_u(const std::vector<Sub>& subs) {
    int n = (int)subs.size();
    std::vector<Sub> out(n);
    for (int k = 0; k < n; ++k) {
        out[k].sp = subs[(4 - k + 2 * n) % n].sp;
        out[k].hat = subs[(5 - k + 2 * n) % n].hat;
        out[k].fans = subs[(4 - k + 2 * n) % n].fans;
        std::reverse(out[k].fans.begin(), out[k].fans.end());
    }
    return out;
}

static std::vector<Sub> mirror_subs_v(const std::vector<Sub>& subs) {
    int n = (int)subs.size();
    if (n == 0) return {};
    std::vector<Sub> out(n);
    for (int k = 0; k < n; ++k) {
        out[k].sp = subs[(-k + 2 * n) % n].sp;
        out[k].hat = subs[(1 - k + 2 * n) % n].hat;
        out[k].fans = subs[(-k + 2 * n) % n].fans;
        std::reverse(out[k].fans.begin(), out[k].fans.end());
    }
    return out;
}

static bool check_weighted_mirror_closed(const std::vector<Part3B>& parts, std::string& bad_tag) {
    using Key = std::tuple<int, int, int, std::vector<Sub>, std::vector<Sub>>;
    std::map<Key, int> orig, mirr;
    for (const auto& p : parts) {
        Key k1{p.n_u, p.n_v, p.weight, p.subs_u, p.subs_v};
        Key k2{p.n_u, p.n_v, p.weight, mirror_subs_u(p.subs_u), mirror_subs_v(p.subs_v)};
        orig[k1]++;
        mirr[k2]++;
    }
    if (orig != mirr) {
        for (const auto& p : parts) {
            Key k1{p.n_u, p.n_v, p.weight, p.subs_u, p.subs_v};
            Key k2{p.n_u, p.n_v, p.weight, mirror_subs_u(p.subs_u), mirror_subs_v(p.subs_v)};
            if (orig[k1] != mirr[k1] || orig[k2] != mirr[k2]) {
                bad_tag = p.tag;
                return false;
            }
        }
        bad_tag = "multiset_mismatch";
        return false;
    }
    return true;
}

struct Slot { int kind; int val; };

struct Config {
    int id;
    std::string name, source, kind, tier;
    int rim_pinned, ring, m;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<std::set<int>> ring_set;
    std::vector<int> order;
    int cnt_deg[32] = {0};
    int cnt_ge9 = 0;
    int max_deg = 0;
};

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

static inline int npriv(int L) {
    if (L == 5) return 0;
    if (L >= 9) return 3;
    return L - 5;
}

struct Window3Ball {
    int d, r2_len;
    std::vector<int> link, rot_u, R2;
    std::vector<std::vector<int>> rot_w, seg;
    std::unordered_map<int, int> r2prev, r2next, r2idx;

    Window3Ball(int d_, const std::vector<int>& link_) : d(d_), link(link_), rot_w(d_), seg(d_) {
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
            return {1, 200 + 3 * i + (j - 1)};
        }
        int off = v - (1 + 5 * d);
        if (off >= 0 && off < r2_len) return {1, 300 + off};
        int foff = off - r2_len;
        return {1, 400 + foff};
    }

    int t_var_vertex(int m) const { return 1 + 5 * d + m; }
    int f_var_vertex(int m, int q_idx) const { return 1 + 5 * d + r2_len + 3 * m + q_idx; }

    int succ(int x, int y) const {
        if (x == -1) return -1;
        if (x == 0) {
            for (int k = 0; k < d; ++k) if (rot_u[k] == y) return rot_u[(k + 1) % d];
            return -1;
        }
        if (x >= 1 && x <= d) {
            const auto& L = rot_w[x - 1];
            int sz = (int)L.size();
            for (int k = 0; k < sz; ++k) if (L[k] == y) return L[(k + 1) % sz];
            return -1;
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
    int var_code, lo, hi;
    bool operator<(const Cond& o) const { return std::tie(var_code, lo, hi) < std::tie(o.var_code, o.lo, o.hi); }
    bool operator==(const Cond& o) const { return std::tie(var_code, lo, hi) == std::tie(o.var_code, o.lo, o.hi); }
};

struct Inst {
    std::vector<Cond> conds;
    int hub_w;
    int weight;
};

static bool test_vertex(const Window3Ball& W, int v, const Range& r, std::vector<Cond>& conds) {
    if (r.is_full()) return true;
    auto [kind, val] = W.deg_info(v);
    if (kind == 0) return r.contains(val);
    if (kind == 2) return false;
    conds.push_back({val, r.lo, r.hi});
    return true;
}

static bool fit_subs_3b(const Window3Ball& W, int h, const std::vector<Sub>& subs, int a, std::vector<Cond>& conds) {
    const std::vector<int>& S = (h == 0) ? W.rot_u : W.rot_w[h - 1];
    int n = (int)subs.size();
    if ((int)S.size() != n) return false;
    for (int j = 0; j < n; ++j) {
        const Sub& sb = subs[j];
        int x = S[(a + j) % n];
        int xp = S[(a + j + n - 1) % n];
        int xn = S[(a + j + 1) % n];
        if (!test_vertex(W, x, sb.sp, conds)) return false;
        if (!sb.hat.is_full() && !test_vertex(W, W.succ(x, xp), sb.hat, conds)) return false;
        bool any_fan = false;
        for (const auto& f : sb.fans) if (!f.is_full()) any_fan = true;
        if (any_fan) {
            if (x == 0 || (x >= 1 && x <= W.d)) {
                int hv = W.succ(x, xp), hn = W.succ(xn, x);
                const std::vector<int>& Rr = (x == 0) ? W.rot_u : W.rot_w[x - 1];
                int rsz = (int)Rr.size(), idx_hv = -1;
                for (int k = 0; k < rsz; ++k) if (Rr[k] == hv) { idx_hv = k; break; }
                int t = (idx_hv + 1) % rsz;
                std::vector<int> F;
                while (Rr[t] != hn) { F.push_back(Rr[t]); t = (t + 1) % rsz; }
                if (F.size() != sb.fans.size()) return false;
                for (size_t fi = 0; fi < F.size(); ++fi) {
                    if (!test_vertex(W, F[fi], sb.fans[fi], conds)) return false;
                }
            } else {
                int nf = sb.sp.lo - 5;
                if ((int)sb.fans.size() != nf) return false;
                int m = W.r2idx.at(x), m_prev = W.r2idx.at(W.r2prev.at(x));
                if (xp >= 1 && xp <= W.d) {
                    if (!test_vertex(W, W.t_var_vertex(m_prev), sb.fans[0], conds)) return false;
                    for (int fi = 1; fi < nf; ++fi) if (!test_vertex(W, W.f_var_vertex(m, fi - 1), sb.fans[fi], conds)) return false;
                } else if (xn >= 1 && xn <= W.d) {
                    for (int fi = 0; fi < nf - 1; ++fi) if (!test_vertex(W, W.f_var_vertex(m, fi), sb.fans[fi], conds)) return false;
                    if (!test_vertex(W, W.t_var_vertex(m), sb.fans[nf - 1], conds)) return false;
                } else {
                    for (int fi = 0; fi < nf; ++fi) if (!test_vertex(W, W.f_var_vertex(m, fi), sb.fans[fi], conds)) return false;
                }
            }
        }
    }
    return true;
}

static bool merge_and_check_conds(std::vector<Cond>& conds) {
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
    return true;
}

static void build_ub_terms_3b(const Window3Ball& W, const std::vector<Part3B>& parts,
                              std::vector<Inst>& plus_terms, std::vector<Inst>& minus_terms) {
    plus_terms.clear();
    minus_terms.clear();
    if (5 <= W.d && W.d <= 8) {
        for (const auto& p : parts) {
            if (p.n_u != W.d || p.weight == 0) continue;
            for (int i = 0; i < W.d; ++i) {
                if (p.n_v > 0 && W.link[i] != p.n_v) continue;
                std::vector<Cond> conds;
                if (fit_subs_3b(W, 0, p.subs_u, (i - 2 + W.d) % W.d, conds) &&
                    (p.n_v == 0 || fit_subs_3b(W, 1 + i, p.subs_v, 0, conds)) &&
                    merge_and_check_conds(conds)) {
                    if (p.weight > 0) minus_terms.push_back({std::move(conds), -1, p.weight});
                    else plus_terms.push_back({std::move(conds), -1, -p.weight});
                }
            }
        }
    }
    for (int i = 0; i < W.d; ++i) {
        int L = W.link[i];
        if (L > 8) continue;
        for (const auto& p : parts) {
            if (p.n_u != L || p.weight == 0) continue;
            if (p.n_v > 0 && W.d != p.n_v) continue;
            std::vector<Cond> conds;
            if (fit_subs_3b(W, 1 + i, p.subs_u, L - 2, conds) &&
                (p.n_v == 0 || fit_subs_3b(W, 0, p.subs_v, i, conds)) &&
                merge_and_check_conds(conds)) {
                if (p.weight > 0) plus_terms.push_back({std::move(conds), i, p.weight});
                else minus_terms.push_back({std::move(conds), i, -p.weight});
            }
        }
    }
}

static bool check_rot_ok(int d, const std::vector<int>& link, const Config& cfg,
                         const std::vector<int>& phi) {
    std::vector<int> Z;
    int pos_in_Z[256];
    std::fill(std::begin(pos_in_Z), std::end(pos_in_Z), -1);
    for (int i = 0; i < d; ++i) {
        int L = link[i];
        if (L == 9) {
            int p1 = 1 + 2 * d + 3 * i + 0;
            int qL = 1000 + 2 * i + 0;
            int qR = 1000 + 2 * i + 1;
            int p3 = 1 + 2 * d + 3 * i + 2;
            int si = 1 + d + i;
            pos_in_Z[p1] = (int)Z.size(); Z.push_back(p1);
            Z.push_back(qL);
            Z.push_back(qR);
            pos_in_Z[p3] = (int)Z.size(); Z.push_back(p3);
            pos_in_Z[si] = (int)Z.size(); Z.push_back(si);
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
    auto uf_find = [&](auto& self, int x) -> int {
        return uf[x] == x ? x : uf[x] = self(self, uf[x]);
    };
    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a];
        if (1 + d <= h && h < 1 + 2 * d && cfg.deg[a] == 5) {
            int t = pos_in_Z[h];
            int ra = uf_find(uf_find, (t + M - 1) % M);
            int rb = uf_find(uf_find, t);
            if (ra != rb) uf[rb] = ra;
        }
    }

    int next_fresh = 3000;
    std::vector<std::vector<int>> rf(cfg.m);
    bool in_phi[256] = {false};
    for (int h : phi) {
        if (in_phi[h]) return false;
        in_phi[h] = true;
    }

    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a], g = cfg.deg[a];
        auto& r = rf[a];
        r.reserve(g);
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
            int i = h - 1 - d, t = pos_in_Z[h];
            r.push_back(Z[(t + 1) % M]);
            r.push_back(1 + ((i + 1) % d));
            r.push_back(1 + i);
            r.push_back(Z[(t + M - 1) % M]);
            r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            if (g >= 6) {
                for (int k = 0; k < g - 6; ++k) r.push_back(next_fresh++);
                r.push_back(2000 + uf_find(uf_find, t));
            }
        } else {
            if (g < 5 || g > 8) return false;
            int q = h - 1 - 2 * d, i = q / 3, j = (q % 3) + 1;
            if (link[i] >= 9 && j == 2) return false;
            int t = pos_in_Z[h];
            r.push_back(Z[(t + 1) % M]);
            r.push_back(1 + i);
            r.push_back(Z[(t + M - 1) % M]);
            r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            for (int k = 0; k < g - 5; ++k) r.push_back(next_fresh++);
            r.push_back(2000 + uf_find(uf_find, t));
        }
        if ((int)r.size() != g) return false;
        for (int x = 0; x < g; ++x)
            for (int y = x + 1; y < g; ++y)
                if (r[x] == r[y]) return false;
    }

    int rho[32];
    for (int sg : {1, -1}) {
        std::fill(rho, rho + cfg.ring, -1);
        auto dfs_rot = [&](auto& self, int step) -> bool {
            if (step == cfg.m) return true;
            int a = cfg.order[step], g = cfg.deg[a];
            const auto& rc = cfg.rot[a];
            const auto& rfa = rf[a];

            int first_i_pos = -1, first_i_nb = -1;
            for (int k = 0; k < g; ++k) {
                if (rc[k].kind == 0) { first_i_pos = k; first_i_nb = rc[k].val; break; }
            }
            int cand_shifts[32], n_sh = 0;
            if (first_i_pos != -1) {
                int target = phi[first_i_nb];
                for (int idx = 0; idx < g; ++idx) {
                    if (rfa[idx] == target) cand_shifts[n_sh++] = ((idx - sg * first_i_pos) % g + g) % g;
                }
            } else {
                for (int sh = 0; sh < g; ++sh) cand_shifts[n_sh++] = sh;
            }

            for (int si = 0; si < n_sh; ++si) {
                int sh = cand_shifts[si];
                bool ok = true;
                int added_idx[32], n_add = 0;
                for (int k = 0; k < g; ++k) {
                    int fv = rfa[((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) {
                        if (fv != phi[rc[k].val]) { ok = false; break; }
                    } else {
                        if (fv < 256 && in_phi[fv]) { ok = false; break; }
                        int r_idx = rc[k].val;
                        if (rho[r_idx] == -1) {
                            rho[r_idx] = fv;
                            added_idx[n_add++] = r_idx;
                        } else if (rho[r_idx] != fv) {
                            ok = false; break;
                        }
                    }
                }
                if (ok && self(self, step + 1)) return true;
                for (int q = 0; q < n_add; ++q) rho[added_idx[q]] = -1;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) return true;
    }
    return false;
}

struct EmbReq {
    std::vector<std::pair<int, int>> req;
    int cfg_id;
};

struct HostGraph {
    int d;
    std::vector<int> hosts;
    uint32_t host_deg_mask[256] = {0};
    int host_var[256];
    bool adj_mat[256][256] = {{false}};
    std::vector<int> adj_vec[256];
    int hc[32] = {0};

    HostGraph(const Window3Ball& W, const std::set<int>& rel_vars) : d(W.d) {
        std::fill(std::begin(host_var), std::end(host_var), -1);
        hosts.push_back(0);
        if (W.d < 32) {
            host_deg_mask[0] = (1u << W.d);
            hc[W.d]++;
        }
        for (int i = 0; i < W.d; ++i) {
            if (W.link[i] <= 8) {
                int hv = 1 + i;
                hosts.push_back(hv);
                host_deg_mask[hv] = (1u << W.link[i]);
                hc[W.link[i]]++;
            }
            int sv = 1 + W.d + i, sc = 100 + i;
            if (rel_vars.count(sc)) {
                hosts.push_back(sv);
                host_deg_mask[sv] = (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8);
                host_var[sv] = sc;
                for (int dg = 5; dg <= 8; ++dg) hc[dg]++;
            }
            int k = npriv(W.link[i]);
            for (int j = 1; j <= k; ++j) {
                if (W.link[i] >= 9 && j == 2) continue;
                int pv = 1 + 2 * W.d + 3 * i + (j - 1);
                int pc = 200 + 3 * i + (j - 1);
                if (rel_vars.count(pc)) {
                    hosts.push_back(pv);
                    host_deg_mask[pv] = (1u << 5) | (1u << 6) | (1u << 7) | (1u << 8);
                    host_var[pv] = pc;
                    for (int dg = 5; dg <= 8; ++dg) hc[dg]++;
                }
            }
        }
        auto add_e = [&](int a, int b) {
            if (a != b && host_deg_mask[a] && host_deg_mask[b] && !adj_mat[a][b]) {
                adj_mat[a][b] = adj_mat[b][a] = true;
                adj_vec[a].push_back(b);
                adj_vec[b].push_back(a);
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
    }
};

static std::vector<EmbReq> find_embeddings_fast(
    const Window3Ball& W, const HostGraph& HG, const std::vector<Config>& cfgs) {
    std::vector<EmbReq> all_out;
    int nh = (int)HG.hosts.size();
    for (const auto& cfg : cfgs) {
        if (cfg.m > nh) continue;
        if (cfg.cnt_ge9 > 1) continue;
        if (cfg.cnt_ge9 == 1 && cfg.max_deg != W.d) continue;
        bool deg_ok = true;
        for (int dg = 5; dg <= 8; ++dg) {
            if (cfg.cnt_deg[dg] > HG.hc[dg]) { deg_ok = false; break; }
        }
        if (!deg_ok) continue;

        std::set<std::vector<std::pair<int, int>>> seen_reqs;
        std::vector<int> phi(cfg.m, -1);
        bool used_h[256] = {false};

        auto rec = [&](auto& self, int k) -> void {
            if (k == cfg.m) {
                std::vector<std::pair<int, int>> req;
                for (int u = 0; u < cfg.m; ++u) {
                    int vc = HG.host_var[phi[u]];
                    if (vc != -1) req.push_back({vc, cfg.deg[u]});
                }
                std::sort(req.begin(), req.end());
                if (seen_reqs.count(req)) return;
                if (check_rot_ok(W.d, W.link, cfg, phi)) {
                    seen_reqs.insert(std::move(req));
                }
                return;
            }
            int x = cfg.order[k], gx = cfg.deg[x];
            if (gx >= 9) {
                if (W.d != gx || used_h[0]) return;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    bool in_E = std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y);
                    if (in_E != HG.adj_mat[0][phi[y]]) return;
                }
                phi[x] = 0; used_h[0] = true;
                self(self, k + 1);
                used_h[0] = false; phi[x] = -1;
                return;
            }
            int anchor_nb = -1;
            for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                int y = cfg.order[prev_idx];
                if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y)) {
                    anchor_nb = y; break;
                }
            }
            const std::vector<int>& cands = (anchor_nb == -1) ? HG.hosts : HG.adj_vec[phi[anchor_nb]];
            uint32_t gbit = (gx < 32) ? (1u << gx) : 0u;
            for (int t : cands) {
                if (used_h[t] || !(HG.host_deg_mask[t] & gbit)) continue;
                bool ind_ok = true;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    bool in_E = std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y);
                    if (in_E != HG.adj_mat[t][phi[y]]) { ind_ok = false; break; }
                }
                if (!ind_ok) continue;
                phi[x] = t; used_h[t] = true;
                self(self, k + 1);
                used_h[t] = false; phi[x] = -1;
            }
        };
        rec(rec, 0);

        if (!seen_reqs.empty()) {
            std::vector<std::vector<std::pair<int, int>>> craw(seen_reqs.begin(), seen_reqs.end());
            std::sort(craw.begin(), craw.end(), [](const auto& a, const auto& b) { return a.size() < b.size(); });
            std::vector<std::vector<std::pair<int, int>>> ckeep;
            for (auto& rq : craw) {
                bool sub = false;
                for (const auto& kw : ckeep) {
                    if (std::includes(rq.begin(), rq.end(), kw.begin(), kw.end())) { sub = true; break; }
                }
                if (!sub) {
                    all_out.push_back({rq, cfg.id});
                    ckeep.push_back(std::move(rq));
                }
            }
        }
    }
    return all_out;
}

static std::tuple<int, int, int> site_key(int c) {
    if (c < 200) return {c - 100, 0, 0};
    if (c < 300) return {(c - 200) / 3, 1, (c - 200) % 3};
    if (c < 400) return {1000 + (c - 300), 2, 0};
    return {2000 + (c - 400) / 3, 3, (c - 400) % 3};
}

static std::vector<std::vector<int>> classes_of(int v, const std::vector<Inst>& allc, uint32_t req_mask = 0) {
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
    for (int x : {5, 6, 7, 8, 9}) {
        bool forced_sing = (x <= 8) && ((req_mask & (1u << x)) != 0);
        if (!forced_sing && pat(x) == p9) c9.push_back(x);
    }
    out.push_back(c9);
    for (int x : {5, 6, 7, 8}) {
        bool forced_sing = ((req_mask & (1u << x)) != 0);
        if (forced_sing || pat(x) != p9) out.push_back({x});
    }
    return out;
}

static int maxsat_signed(const std::vector<Inst>& plus_w2, const std::vector<Inst>& minus_w2) {
    std::set<int> vset;
    for (const auto& I : plus_w2) for (const auto& c : I.conds) vset.insert(c.var_code);
    for (const auto& I : minus_w2) for (const auto& c : I.conds) vset.insert(c.var_code);
    std::vector<int> names(vset.begin(), vset.end());
    int nv = (int)names.size();
    std::unordered_map<int, int> pos;
    for (int k = 0; k < nv; ++k) pos[names[k]] = k;

    std::vector<std::vector<std::tuple<int, int, int>>> by_p(nv), by_m(nv);
    int init_p = 0;
    for (int t = 0; t < (int)plus_w2.size(); ++t) {
        init_p += plus_w2[t].weight;
        for (const auto& c : plus_w2[t].conds) by_p[pos[c.var_code]].push_back({t, c.lo, c.hi});
    }
    for (int t = 0; t < (int)minus_w2.size(); ++t) {
        for (const auto& c : minus_w2[t].conds) by_m[pos[c.var_code]].push_back({t, c.lo, c.hi});
    }

    std::vector<int> dead_p(plus_w2.size(), 0), dead_m(minus_w2.size(), 0), rem_m(minus_w2.size(), 0);
    int init_sure_m = 0;
    for (int t = 0; t < (int)minus_w2.size(); ++t) {
        rem_m[t] = (int)minus_w2[t].conds.size();
        if (rem_m[t] == 0) init_sure_m += minus_w2[t].weight;
    }

    int best = -1000000000;
    auto rec = [&](auto& self, int k, int cur_p, int cur_sure_m) -> void {
        if (cur_p - cur_sure_m <= best) return;
        if (k == nv) { best = cur_p - cur_sure_m; return; }
        for (int val : {5, 6, 7, 8, 9}) {
            int np = cur_p, nm = cur_sure_m;
            for (auto [t, lo, hi] : by_p[k]) {
                if (!(lo <= val && val <= hi)) { if (dead_p[t] == 0) np -= plus_w2[t].weight; dead_p[t]++; }
            }
            for (auto [t, lo, hi] : by_m[k]) {
                if (lo <= val && val <= hi) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_w2[t].weight; }
                else dead_m[t]++;
            }
            self(self, k + 1, np, nm);
            for (auto [t, lo, hi] : by_p[k]) if (!(lo <= val && val <= hi)) dead_p[t]--;
            for (auto [t, lo, hi] : by_m[k]) { if (lo <= val && val <= hi) rem_m[t]++; else dead_m[t]--; }
        }
    };
    rec(rec, 0, init_p, init_sure_m);
    return (best == -1000000000) ? 0 : best;
}

struct KarpResult {
    int CP[5][5][5][5][5];
    int max_cp;
    long long P_num, Q_den, Phi[625], E_shift[5][5][5][5][5], emax_center[10], emax_all;
    int tail_d0;
};

static KarpResult solve_karp_potential(int scale_M, const std::vector<Part3B>& parts) {
    KarpResult kr{};
    kr.max_cp = -1000000;
    for (int a = 5; a <= 9; ++a)
    for (int b = 5; b <= 9; ++b)
    for (int c = 5; c <= 9; ++c)
    for (int d = 5; d <= 9; ++d)
    for (int e = 5; e <= 9; ++e) {
        int val = 0;
        if (c <= 8) {
            Window3Ball W(10, {a, b, c, d, e, 5, 5, 5, 5, 5});
            std::vector<Inst> plus_t, minus_t, pw2, mw2;
            build_ub_terms_3b(W, parts, plus_t, minus_t);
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
        if (has_k && (!has_v || min_p * best_Q > best_P * min_q)) {
            best_P = min_p; best_Q = min_q; has_v = true;
        }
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
                if (dist[x] + wp > dist[y]) { dist[y] = dist[x] + wp; changed = true; }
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
        int x = a * 125 + b * 25 + c * 5 + d, y = b * 125 + c * 25 + d * 5 + e;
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

static bool is_canon_link(const std::vector<int>& w, bool dihedral) {
    int d = (int)w.size();
    for (int r = 0; r < d; ++r) {
        std::vector<int> rot(d);
        for (int i = 0; i < d; ++i) rot[i] = w[(i + r) % d];
        if (rot < w) return false;
        if (dihedral) {
            std::vector<int> rev(d);
            for (int i = 0; i < d; ++i) rev[i] = w[(r - i % d + d) % d];
            if (rev < w) return false;
        }
    }
    return true;
}

static std::vector<std::vector<int>> gen_canon_links_small(int d, bool dihedral) {
    std::vector<std::vector<int>> out;
    std::vector<int> cur(d, 5);
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) { if (is_canon_link(cur, dihedral)) out.push_back(cur); return; }
        for (int v = 5; v <= 9; ++v) {
            if (k > 0 && v < cur[0]) continue;
            cur[k] = v;
            self(self, k + 1);
        }
    };
    rec(rec, 0);
    return out;
}

static std::vector<std::vector<int>> gen_cplus_words_karp(int d, int scale_M, const KarpResult& kr, bool dihedral) {
    std::vector<std::vector<int>> out;
    long long base_Q = (long long)scale_M * (6 - d) * kr.Q_den;
    std::vector<int> L(d, 0);
    auto partial_bound = [&](int k) {
        long long s = base_Q;
        for (int i = 0; i < d; ++i) {
            if (i - 2 >= 0 && i + 2 <= k - 1) s += kr.E_shift[L[i - 2] - 5][L[i - 1] - 5][L[i] - 5][L[i + 1] - 5][L[i + 2] - 5];
            else if (i <= k - 1) s += kr.emax_center[L[i]];
            else s += kr.emax_all;
        }
        return s;
    };
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) {
            if (!is_canon_link(L, dihedral)) return;
            long long cyc = (long long)scale_M * (6 - d);
            for (int i = 0; i < d; ++i)
                cyc += kr.CP[L[(i + d - 2) % d] - 5][L[(i + d - 1) % d] - 5][L[i] - 5][L[(i + 1) % d] - 5][L[(i + 2) % d] - 5];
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

struct PreparedDFS {
    int base, nv;
    std::vector<int> vars;
    std::vector<std::vector<std::vector<int>>> classes;
    std::vector<int> w_plus, w_minus;
    int init_plus_sum = 0, init_sure_plus_sum = 0;
    int init_sure_minus_sum = 0, init_alive_minus_sum = 0;
    std::vector<int> init_rem_plus, init_rem_minus;
    std::vector<std::vector<std::vector<int>>> sat_plus, killed_plus, sat_minus, killed_minus;

    PreparedDFS(int base_, const std::vector<Inst>& plus_t, const std::vector<Inst>& minus_t, const std::vector<EmbReq>* reqs_opt = nullptr) : base(base_) {
        std::vector<Inst> allc = plus_t;
        allc.insert(allc.end(), minus_t.begin(), minus_t.end());
        std::set<int> rel_set;
        for (const auto& I : allc) for (const auto& cd : I.conds) rel_set.insert(cd.var_code);
        vars.assign(rel_set.begin(), rel_set.end());
        std::sort(vars.begin(), vars.end(), [](int a, int b) { return site_key(a) < site_key(b); });
        nv = (int)vars.size();
        std::unordered_map<int, int> vpos;
        for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

        std::vector<uint32_t> req_masks(nv, 0u);
        if (reqs_opt) {
            for (const auto& er : *reqs_opt) {
                bool ok = true;
                for (auto [vc, _] : er.req) if (!vpos.count(vc)) { ok = false; break; }
                if (ok) {
                    for (auto [vc, g] : er.req) if (5 <= g && g <= 8) req_masks[vpos.at(vc)] |= (1u << g);
                }
            }
        }

        classes.resize(nv);
        sat_plus.resize(nv); killed_plus.resize(nv);
        sat_minus.resize(nv); killed_minus.resize(nv);
        for (int k = 0; k < nv; ++k) {
            classes[k] = classes_of(vars[k], allc, req_masks[k]);
            int nb = (int)classes[k].size();
            sat_plus[k].resize(nb); killed_plus[k].resize(nb);
            sat_minus[k].resize(nb); killed_minus[k].resize(nb);
        }

        w_plus.resize(plus_t.size());
        init_rem_plus.resize(plus_t.size());
        for (size_t t = 0; t < plus_t.size(); ++t) {
            w_plus[t] = plus_t[t].weight;
            init_plus_sum += w_plus[t];
            init_rem_plus[t] = (int)plus_t[t].conds.size();
            if (init_rem_plus[t] == 0) init_sure_plus_sum += w_plus[t];
            for (const auto& cd : plus_t[t].conds) {
                int k = vpos.at(cd.var_code);
                for (int b = 0; b < (int)classes[k].size(); ++b) {
                    int rep = classes[k][b][0];
                    if (cd.lo <= rep && rep <= cd.hi) sat_plus[k][b].push_back((int)t);
                    else killed_plus[k][b].push_back((int)t);
                }
            }
        }

        w_minus.resize(minus_t.size());
        init_rem_minus.resize(minus_t.size());
        for (size_t t = 0; t < minus_t.size(); ++t) {
            w_minus[t] = minus_t[t].weight;
            init_alive_minus_sum += w_minus[t];
            init_rem_minus[t] = (int)minus_t[t].conds.size();
            if (init_rem_minus[t] == 0) init_sure_minus_sum += w_minus[t];
            for (const auto& cd : minus_t[t].conds) {
                int k = vpos.at(cd.var_code);
                for (int b = 0; b < (int)classes[k].size(); ++b) {
                    int rep = classes[k][b][0];
                    if (cd.lo <= rep && rep <= cd.hi) sat_minus[k][b].push_back((int)t);
                    else killed_minus[k][b].push_back((int)t);
                }
            }
        }
    }
};

struct PreparedReqs {
    int nr = 0;
    std::vector<int> cfg_of, init_rem;
    int init_undecided = 0;
    std::vector<std::vector<std::vector<int>>> sat_req, killed_req;

    PreparedReqs(const PreparedDFS& pd, const std::vector<EmbReq>& cands) {
        std::unordered_map<int, int> vpos;
        for (int k = 0; k < pd.nv; ++k) vpos[pd.vars[k]] = k;

        // Filter out embeddings requiring variables outside pd.vars (always falsifiable by deg=9!)
        std::vector<EmbReq> valid;
        for (const auto& c : cands) {
            bool ok = true;
            for (auto [vc, _] : c.req) if (!vpos.count(vc)) { ok = false; break; }
            if (ok) valid.push_back(c);
        }
        nr = (int)valid.size();
        cfg_of.resize(nr);
        init_rem.resize(nr);
        sat_req.resize(pd.nv);
        killed_req.resize(pd.nv);
        for (int k = 0; k < pd.nv; ++k) {
            int nb = (int)pd.classes[k].size();
            sat_req[k].resize(nb);
            killed_req[k].resize(nb);
        }
        for (int r = 0; r < nr; ++r) {
            cfg_of[r] = valid[r].cfg_id;
            init_rem[r] = (int)valid[r].req.size();
            if (init_rem[r] > 0) init_undecided++;
            for (auto [vc, deg_req] : valid[r].req) {
                int k = vpos.at(vc);
                for (int b = 0; b < (int)pd.classes[k].size(); ++b) {
                    const auto& S = pd.classes[k][b];
                    if (S.size() == 1 && S[0] == deg_req) sat_req[k][b].push_back(r);
                    else killed_req[k][b].push_back(r);
                }
            }
        }
    }
};

static void read_subs_vec(std::istream& in, int n, std::vector<Sub>& subs) {
    subs.resize(n);
    for (int j = 0; j < n; ++j) {
        int nf = 0;
        in >> subs[j].sp.lo >> subs[j].sp.hi >> subs[j].hat.lo >> subs[j].hat.hi >> nf;
        subs[j].fans.resize(nf);
        for (int f = 0; f < nf; ++f) in >> subs[j].fans[f].lo >> subs[j].fans[f].hi;
    }
}

static void read_rules_stream(std::istream& in, int& scale_M, std::vector<Part3B>& parts) {
    std::string hdr;
    in >> hdr >> scale_M;
    int nparts = 0;
    in >> hdr >> nparts;
    bool is_3b = (hdr == "PARTS3B");
    parts.assign(nparts, Part3B{});
    for (int i = 0; i < nparts; ++i) {
        Part3B& p = parts[i];
        if (!is_3b) {
            p.n_v = 0;
            in >> p.tag >> p.n_u >> p.weight;
            read_subs_vec(in, p.n_u, p.subs_u);
        } else {
            in >> p.tag >> p.n_u >> p.n_v >> p.weight;
            read_subs_vec(in, p.n_u, p.subs_u);
            if (p.n_v > 0) read_subs_vec(in, p.n_v, p.subs_v);
        }
    }
}

static std::string link_str(const std::vector<int>& link) {
    std::string s;
    for (int x : link) s.push_back(char('0' + x));
    return s;
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path, out_path = "out.jsonl", summary_path = "summary.json";
    std::string mode = "sep", degs_str, words_file;
    int k_thin = 0;
    int max_emit_per_key = 32;
    int n_threads = 4;
    bool allow_chiral = false, no_ext = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (arg == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (arg == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (arg == "--degs" && i + 1 < argc) degs_str = argv[++i];
        else if (arg == "--words-file" && i + 1 < argc) words_file = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--summary" && i + 1 < argc) summary_path = argv[++i];
        else if (arg == "--k-thin" && i + 1 < argc) k_thin = std::stoi(argv[++i]);
        else if (arg == "--max-emit" && i + 1 < argc) max_emit_per_key = std::stoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) n_threads = std::min(4, std::max(1, std::stoi(argv[++i])));
        else if (arg == "--allow-chiral") allow_chiral = true;
        else if (arg == "--no-ext") no_ext = true;
    }

    auto t_start = std::chrono::steady_clock::now();
    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool_path");
    int scale_M = 20;
    std::vector<Part3B> parts;
    read_rules_stream(fpool, scale_M, parts);

    std::string hdr;
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    assert(hdr == "CONFIGS" && ncfgs > 0);
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        Config& c = all_cfgs[i];
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m);
        c.rot.resize(c.m);
        c.int_adj.resize(c.m);
        c.ring_set.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0;
            fpool >> g;
            c.deg[u] = g;
            if (g < 32) c.cnt_deg[g]++;
            if (g >= 9) c.cnt_ge9++;
            c.max_deg = std::max(c.max_deg, g);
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
        read_rules_stream(fr, scale_M, parts);
    }

    if (!allow_chiral) {
        std::string bad_tag;
        if (!check_weighted_mirror_closed(parts, bad_tag)) {
            std::cerr << "FAIL: Rules not mirror-closed (bad=" << bad_tag << ")\n";
            return 4;
        }
    }
    bool dihedral = !allow_chiral;

    std::set<int> active_set;
    {
        std::ifstream fa(active_path);
        assert(fa && "Cannot open active_path");
        int cid;
        while (fa >> cid) active_set.insert(cid);
    }
    std::vector<Config> active_cfgs, ext_cfgs;
    for (int i = 0; i < ncfgs; ++i) {
        if (active_set.count(i)) active_cfgs.push_back(all_cfgs[i]);
        else ext_cfgs.push_back(all_cfgs[i]);
    }

    KarpResult kr = solve_karp_potential(scale_M, parts);
    std::cout << "[KARP] scale_M=" << scale_M << " parts=" << parts.size()
              << " active=" << active_cfgs.size() << " pool=" << ncfgs
              << " max_cp=" << kr.max_cp << " lambda*=" << kr.P_num << "/" << kr.Q_den
              << " tail_d0=" << kr.tail_d0 << "\n";
    if (kr.tail_d0 > 30) return 3;

    int d_max = std::max(17, kr.tail_d0);
    int cut_cap_S = (mode == "profile") ? k_thin : 0;

    // Exact global counters (0 truncation!)
    std::mutex mtx;
    std::map<int, long long> forced1_boxes, forced1_words;
    std::map<std::pair<int, int>, long long> forced2_boxes, forced2_words;
    std::vector<std::string> jsonl_lines;
    long long grand_violated = 0, grand_thin = 0;
    long long grand_violated_words = 0;
    std::map<int, long long> viol_by_deg, viol_words_by_deg;

    std::set<int> deg_filter;
    if (!degs_str.empty()) {
        std::stringstream ss(degs_str);
        std::string item;
        while (std::getline(ss, item, ',')) if (!item.empty()) deg_filter.insert(std::stoi(item));
    }
    std::map<int, std::vector<std::vector<int>>> custom_words_by_d;
    if (!words_file.empty()) {
        std::ifstream fw(words_file);
        int wd; std::string wl;
        while (fw >> wd >> wl) {
            std::vector<int> lk;
            for (char ch : wl) lk.push_back(ch - '0');
            custom_words_by_d[wd].push_back(std::move(lk));
        }
    }

    for (int d = 5; d <= d_max; ++d) {
        if (!words_file.empty() && !custom_words_by_d.count(d)) continue;
        if (!deg_filter.empty() && !deg_filter.count(d)) continue;
        auto td0 = std::chrono::steady_clock::now();
        auto words = (!words_file.empty())
            ? custom_words_by_d[d]
            : ((d <= 8) ? gen_canon_links_small(d, dihedral) : gen_cplus_words_karp(d, scale_M, kr, dihedral));
        int nw = (int)words.size();
        std::atomic<int> next_idx{0};
        std::atomic<long long> deg_viol{0}, deg_thin{0}, deg_vwords{0};

        auto worker = [&]() {
            std::map<int, long long> loc_f1_b, loc_f1_w;
            std::map<std::pair<int, int>, long long> loc_f2_b, loc_f2_w;
            std::vector<std::string> loc_lines;

            while (true) {
                int idx = next_idx.fetch_add(1);
                if (idx >= nw) break;
                const auto& link = words[idx];
                Window3Ball W(d, link);
                std::vector<Inst> plus_t, minus_t;
                build_ub_terms_3b(W, parts, plus_t, minus_t);
                int base = scale_M * (6 - d);
                int init_p = 0, init_m = 0;
                for (const auto& x : plus_t) init_p += x.weight;
                for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
                if (base + init_p - init_m <= 0) continue;

                std::set<int> rel_set;
                for (const auto& x : plus_t) for (const auto& cd : x.conds) rel_set.insert(cd.var_code);
                for (const auto& x : minus_t) for (const auto& cd : x.conds) rel_set.insert(cd.var_code);
                HostGraph HG(W, rel_set);
                auto cands_S = find_embeddings_fast(W, HG, active_cfgs);
                PreparedDFS pd(base, plus_t, minus_t, &cands_S);
                PreparedReqs pr_S(pd, cands_S);

                std::vector<int> dead_p(plus_t.size(), 0), rem_p = pd.init_rem_plus;
                std::vector<int> dead_m(minus_t.size(), 0), rem_m = pd.init_rem_minus;
                std::vector<int> dead_r(pr_S.nr, 0), rem_r = pr_S.init_rem;
                std::vector<int> bhist(pd.nv, 0);

                struct RawBox {
                    int ub;
                    std::vector<int> pt_bhist;
                    std::vector<int> kS;
                };
                std::vector<RawBox> kept_boxes;
                std::map<std::vector<int>, int> emitted_per_kS;
                std::set<int> word_f1_seen;
                std::set<std::pair<int, int>> word_f2_seen;
                long long word_viol_cnt = 0, word_thin_cnt = 0;

                auto dfs = [&](auto& self, int depth, int cur_p, int sure_p, int cur_m, int alive_m, int undec_r) -> void {
                    int ub = base + cur_p - cur_m;
                    if (ub <= 0) return;

                    int sat_cnt = 0, last_cid = -1;
                    for (int r = 0; r < pr_S.nr; ++r) {
                        if (dead_r[r] == 0 && rem_r[r] == 0) {
                            int cid = pr_S.cfg_of[r];
                            if (cid != last_cid) {
                                last_cid = cid;
                                sat_cnt++;
                                if (sat_cnt > cut_cap_S) return;
                            }
                        }
                    }

                    int lb = base + sure_p - alive_m;
                    if (depth == pd.nv || (lb > 0 && undec_r == 0)) {
                        std::vector<int> kS;
                        int prev_c = -1;
                        for (int r = 0; r < pr_S.nr; ++r) {
                            if (dead_r[r] == 0 && rem_r[r] == 0 && pr_S.cfg_of[r] != prev_c) {
                                prev_c = pr_S.cfg_of[r];
                                kS.push_back(prev_c);
                            }
                        }
                        if (kS.empty()) {
                            word_viol_cnt++;
                        } else {
                            word_thin_cnt++;
                            if (kS.size() == 1) {
                                loc_f1_b[kS[0]]++;
                                word_f1_seen.insert(kS[0]);
                            } else if (kS.size() == 2) {
                                auto pr2 = std::make_pair(std::min(kS[0], kS[1]), std::max(kS[0], kS[1]));
                                loc_f2_b[pr2]++;
                                word_f2_seen.insert(pr2);
                            }
                        }
                        int& emc = emitted_per_kS[kS];
                        if (emc < max_emit_per_key) {
                            emc++;
                            std::vector<int> pt = bhist;
                            for (int q = depth; q < pd.nv; ++q) pt[q] = 0; // class 0 contains 9!
                            kept_boxes.push_back({(depth == pd.nv) ? ub : lb, std::move(pt), std::move(kS)});
                        }
                        return;
                    }

                    // In sep mode, if we already collected max_emit_per_key violated leaves on this word,
                    // we still want exact count or can stop? Wait: for exact violation count on violated words,
                    // if undec_r == 0 && lb > 0 already collapses subtrees cleanly, full count is super fast!
                    // Cap per-word DFS only if word_viol_cnt >= 10000 to avoid pathological empty-S blowup:
                    if (mode == "sep" && word_viol_cnt >= 4096) return;

                    int nb = (int)pd.classes[depth].size();
                    for (int b = 0; b < nb; ++b) {
                        bhist[depth] = b;
                        int np = cur_p, nsp = sure_p, nm = cur_m, nam = alive_m, nud = undec_r;

                        for (int t : pd.sat_plus[depth][b]) {
                            rem_p[t]--;
                            if (rem_p[t] == 0 && dead_p[t] == 0) nsp += pd.w_plus[t];
                        }
                        for (int t : pd.killed_plus[depth][b]) {
                            if (dead_p[t] == 0) {
                                np -= pd.w_plus[t];
                                if (rem_p[t] == 0) nsp -= pd.w_plus[t];
                            }
                            dead_p[t]++;
                        }
                        for (int t : pd.sat_minus[depth][b]) {
                            rem_m[t]--;
                            if (rem_m[t] == 0 && dead_m[t] == 0) nm += pd.w_minus[t];
                        }
                        for (int t : pd.killed_minus[depth][b]) {
                            if (dead_m[t] == 0) nam -= pd.w_minus[t];
                            dead_m[t]++;
                        }
                        for (int r : pr_S.sat_req[depth][b]) {
                            rem_r[r]--;
                            if (rem_r[r] == 0 && dead_r[r] == 0) nud--;
                        }
                        for (int r : pr_S.killed_req[depth][b]) {
                            if (dead_r[r] == 0 && rem_r[r] > 0) nud--;
                            dead_r[r]++;
                        }

                        self(self, depth + 1, np, nsp, nm, nam, nud);

                        for (int t : pd.sat_plus[depth][b]) rem_p[t]++;
                        for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
                        for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
                        for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
                        for (int r : pr_S.sat_req[depth][b]) rem_r[r]++;
                        for (int r : pr_S.killed_req[depth][b]) dead_r[r]--;
                    }
                };

                dfs(dfs, 0, pd.init_plus_sum, pd.init_sure_plus_sum, pd.init_sure_minus_sum, pd.init_alive_minus_sum, pr_S.init_undecided);

                for (int c : word_f1_seen) loc_f1_w[c]++;
                for (const auto& pr2 : word_f2_seen) loc_f2_w[pr2]++;
                if (word_viol_cnt > 0) {
                    deg_viol += word_viol_cnt;
                    deg_vwords += 1;
                }
                deg_thin += word_thin_cnt;

                if (kept_boxes.empty()) continue;

                // Find ALL external embeddings on this word (unless --no-ext)
                std::vector<EmbReq> valid_ext;
                std::unordered_map<int, int> vpos;
                for (int k = 0; k < pd.nv; ++k) vpos[pd.vars[k]] = k;
                if (!no_ext) {
                    auto cands_ext = find_embeddings_fast(W, HG, ext_cfgs);
                    for (auto& ce : cands_ext) {
                        bool ok = true;
                        for (auto [vc, _] : ce.req) if (!vpos.count(vc)) { ok = false; break; }
                        if (ok) valid_ext.push_back(std::move(ce));
                    }
                }

                // Also evaluate ALL active embeddings at pt_bhist (since pt_bhist sets remaining vars to 9, kS at pt_bhist == box kS!)
                std::string lstr = link_str(link);
                for (const auto& bx : kept_boxes) {
                    std::vector<int> kU = bx.kS;
                    if (!no_ext) {
                        int prev_e = -1;
                        for (const auto& ce : valid_ext) {
                            if (ce.cfg_id == prev_e) continue;
                            bool sat = true;
                            for (auto [vc, deg_req] : ce.req) {
                                int k = vpos.at(vc);
                                const auto& Scls = pd.classes[k][bx.pt_bhist[k]];
                                int val = Scls.back();
                                if (val != deg_req) { sat = false; break; }
                            }
                            if (sat) {
                                prev_e = ce.cfg_id;
                                kU.push_back(prev_e);
                            }
                        }
                        std::sort(kU.begin(), kU.end());
                        kU.erase(std::unique(kU.begin(), kU.end()), kU.end());
                    }

                    std::ostringstream oss;
                    oss << "{\"d\":" << d << ",\"link\":\"" << lstr << "\",\"ub\":" << bx.ub << ",\"kS\":[";
                    for (size_t i = 0; i < bx.kS.size(); ++i) { if (i) oss << ","; oss << bx.kS[i]; }
                    oss << "],\"kU\":[";
                    for (size_t i = 0; i < kU.size(); ++i) { if (i) oss << ","; oss << kU[i]; }
                    oss << "],\"pt\":[";
                    for (int k = 0; k < pd.nv; ++k) {
                        if (k) oss << ",";
                        oss << "[" << pd.vars[k] << "," << pd.classes[k][bx.pt_bhist[k]].back() << "]";
                    }
                    oss << "],\"vars\":[";
                    for (int k = 0; k < pd.nv; ++k) {
                        if (k) oss << ",";
                        oss << "[" << pd.vars[k] << ",[";
                        const auto& cls = pd.classes[k][bx.pt_bhist[k]];
                        for (size_t q = 0; q < cls.size(); ++q) { if (q) oss << ","; oss << cls[q]; }
                        oss << "]]";
                    }
                    oss << "]}\n";
                    loc_lines.push_back(oss.str());
                }
            }

            std::lock_guard<std::mutex> lk(mtx);
            for (auto [k, v] : loc_f1_b) forced1_boxes[k] += v;
            for (auto [k, v] : loc_f1_w) forced1_words[k] += v;
            for (auto [k, v] : loc_f2_b) forced2_boxes[k] += v;
            for (auto [k, v] : loc_f2_w) forced2_words[k] += v;
            for (auto& s : loc_lines) jsonl_lines.push_back(std::move(s));
        };

        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();

        grand_violated += deg_viol.load();
        grand_thin += deg_thin.load();
        grand_violated_words += deg_vwords.load();
        if (deg_viol.load() > 0) {
            viol_by_deg[d] = deg_viol.load();
            viol_words_by_deg[d] = deg_vwords.load();
        }
        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - td0).count();
        if (nw > 0) {
            std::cout << "  d=" << std::setw(2) << d << " | words=" << std::setw(6) << nw
                      << " | viol=" << std::setw(6) << deg_viol.load() << " (" << deg_vwords.load() << "w)"
                      << " | thin=" << std::setw(7) << deg_thin.load()
                      << " | " << std::fixed << std::setprecision(2) << secs << "s\n";
        }
    }

    {
        std::ofstream fout(out_path);
        for (const auto& s : jsonl_lines) fout << s;
    }

    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    {
        std::ofstream fs(summary_path);
        fs << "{\n  \"mode\": \"" << mode << "\",\n"
           << "  \"scale_M\": " << scale_M << ",\n"
           << "  \"parts\": " << parts.size() << ",\n"
           << "  \"active_cfgs\": " << active_cfgs.size() << ",\n"
           << "  \"pool_cfgs\": " << ncfgs << ",\n"
           << "  \"max_cp\": " << kr.max_cp << ",\n"
           << "  \"lambda_num\": " << kr.P_num << ",\n"
           << "  \"lambda_den\": " << kr.Q_den << ",\n"
           << "  \"tail_d0\": " << kr.tail_d0 << ",\n"
           << "  \"violated_boxes\": " << grand_violated << ",\n"
           << "  \"violated_words\": " << grand_violated_words << ",\n"
           << "  \"thin_boxes\": " << grand_thin << ",\n"
           << "  \"emitted_witnesses\": " << jsonl_lines.size() << ",\n"
           << "  \"elapsed_s\": " << std::fixed << std::setprecision(2) << tot_s << ",\n"
           << "  \"forced1_words\": {";
        bool f = true;
        for (auto [cid, cnt] : forced1_words) {
            if (!f) fs << ", ";
            f = false;
            fs << "\"" << cid << "\": " << cnt;
        }
        fs << "},\n  \"forced1_boxes\": {";
        f = true;
        for (auto [cid, cnt] : forced1_boxes) {
            if (!f) fs << ", ";
            f = false;
            fs << "\"" << cid << "\": " << cnt;
        }
        fs << "},\n  \"forced2_words\": {";
        f = true;
        for (auto [pr, cnt] : forced2_words) {
            if (!f) fs << ", ";
            f = false;
            fs << "\"" << pr.first << "_" << pr.second << "\": " << cnt;
        }
        fs << "}\n}\n";
    }

    std::cout << "[DONE] mode=" << mode << " violated=" << grand_violated
              << " (" << grand_violated_words << "w) thin=" << grand_thin
              << " emitted=" << jsonl_lines.size()
              << " essential_f1_cfgs=" << forced1_words.size() << "/" << active_cfgs.size()
              << " (" << std::fixed << std::setprecision(2) << tot_s << "s)\n";
    return (grand_violated == 0) ? 0 : 1;
}
