// South-West Ultra-Low-R Coalescence & Rule-Annihilation Engine v2 (Full-S^2 Sound, Delta-Accelerated + Cap8 Hull)
//
// Strictly isolated in /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules/.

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
    bool operator!=(const Range& o) const { return !(*this == o); }
};

struct Sub {
    Range sp;
    Range hat;
    std::vector<Range> fans;
    bool operator==(const Sub& o) const { return sp == o.sp && hat == o.hat && fans == o.fans; }
};

struct Part {
    std::string tag;
    int n;
    int weight;
    std::vector<Sub> subs;
};

static bool same_subs(const Part& a, const Part& b) {
    return a.n == b.n && a.subs == b.subs;
}

static Part make_mirror_part(const Part& p, const std::string& mtag) {
    Part mp;
    mp.tag = mtag;
    mp.n = p.n;
    mp.weight = p.weight;
    mp.subs.resize(p.n);
    for (int k = 0; k < p.n; ++k) {
        const Sub& s4 = p.subs[((4 - k) % p.n + p.n) % p.n];
        const Sub& s5 = p.subs[((5 - k) % p.n + p.n) % p.n];
        mp.subs[k].sp = s4.sp;
        mp.subs[k].hat = s5.hat;
        mp.subs[k].fans.assign(s4.fans.rbegin(), s4.fans.rend());
    }
    return mp;
}

static std::vector<Part> make_mirror_table(const std::vector<Part>& parts) {
    std::vector<Part> out;
    out.reserve(parts.size());
    for (const auto& p : parts) out.push_back(make_mirror_part(p, p.tag + "_mir"));
    return out;
}

static void canonicalize_fans(Part& p) {
    for (int j = 0; j < p.n; ++j) {
        auto& sb = p.subs[j];
        if (!(sb.sp.lo == sb.sp.hi && 6 <= sb.sp.lo && sb.sp.lo <= 8)) {
            sb.fans.clear();
        } else if (!sb.fans.empty()) {
            bool all_f = true;
            for (const auto& fr : sb.fans) if (!fr.is_full()) all_f = false;
            if (all_f) sb.fans.clear();
        }
    }
}

static void verify_part_valid(const Part& p) {
    assert(5 <= p.n && p.n <= 8);
    assert(p.weight != 0 && (int)p.subs.size() == p.n);
    for (int j = 0; j < p.n; ++j) {
        const Sub& sb = p.subs[j];
        assert(5 <= sb.sp.lo && sb.sp.lo <= sb.sp.hi && sb.sp.hi <= 9);
        assert(5 <= sb.hat.lo && sb.hat.lo <= sb.hat.hi && sb.hat.hi <= 9);
        if (!sb.fans.empty()) {
            assert(sb.sp.lo == sb.sp.hi && 6 <= sb.sp.lo && sb.sp.lo <= 8);
            assert((int)sb.fans.size() == sb.sp.lo - 5);
            for (const auto& fr : sb.fans) {
                assert(5 <= fr.lo && fr.lo <= fr.hi && fr.hi <= 9);
            }
        }
    }
}

// cap_mode:
//   0 = standard coordinatewise box hull
//   1 = cap receiver-hat/fan slots (j not in {1, 2, 3}, plus hats/fans) to <= 8 whenever ONE operand had <= 8
//   2 = cap ALL outer slots (j not in {1, 2, 3}, plus hats/fans) [lo, 9] -> [lo, 8] whenever lo <= 8 (keeps j in {1,2,3} exact hull!)
//   3 = cap ALL non-target slots (j != 2) and all hats/fans [lo, 9] -> [lo, 8] whenever lo <= 8
static Range merge_range(const Range& r1, const Range& r2, bool cap_if_mixed, bool force_cap_8) {
    int lo = std::min(r1.lo, r2.lo);
    int hi = std::max(r1.hi, r2.hi);
    if (force_cap_8) {
        if (lo <= 8 && hi == 9) hi = 8;
        return {lo, hi};
    }
    if (cap_if_mixed) {
        if (std::min(r1.hi, r2.hi) <= 8 && hi == 9) hi = 8;
    }
    return {lo, hi};
}

static Part join_parts_mode(const Part& a, const Part& b, int new_w, const std::string& tag, int cap_mode) {
    assert(a.n == b.n);
    Part j;
    j.tag = tag;
    j.n = a.n;
    j.weight = new_w;
    j.subs.resize(a.n);
    for (int k = 0; k < a.n; ++k) {
        bool is_outer = (k != 1 && k != 2 && k != 3);
        bool c_mix = (cap_mode == 1 && is_outer) || (cap_mode == 2 && (k == 1 || k == 3));
        bool c_force = (cap_mode == 2 && is_outer) || (cap_mode == 3 && k != 2);
        j.subs[k].sp = merge_range(a.subs[k].sp, b.subs[k].sp, c_mix, c_force);
        j.subs[k].hat = merge_range(a.subs[k].hat, b.subs[k].hat, cap_mode == 1, cap_mode >= 2);
        if (j.subs[k].sp.lo == j.subs[k].sp.hi && 6 <= j.subs[k].sp.lo && j.subs[k].sp.lo <= 8) {
            int nf = j.subs[k].sp.lo - 5;
            bool a_has = ((int)a.subs[k].fans.size() == nf);
            bool b_has = ((int)b.subs[k].fans.size() == nf);
            if (a_has || b_has) {
                j.subs[k].fans.resize(nf);
                for (int f = 0; f < nf; ++f) {
                    Range fa = a_has ? a.subs[k].fans[f] : Range{5, 9};
                    Range fb = b_has ? b.subs[k].fans[f] : Range{5, 9};
                    j.subs[k].fans[f] = merge_range(fa, fb, cap_mode == 1, cap_mode >= 2);
                }
            }
        }
    }
    canonicalize_fans(j);
    verify_part_valid(j);
    return j;
}

static bool boxes_disjoint(const Part& a, const Part& b) {
    if (a.n != b.n) return true;
    for (int k = 0; k < a.n; ++k) {
        if (std::max(a.subs[k].sp.lo, b.subs[k].sp.lo) > std::min(a.subs[k].sp.hi, b.subs[k].sp.hi)) return true;
        if (std::max(a.subs[k].hat.lo, b.subs[k].hat.lo) > std::min(a.subs[k].hat.hi, b.subs[k].hat.hi)) return true;
        if (!a.subs[k].fans.empty() && !b.subs[k].fans.empty() &&
            a.subs[k].fans.size() == b.subs[k].fans.size()) {
            for (size_t f = 0; f < a.subs[k].fans.size(); ++f) {
                if (std::max(a.subs[k].fans[f].lo, b.subs[k].fans[f].lo) >
                    std::min(a.subs[k].fans[f].hi, b.subs[k].fans[f].hi)) return true;
            }
        }
    }
    return false;
}

struct Slot { int kind, val; };

struct Config {
    int id;
    std::string name, source, kind, tier;
    int rim_pinned, ring, m;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<std::set<int>> ring_set;
    std::vector<int> order;
    std::map<int, int> dm;
};

static void compute_search_order(Config& c) {
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    int best0 = 0;
    for (int u = 1; u < c.m; ++u) {
        if (std::make_pair(c.deg[u], (int)c.int_adj[u].size()) >
            std::make_pair(c.deg[best0], (int)c.int_adj[best0].size())) best0 = u;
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

struct Window {
    int d;
    std::vector<int> link;
    std::vector<int> rot_u;
    std::vector<std::vector<int>> rot_w;
    std::vector<std::vector<int>> seg;
    std::unordered_map<int, int> r2prev, r2next;

    Window(int d_, const std::vector<int>& link_) : d(d_), link(link_), rot_w(d_), seg(d_) {
        for (int i = 0; i < d; ++i) rot_u.push_back(1 + i);
        std::vector<int> R2;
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
        int n = (int)R2.size();
        for (int t = 0; t < n; ++t) {
            r2prev[R2[t]] = R2[(t + n - 1) % n];
            r2next[R2[t]] = R2[(t + 1) % n];
        }
    }

    std::pair<int, int> deg_info(int v) const {
        if (v == -1) return {2, 0};
        if (v == 0) return {0, std::min(d, 9)};
        if (v >= 1 && v <= d) return {0, link[v - 1]};
        if (v >= 1 + d && v <= 2 * d) return {1, 100 + (v - 1 - d)};
        int q = v - 1 - 2 * d;
        int i = q / 3, j = (q % 3) + 1;
        assert(!(link[i] >= 9 && j == 2));
        return {1, 200 + 3 * i + (j - 1)};
    }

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
        if (x >= 1 + d && x <= 2 * d) {
            int i = x - 1 - d;
            int w1 = 1 + ((i + 1) % d), w0 = 1 + i;
            if (y == w1) return w0;
            if (y == w0) return prev;
            if (y == prev) return -1;
            if (y == nxt) return w1;
            return -1;
        }
        int q = x - 1 - 2 * d;
        int wi = 1 + (q / 3);
        if (y == wi) return prev;
        if (y == prev) return -1;
        if (y == nxt) return wi;
        return -1;
    }
};

struct Cond {
    int var_code, lo, hi;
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
                open_flag = true;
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

static bool any_minus_term_fits(const Window& W, const std::vector<Part>& rem_parts) {
    if (W.d < 5 || W.d > 8) return false;
    for (const auto& p : rem_parts) {
        if (p.n == W.d && p.weight > 0) {
            for (int a = 0; a < W.d; ++a) {
                Inst inst;
                if (fit_part(W, 0, p, a, inst)) return true;
            }
        }
    }
    return false;
}

static bool any_plus_term_fits(const Window& W, const std::vector<Part>& add_parts) {
    if (add_parts.empty()) return false;
    int dec_u = std::min(W.d, 9);
    bool any_pos_for_u = false;
    for (const auto& p : add_parts) {
        if (p.weight > 0 && p.subs[2].sp.contains(dec_u)) { any_pos_for_u = true; break; }
    }
    if (!any_pos_for_u) return false;
    for (int i = 0; i < W.d; ++i) {
        int L = W.link[i];
        if (L > 8) continue;
        for (const auto& p : add_parts) {
            if (p.n == L && p.weight > 0 && p.subs[2].sp.contains(dec_u)) {
                Inst inst;
                if (fit_part(W, 1 + i, p, L - 2, inst)) return true;
            }
        }
    }
    return false;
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
                    if (p.weight > 0) { inst.weight = p.weight; minus_terms.push_back(std::move(inst)); }
                    else { inst.weight = -p.weight; plus_terms.push_back(std::move(inst)); }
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
                if (p.weight > 0) { inst.weight = p.weight; plus_terms.push_back(std::move(inst)); }
                else if (!inst.open) { inst.weight = -p.weight; minus_terms.push_back(std::move(inst)); }
            }
        }
    }
}

static bool check_rot_ok(int d, const std::vector<int>& link, const Config& cfg,
                         const std::vector<int>& phi) {
    std::vector<int> Z;
    std::unordered_map<int, int> pos_in_Z;
    for (int i = 0; i < d; ++i) {
        int L = link[i];
        if (L == 9) {
            int p1 = 1 + 2 * d + 3 * i + 0, qL = 1000 + 2 * i, qR = 1000 + 2 * i + 1;
            int p3 = 1 + 2 * d + 3 * i + 2, si = 1 + d + i;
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
    auto uf_union = [&](int a, int b) {
        a = uf_find(uf_find, a); b = uf_find(uf_find, b);
        if (a != b) uf[b] = a;
    };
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
        int h = phi[a], g = cfg.deg[a];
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
            int i = h - 1 - d, t = pos_in_Z.at(h);
            r.push_back(Z[(t + 1) % M]);
            r.push_back(1 + ((i + 1) % d));
            r.push_back(1 + i);
            r.push_back(Z[(t + M - 1) % M]);
            if (g == 5) r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            else {
                r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
                for (int k = 0; k < g - 6; ++k) r.push_back(next_fresh++);
                r.push_back(2000 + uf_find(uf_find, t));
            }
        } else {
            if (g < 5 || g > 8) return false;
            int q = h - 1 - 2 * d, i = q / 3, j = (q % 3) + 1;
            if (link[i] >= 9 && j == 2) return false;
            int t = pos_in_Z.at(h);
            r.push_back(Z[(t + 1) % M]);
            r.push_back(1 + i);
            r.push_back(Z[(t + M - 1) % M]);
            r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            for (int k = 0; k < g - 5; ++k) r.push_back(next_fresh++);
            r.push_back(2000 + uf_find(uf_find, t));
        }
        if ((int)r.size() != g) return false;
        std::set<int> uniq(r.begin(), r.end());
        if ((int)uniq.size() != g) return false;
    }
    for (int sg : {1, -1}) {
        std::vector<int> rho(cfg.ring, -1);
        auto dfs_rot = [&](auto& self, int step) -> bool {
            if (step == cfg.m) return true;
            int a = cfg.order[step], g = cfg.deg[a];
            const auto& rc = cfg.rot[a];
            const auto& rfa = rf[a];
            std::vector<int> cand_shifts;
            int first_i_pos = -1, first_i_nb = -1;
            for (int k = 0; k < g; ++k) if (rc[k].kind == 0) { first_i_pos = k; first_i_nb = rc[k].val; break; }
            if (first_i_pos != -1) {
                int target = phi[first_i_nb];
                for (int idx = 0; idx < g; ++idx)
                    if (rfa[idx] == target) cand_shifts.push_back(((idx - sg * first_i_pos) % g + g) % g);
            } else {
                for (int sh = 0; sh < g; ++sh) cand_shifts.push_back(sh);
            }
            for (int sh : cand_shifts) {
                bool ok = true;
                std::vector<std::pair<int, int>> added;
                for (int k = 0; k < g; ++k) {
                    int fv = rfa[((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) {
                        if (fv != phi[rc[k].val]) { ok = false; break; }
                    } else {
                        if (phi_set.count(fv)) { ok = false; break; }
                        int ri = rc[k].val;
                        if (rho[ri] == -1) { rho[ri] = fv; added.push_back({ri, -1}); }
                        else if (rho[ri] != fv) { ok = false; break; }
                    }
                }
                if (ok && self(self, step + 1)) return true;
                for (auto [ri, oldv] : added) rho[ri] = oldv;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) return true;
    }
    return false;
}

struct CompactEmb {
    int cfg_id;
    std::vector<std::pair<int, int>> req;
};

static std::vector<CompactEmb> compute_word_embs_subset(
    const Window& W, const std::vector<Config>& all_cfgs, const std::vector<int>& cfg_ids) {
    std::vector<int> hosts = {0};
    std::unordered_map<int, std::set<int>> host_degs;
    std::unordered_map<int, int> host_var;
    host_degs[0] = {W.d};
    for (int i = 0; i < W.d; ++i) {
        if (W.link[i] <= 8) { hosts.push_back(1 + i); host_degs[1 + i] = {W.link[i]}; }
        int sv = 1 + W.d + i, sc = 100 + i;
        hosts.push_back(sv); host_degs[sv] = {5, 6, 7, 8}; host_var[sv] = sc;
        int k = npriv(W.link[i]);
        for (int j = 1; j <= k; ++j) {
            if (W.link[i] >= 9 && j == 2) continue;
            int pv = 1 + 2 * W.d + 3 * i + (j - 1), pc = 200 + 3 * i + (j - 1);
            hosts.push_back(pv); host_degs[pv] = {5, 6, 7, 8}; host_var[pv] = pc;
        }
    }
    std::unordered_map<int, std::set<int>> adj_set;
    for (int h : hosts) adj_set[h] = {};
    auto add_e = [&](int a, int b) {
        if (a != b && host_degs.count(a) && host_degs.count(b)) {
            adj_set[a].insert(b); adj_set[b].insert(a);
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
    std::unordered_map<int, std::vector<int>> adj_vec;
    for (auto& [h, st] : adj_set) adj_vec[h] = std::vector<int>(st.begin(), st.end());
    std::map<int, int> hc;
    for (auto& [h, st] : host_degs) for (int x : st) hc[x]++;

    std::vector<CompactEmb> out;
    for (int cid : cfg_ids) {
        const auto& cfg = all_cfgs[cid];
        if (cfg.m > (int)hosts.size()) continue;
        bool deg_ok = true;
        for (auto [dg, cnt] : cfg.dm) if (hc[dg] < cnt) { deg_ok = false; break; }
        if (!deg_ok) continue;

        std::set<std::vector<std::pair<int, int>>> cfg_reqs;
        std::vector<int> phi(cfg.m, -1);
        std::set<int> used_h;
        auto rec = [&](auto& self, int k) -> void {
            if (k == cfg.m) {
                std::vector<std::pair<int, int>> req;
                for (int u = 0; u < cfg.m; ++u) {
                    auto it = host_var.find(phi[u]);
                    if (it != host_var.end()) req.push_back({it->second, cfg.deg[u]});
                }
                std::sort(req.begin(), req.end());
                if (cfg_reqs.count(req)) return;
                if (check_rot_ok(W.d, W.link, cfg, phi)) cfg_reqs.insert(std::move(req));
                return;
            }
            int x = cfg.order[k], anchor_nb = -1;
            for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                int y = cfg.order[prev_idx];
                if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y)) { anchor_nb = y; break; }
            }
            const std::vector<int>& cands = (anchor_nb == -1) ? hosts : adj_vec[phi[anchor_nb]];
            for (int t : cands) {
                if (used_h.count(t) || !host_degs[t].count(cfg.deg[x])) continue;
                bool ind_ok = true;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y) !=
                        (adj_set[t].count(phi[y]) > 0)) { ind_ok = false; break; }
                }
                if (!ind_ok) continue;
                phi[x] = t; used_h.insert(t);
                self(self, k + 1);
                used_h.erase(t); phi[x] = -1;
            }
        };
        rec(rec, 0);

        std::vector<std::vector<std::pair<int, int>>> craw(cfg_reqs.begin(), cfg_reqs.end());
        std::sort(craw.begin(), craw.end(), [](const auto& a, const auto& b) { return a.size() < b.size(); });
        std::vector<std::vector<std::pair<int, int>>> ckeep;
        for (auto& rq : craw) {
            bool sub = false;
            for (const auto& kr : ckeep) {
                if (std::includes(rq.begin(), rq.end(), kr.begin(), kr.end())) { sub = true; break; }
            }
            if (!sub) {
                ckeep.push_back(rq);
                out.push_back({cfg.id, std::move(rq)});
            }
        }
    }
    return out;
}

static std::tuple<int, int, int> site_key(int c) {
    if (c < 200) return {c - 100, 0, 0};
    return {(c - 200) / 3, 1, (c - 200) % 3};
}

static std::vector<std::vector<int>> classes_of(int v, const std::vector<Inst>& allc) {
    std::vector<std::pair<int, int>> ts;
    for (const auto& inst : allc) for (const auto& cd : inst.conds) if (cd.var_code == v) ts.push_back({cd.lo, cd.hi});
    auto pat = [&](int x) {
        std::vector<bool> p;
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
    long long P_num, Q_den;
    long long Phi[625];
    long long E_shift[5][5][5][5][5];
    long long emax_center[10], emax_all;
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
                if (dist[x] + wp > dist[y]) {
                    assert(iter < N);
                    dist[y] = dist[x] + wp;
                    changed = true;
                }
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
        kr.tail_d0 = (int)((6LL * scale_M * kr.Q_den + denom - 1) / denom);
        if (kr.tail_d0 < 9) kr.tail_d0 = 9;
    }
    return kr;
}

static bool is_dihedral_canon(const std::vector<int>& w) {
    int d = (int)w.size();
    for (int r = 0; r < d; ++r) {
        std::vector<int> rot(d), rev(d);
        for (int i = 0; i < d; ++i) {
            rot[i] = w[(i + r) % d];
            rev[i] = w[(r - i % d + d) % d];
        }
        if (rot < w || rev < w) return false;
    }
    return true;
}

static std::vector<std::vector<int>> gen_canon_links_small(int d) {
    std::vector<std::vector<int>> out;
    std::vector<int> cur(d, 5);
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) { if (is_dihedral_canon(cur)) out.push_back(cur); return; }
        for (int v = 5; v <= 9; ++v) {
            if (k > 0 && v < cur[0]) continue;
            cur[k] = v;
            self(self, k + 1);
        }
    };
    rec(rec, 0);
    return out;
}

static std::vector<std::vector<int>> gen_cplus_words_karp(int d, int scale_M, const KarpResult& kr) {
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
            if (!is_dihedral_canon(L)) return;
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

static std::string link_str(const std::vector<int>& link) {
    std::string s;
    for (int x : link) s.push_back(char('0' + x));
    return s;
}

static bool check_word_covered(
    const Window& W, int scale_M, const std::vector<Part>& parts,
    const std::vector<CompactEmb>& rsst_embs,
    const std::vector<CompactEmb>* ext_embs,
    const std::vector<bool>& active_mask) {

    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - W.d);
    int init_p = 0, init_m = 0;
    for (const auto& x : plus_t) init_p += x.weight;
    for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
    if (base + init_p - init_m <= 0) return true;

    std::vector<Inst> allc = plus_t;
    allc.insert(allc.end(), minus_t.begin(), minus_t.end());
    std::set<int> rel_set;
    for (const auto& I : allc) for (const auto& cd : I.conds) rel_set.insert(cd.var_code);
    std::vector<int> vars(rel_set.begin(), rel_set.end());
    std::sort(vars.begin(), vars.end(), [](int a, int b) { return site_key(a) < site_key(b); });
    int nv = (int)vars.size();
    std::unordered_map<int, int> vpos;
    for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

    std::vector<std::vector<std::vector<int>>> classes(nv);
    std::vector<std::vector<std::vector<int>>> killed_p(nv), sat_m(nv), killed_m(nv);
    for (int k = 0; k < nv; ++k) {
        classes[k] = classes_of(vars[k], allc);
        int nb = (int)classes[k].size();
        killed_p[k].resize(nb); sat_m[k].resize(nb); killed_m[k].resize(nb);
    }

    for (size_t t = 0; t < plus_t.size(); ++t) {
        for (const auto& cd : plus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (!(cd.lo <= rep && rep <= cd.hi)) killed_p[k][b].push_back((int)t);
            }
        }
    }
    std::vector<int> init_rem_m(minus_t.size());
    for (size_t t = 0; t < minus_t.size(); ++t) {
        init_rem_m[t] = (int)minus_t[t].conds.size();
        for (const auto& cd : minus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (cd.lo <= rep && rep <= cd.hi) sat_m[k][b].push_back((int)t);
                else killed_m[k][b].push_back((int)t);
            }
        }
    }

    std::vector<const CompactEmb*> valid_embs;
    auto add_from = [&](const std::vector<CompactEmb>& src) {
        for (const auto& ce : src) {
            if (!active_mask[ce.cfg_id]) continue;
            bool ok_v = true;
            for (auto [vc, dg] : ce.req) if (!vpos.count(vc)) { ok_v = false; break; }
            if (ok_v) valid_embs.push_back(&ce);
        }
    };
    add_from(rsst_embs);
    if (ext_embs) add_from(*ext_embs);

    int nr = (int)valid_embs.size();
    std::vector<int> init_rem_r(nr);
    std::vector<std::vector<std::vector<int>>> sat_r(nv), killed_r(nv);
    for (int k = 0; k < nv; ++k) {
        sat_r[k].resize(classes[k].size());
        killed_r[k].resize(classes[k].size());
    }
    for (int r = 0; r < nr; ++r) {
        init_rem_r[r] = (int)valid_embs[r]->req.size();
        if (init_rem_r[r] == 0) return true;
        for (auto [vc, dg] : valid_embs[r]->req) {
            int k = vpos.at(vc);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                const auto& S = classes[k][b];
                if (S.size() == 1 && S[0] == dg) sat_r[k][b].push_back(r);
                else killed_r[k][b].push_back(r);
            }
        }
    }

    std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0), rem_m = init_rem_m;
    std::vector<int> dead_r(nr, 0), rem_r = init_rem_r;
    bool all_ok = true;

    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        if (!all_ok) return;
        if (base + cur_p - cur_m <= 0) return;
        for (int r = 0; r < nr; ++r) {
            if (dead_r[r] == 0 && rem_r[r] == 0) return;
        }
        if (depth == nv) { all_ok = false; return; }
        int nb = (int)classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : killed_p[depth][b]) { if (dead_p[t] == 0) np -= plus_t[t].weight; dead_p[t]++; }
            for (int t : sat_m[depth][b]) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_t[t].weight; }
            for (int t : killed_m[depth][b]) dead_m[t]++;
            for (int r : sat_r[depth][b]) rem_r[r]--;
            for (int r : killed_r[depth][b]) dead_r[r]++;

            self(self, depth + 1, np, nm);

            for (int t : killed_p[depth][b]) dead_p[t]--;
            for (int t : sat_m[depth][b]) rem_m[t]++;
            for (int t : killed_m[depth][b]) dead_m[t]--;
            for (int r : sat_r[depth][b]) rem_r[r]++;
            for (int r : killed_r[depth][b]) dead_r[r]--;
            if (!all_ok) return;
        }
    };
    dfs(dfs, 0, init_p, init_m);
    return all_ok;
}

static bool collect_ext_clauses_on_word(
    const Window& W, int scale_M, const std::vector<Part>& parts,
    const std::vector<CompactEmb>& rsst_embs,
    const std::vector<CompactEmb>& ext_embs,
    const std::vector<bool>& base_mask,
    const std::vector<bool>& allowed_ext_mask,
    std::set<std::vector<int>>& out_clauses,
    int max_clauses_cap = 50000) {

    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - W.d);
    int init_p = 0, init_m = 0;
    for (const auto& x : plus_t) init_p += x.weight;
    for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
    if (base + init_p - init_m <= 0) return true;

    std::vector<Inst> allc = plus_t;
    allc.insert(allc.end(), minus_t.begin(), minus_t.end());
    std::set<int> rel_set;
    for (const auto& I : allc) for (const auto& cd : I.conds) rel_set.insert(cd.var_code);
    std::vector<int> vars(rel_set.begin(), rel_set.end());
    std::sort(vars.begin(), vars.end(), [](int a, int b) { return site_key(a) < site_key(b); });
    int nv = (int)vars.size();
    std::unordered_map<int, int> vpos;
    for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

    std::vector<std::vector<std::vector<int>>> classes(nv);
    std::vector<std::vector<std::vector<int>>> killed_p(nv), sat_m(nv), killed_m(nv);
    for (int k = 0; k < nv; ++k) {
        classes[k] = classes_of(vars[k], allc);
        int nb = (int)classes[k].size();
        killed_p[k].resize(nb); sat_m[k].resize(nb); killed_m[k].resize(nb);
    }

    for (size_t t = 0; t < plus_t.size(); ++t) {
        for (const auto& cd : plus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (!(cd.lo <= rep && rep <= cd.hi)) killed_p[k][b].push_back((int)t);
            }
        }
    }
    std::vector<int> init_rem_m(minus_t.size());
    for (size_t t = 0; t < minus_t.size(); ++t) {
        init_rem_m[t] = (int)minus_t[t].conds.size();
        for (const auto& cd : minus_t[t].conds) {
            int k = vpos.at(cd.var_code);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                int rep = classes[k][b][0];
                if (cd.lo <= rep && rep <= cd.hi) sat_m[k][b].push_back((int)t);
                else killed_m[k][b].push_back((int)t);
            }
        }
    }

    std::vector<const CompactEmb*> base_valid, ext_valid;
    for (const auto& ce : rsst_embs) {
        if (!base_mask[ce.cfg_id]) continue;
        bool ok_v = true;
        for (auto [vc, dg] : ce.req) if (!vpos.count(vc)) { ok_v = false; break; }
        if (ok_v) base_valid.push_back(&ce);
    }
    for (const auto& ce : ext_embs) {
        if (base_mask[ce.cfg_id]) {
            bool ok_v = true;
            for (auto [vc, dg] : ce.req) if (!vpos.count(vc)) { ok_v = false; break; }
            if (ok_v) base_valid.push_back(&ce);
        } else if (allowed_ext_mask[ce.cfg_id]) {
            bool ok_v = true;
            for (auto [vc, dg] : ce.req) if (!vpos.count(vc)) { ok_v = false; break; }
            if (ok_v) ext_valid.push_back(&ce);
        }
    }

    int nb_r = (int)base_valid.size();
    std::vector<int> init_rem_b(nb_r);
    std::vector<std::vector<std::vector<int>>> sat_b(nv), killed_b(nv);
    for (int k = 0; k < nv; ++k) {
        sat_b[k].resize(classes[k].size());
        killed_b[k].resize(classes[k].size());
    }
    for (int r = 0; r < nb_r; ++r) {
        init_rem_b[r] = (int)base_valid[r]->req.size();
        if (init_rem_b[r] == 0) return true;
        for (auto [vc, dg] : base_valid[r]->req) {
            int k = vpos.at(vc);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                const auto& S = classes[k][b];
                if (S.size() == 1 && S[0] == dg) sat_b[k][b].push_back(r);
                else killed_b[k][b].push_back(r);
            }
        }
    }

    int ne_r = (int)ext_valid.size();
    std::vector<int> root_ext_killers;
    std::vector<int> init_rem_e(ne_r);
    std::vector<std::vector<std::vector<int>>> sat_e(nv), killed_e(nv);
    for (int k = 0; k < nv; ++k) {
        sat_e[k].resize(classes[k].size());
        killed_e[k].resize(classes[k].size());
    }
    for (int r = 0; r < ne_r; ++r) {
        init_rem_e[r] = (int)ext_valid[r]->req.size();
        if (init_rem_e[r] == 0) root_ext_killers.push_back(ext_valid[r]->cfg_id);
        for (auto [vc, dg] : ext_valid[r]->req) {
            int k = vpos.at(vc);
            for (int b = 0; b < (int)classes[k].size(); ++b) {
                const auto& S = classes[k][b];
                if (S.size() == 1 && S[0] == dg) sat_e[k][b].push_back(r);
                else killed_e[k][b].push_back(r);
            }
        }
    }
    if (!root_ext_killers.empty()) {
        std::sort(root_ext_killers.begin(), root_ext_killers.end());
        root_ext_killers.erase(std::unique(root_ext_killers.begin(), root_ext_killers.end()), root_ext_killers.end());
    }

    std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0), rem_m = init_rem_m;
    std::vector<int> dead_b(nb_r, 0), rem_b = init_rem_b;
    std::vector<int> dead_e(ne_r, 0), rem_e = init_rem_e;
    bool feasible = true;

    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        if (!feasible) return;
        if (base + cur_p - cur_m <= 0) return;
        for (int r = 0; r < nb_r; ++r) {
            if (dead_b[r] == 0 && rem_b[r] == 0) return;
        }
        if (depth == nv) {
            std::vector<int> cids = root_ext_killers;
            for (int r = 0; r < ne_r; ++r) {
                if (dead_e[r] == 0 && rem_e[r] == 0) cids.push_back(ext_valid[r]->cfg_id);
            }
            if (cids.empty()) { feasible = false; return; }
            std::sort(cids.begin(), cids.end());
            cids.erase(std::unique(cids.begin(), cids.end()), cids.end());
            out_clauses.insert(std::move(cids));
            if ((int)out_clauses.size() > max_clauses_cap) feasible = false;
            return;
        }
        int nb = (int)classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : killed_p[depth][b]) { if (dead_p[t] == 0) np -= plus_t[t].weight; dead_p[t]++; }
            for (int t : sat_m[depth][b]) { rem_m[t]--; if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_t[t].weight; }
            for (int t : killed_m[depth][b]) dead_m[t]++;
            for (int r : sat_b[depth][b]) rem_b[r]--;
            for (int r : killed_b[depth][b]) dead_b[r]++;
            for (int r : sat_e[depth][b]) rem_e[r]--;
            for (int r : killed_e[depth][b]) dead_e[r]++;

            self(self, depth + 1, np, nm);

            for (int t : killed_p[depth][b]) dead_p[t]--;
            for (int t : sat_m[depth][b]) rem_m[t]++;
            for (int t : killed_m[depth][b]) dead_m[t]--;
            for (int r : sat_b[depth][b]) rem_b[r]++;
            for (int r : killed_b[depth][b]) dead_b[r]--;
            for (int r : sat_e[depth][b]) rem_e[r]++;
            for (int r : killed_e[depth][b]) dead_e[r]--;
            if (!feasible) return;
        }
    };
    dfs(dfs, 0, init_p, init_m);
    return feasible;
}

static std::vector<int> solve_hitting_set_greedy(const std::set<std::vector<int>>& clauses_set) {
    if (clauses_set.empty()) return {};
    std::vector<std::vector<int>> clauses(clauses_set.begin(), clauses_set.end());
    std::sort(clauses.begin(), clauses.end(), [](const auto& a, const auto& b) {
        return a.size() < b.size();
    });
    std::vector<std::vector<int>> min_clauses;
    for (const auto& cl : clauses) {
        bool sup = false;
        for (const auto& mc : min_clauses) {
            if (mc.size() <= cl.size() && std::includes(cl.begin(), cl.end(), mc.begin(), mc.end())) {
                sup = true;
                break;
            }
        }
        if (!sup) min_clauses.push_back(cl);
    }

    int nc = (int)min_clauses.size();
    std::vector<bool> cov(nc, false);
    std::unordered_map<int, std::vector<int>> cid_to_cl;
    for (int i = 0; i < nc; ++i) {
        for (int cid : min_clauses[i]) cid_to_cl[cid].push_back(i);
    }

    std::set<int> chosen_set;
    int rem = nc;
    for (int i = 0; i < nc; ++i) {
        if (!cov[i] && min_clauses[i].size() == 1) {
            int u = min_clauses[i][0];
            chosen_set.insert(u);
            for (int j : cid_to_cl[u]) if (!cov[j]) { cov[j] = true; rem--; }
        }
    }
    while (rem > 0) {
        int best_cid = -1, best_gain = -1;
        for (const auto& [cid, lst] : cid_to_cl) {
            if (chosen_set.count(cid)) continue;
            int gain = 0;
            for (int j : lst) if (!cov[j]) gain++;
            if (gain > best_gain || (gain == best_gain && (best_cid == -1 || cid < best_cid))) {
                best_gain = gain;
                best_cid = cid;
            }
        }
        assert(best_cid != -1 && best_gain > 0);
        chosen_set.insert(best_cid);
        for (int j : cid_to_cl[best_cid]) if (!cov[j]) { cov[j] = true; rem--; }
    }

    std::vector<int> chosen(chosen_set.begin(), chosen_set.end());
    std::vector<int> hit_cnt(nc, 0);
    for (int cid : chosen) for (int j : cid_to_cl[cid]) hit_cnt[j]++;
    std::vector<int> final_chosen;
    for (int i = (int)chosen.size() - 1; i >= 0; --i) {
        int cid = chosen[i];
        bool needed = false;
        for (int j : cid_to_cl[cid]) if (hit_cnt[j] <= 1) { needed = true; break; }
        if (!needed) {
            for (int j : cid_to_cl[cid]) hit_cnt[j]--;
        } else {
            final_chosen.push_back(cid);
        }
    }
    std::sort(final_chosen.begin(), final_chosen.end());
    return final_chosen;
}

static void save_rules_file(const std::string& path, int scale_M, const std::vector<Part>& parts) {
    std::ofstream fr(path);
    fr << "SCALE " << scale_M << "\n";
    fr << "PARTS " << parts.size() << "\n";
    for (const auto& p : parts) {
        fr << p.tag << " " << p.n << " " << p.weight;
        for (const auto& sb : p.subs) {
            fr << " " << sb.sp.lo << " " << sb.sp.hi << " " << sb.hat.lo << " " << sb.hat.hi << " " << sb.fans.size();
            for (const auto& fn : sb.fans) fr << " " << fn.lo << " " << fn.hi;
        }
        fr << "\n";
    }
}

static void save_active_file(const std::string& path, const std::vector<bool>& mask) {
    std::ofstream fa(path);
    for (size_t i = 0; i < mask.size(); ++i) if (mask[i]) fa << i << "\n";
}

int main(int argc, char** argv) {
    std::string pool_path = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt";
    std::string rules_path = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt";
    std::string rsst_cache_path = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/word_embs_cache_v1.bin";
    std::string ext_ids_path = "";
    std::string ext_cache_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules/work/sw_ext_embs_cache.bin";
    std::string out_dir = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/compact_rules/work";
    int n_threads = 4;
    int max_ext_budget = 3500;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (arg == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (arg == "--rsst-cache" && i + 1 < argc) rsst_cache_path = argv[++i];
        else if (arg == "--ext-ids" && i + 1 < argc) ext_ids_path = argv[++i];
        else if (arg == "--ext-cache" && i + 1 < argc) ext_cache_path = argv[++i];
        else if (arg == "--out-dir" && i + 1 < argc) out_dir = argv[++i];
        else if (arg == "--threads" && i + 1 < argc) n_threads = std::max(1, std::stoi(argv[++i]));
        else if (arg == "--max-ext" && i + 1 < argc) max_ext_budget = std::stoi(argv[++i]);
    }

    auto t0_all = std::chrono::steady_clock::now();

    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool_path");
    std::string hdr;
    int pool_M = 10, pool_nparts = 0;
    fpool >> hdr >> pool_M >> hdr >> pool_nparts;
    for (int i = 0; i < pool_nparts; ++i) {
        std::string tg; int n, w;
        fpool >> tg >> n >> w;
        for (int j = 0; j < n; ++j) {
            int a, b, c, d, nf;
            fpool >> a >> b >> c >> d >> nf;
            for (int f = 0; f < nf; ++f) { int x, y; fpool >> x >> y; }
        }
    }
    int ncfgs_all = 0;
    fpool >> hdr >> ncfgs_all;
    std::vector<Config> all_cfgs(ncfgs_all);
    std::vector<int> rsst_ids;
    for (int i = 0; i < ncfgs_all; ++i) {
        Config c;
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m); c.ring_set.resize(c.m);
        for (int u = 0; u < c.m; ++u) {
            int g = 0; fpool >> g; c.deg[u] = g; c.dm[g]++; c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        compute_search_order(c);
        all_cfgs[i] = std::move(c);
        if (i < 633) rsst_ids.push_back(i);
    }

    std::vector<bool> allowed_ext_mask(ncfgs_all, false);
    std::vector<int> ext_ids;
    if (!ext_ids_path.empty()) {
        std::ifstream fe(ext_ids_path);
        assert(fe && "Cannot open ext_ids_path");
        int cid = -1;
        while (fe >> cid) {
            if (cid >= 633 && cid < ncfgs_all && !allowed_ext_mask[cid]) {
                allowed_ext_mask[cid] = true;
                ext_ids.push_back(cid);
            }
        }
    } else {
        for (int cid = 633; cid < ncfgs_all; ++cid) {
            if (all_cfgs[cid].kind == "D") {
                allowed_ext_mask[cid] = true;
                ext_ids.push_back(cid);
            }
        }
    }
    std::sort(ext_ids.begin(), ext_ids.end());

    std::ifstream frules(rules_path);
    assert(frules && "Cannot open rules_path");
    int scale_M = 60, nparts = 0;
    frules >> hdr >> scale_M >> hdr >> nparts;
    std::vector<Part> parts(nparts);
    for (int i = 0; i < nparts; ++i) {
        frules >> parts[i].tag >> parts[i].n >> parts[i].weight;
        parts[i].subs.resize(parts[i].n);
        for (int j = 0; j < parts[i].n; ++j) {
            int nf = 0;
            frules >> parts[i].subs[j].sp.lo >> parts[i].subs[j].sp.hi
                   >> parts[i].subs[j].hat.lo >> parts[i].subs[j].hat.hi >> nf;
            parts[i].subs[j].fans.resize(nf);
            for (int f = 0; f < nf; ++f) {
                frules >> parts[i].subs[j].fans[f].lo >> parts[i].subs[j].fans[f].hi;
            }
        }
        canonicalize_fans(parts[i]);
        verify_part_valid(parts[i]);
    }

    std::cout << "[INIT] Pool=" << ncfgs_all << " cfgs | Allowed Pure-D ext=" << ext_ids.size()
              << " | Start SCALE=" << scale_M << " PARTS=" << parts.size() << std::endl;

    // Pre-allocate word_cache with large capacity so vector never reallocates during parallel reads!
    struct WordEntry {
        int d;
        std::vector<int> link;
        Window W;
        std::vector<CompactEmb> rsst_embs;
        std::vector<CompactEmb> ext_embs;
        std::atomic<bool> has_ext{false};
        std::mutex w_mtx;
        WordEntry(int d_, const std::vector<int>& l_) : d(d_), link(l_), W(d_, l_) {}
        WordEntry(WordEntry&& o) noexcept
            : d(o.d), link(std::move(o.link)), W(std::move(o.W)),
              rsst_embs(std::move(o.rsst_embs)), ext_embs(std::move(o.ext_embs)),
              has_ext(o.has_ext.load()) {}
    };

    std::unordered_map<std::string, int> word_idx_by_key;
    std::vector<WordEntry> word_cache;
    word_cache.reserve(120000);

    {
        auto tp0 = std::chrono::steady_clock::now();
        std::ifstream fbin(rsst_cache_path, std::ios::binary);
        if (fbin) {
            uint32_t magic = 0, n_entries = 0;
            fbin.read(reinterpret_cast<char*>(&magic), sizeof(magic));
            fbin.read(reinterpret_cast<char*>(&n_entries), sizeof(n_entries));
            if (magic == 0x524F5431U && n_entries > 0) {
                for (uint32_t wi = 0; wi < n_entries; ++wi) {
                    int32_t d_in = 0;
                    fbin.read(reinterpret_cast<char*>(&d_in), sizeof(d_in));
                    std::vector<int> lk(d_in);
                    for (int k = 0; k < d_in; ++k) {
                        int32_t lv = 0;
                        fbin.read(reinterpret_cast<char*>(&lv), sizeof(lv));
                        lk[k] = lv;
                    }
                    int widx = (int)word_cache.size();
                    std::string key = std::to_string(d_in) + ":" + link_str(lk);
                    word_idx_by_key[key] = widx;
                    word_cache.emplace_back(d_in, lk);
                    uint32_t n_embs = 0;
                    fbin.read(reinterpret_cast<char*>(&n_embs), sizeof(n_embs));
                    word_cache[widx].rsst_embs.resize(n_embs);
                    for (uint32_t ei = 0; ei < n_embs; ++ei) {
                        int32_t cid_in = 0;
                        uint16_t n_req = 0;
                        fbin.read(reinterpret_cast<char*>(&cid_in), sizeof(cid_in));
                        fbin.read(reinterpret_cast<char*>(&n_req), sizeof(n_req));
                        auto& ce = word_cache[widx].rsst_embs[ei];
                        ce.cfg_id = cid_in;
                        ce.req.resize(n_req);
                        for (uint16_t ri = 0; ri < n_req; ++ri) {
                            int16_t vc_in = 0, dg_in = 0;
                            fbin.read(reinterpret_cast<char*>(&vc_in), sizeof(vc_in));
                            fbin.read(reinterpret_cast<char*>(&dg_in), sizeof(dg_in));
                            ce.req[ri] = {vc_in, dg_in};
                        }
                    }
                }
            }
        }
        double sp = std::chrono::duration<double>(std::chrono::steady_clock::now() - tp0).count();
        std::cout << "[CACHE] Loaded RSST_633 RotOcc on " << word_cache.size()
                  << " words in " << std::fixed << std::setprecision(2) << sp << "s." << std::endl;
    }

    auto load_ext_cache = [&]() {
        std::ifstream fbin(ext_cache_path, std::ios::binary);
        if (!fbin) return;
        uint32_t magic = 0, pool_sz = 0, ext_cnt = 0, n_w = 0;
        fbin.read(reinterpret_cast<char*>(&magic), sizeof(magic));
        fbin.read(reinterpret_cast<char*>(&pool_sz), sizeof(pool_sz));
        fbin.read(reinterpret_cast<char*>(&ext_cnt), sizeof(ext_cnt));
        fbin.read(reinterpret_cast<char*>(&n_w), sizeof(n_w));
        if (magic != 0x53574558U || pool_sz != (uint32_t)ncfgs_all || ext_cnt != (uint32_t)ext_ids.size()) return;
        int loaded_w = 0;
        for (uint32_t i = 0; i < n_w; ++i) {
            int32_t d_in = 0;
            fbin.read(reinterpret_cast<char*>(&d_in), sizeof(d_in));
            std::vector<int> lk(d_in);
            for (int k = 0; k < d_in; ++k) {
                int32_t lv = 0;
                fbin.read(reinterpret_cast<char*>(&lv), sizeof(lv));
                lk[k] = lv;
            }
            std::string key = std::to_string(d_in) + ":" + link_str(lk);
            auto it = word_idx_by_key.find(key);
            int widx = -1;
            if (it == word_idx_by_key.end()) {
                widx = (int)word_cache.size();
                word_idx_by_key[key] = widx;
                word_cache.emplace_back(d_in, lk);
                word_cache[widx].rsst_embs = compute_word_embs_subset(word_cache[widx].W, all_cfgs, rsst_ids);
            } else {
                widx = it->second;
            }
            uint32_t n_embs = 0;
            fbin.read(reinterpret_cast<char*>(&n_embs), sizeof(n_embs));
            word_cache[widx].ext_embs.resize(n_embs);
            for (uint32_t ei = 0; ei < n_embs; ++ei) {
                int32_t cid_in = 0;
                uint16_t n_req = 0;
                fbin.read(reinterpret_cast<char*>(&cid_in), sizeof(cid_in));
                fbin.read(reinterpret_cast<char*>(&n_req), sizeof(n_req));
                auto& ce = word_cache[widx].ext_embs[ei];
                ce.cfg_id = cid_in;
                ce.req.resize(n_req);
                for (uint16_t ri = 0; ri < n_req; ++ri) {
                    int16_t vc_in = 0, dg_in = 0;
                    fbin.read(reinterpret_cast<char*>(&vc_in), sizeof(vc_in));
                    fbin.read(reinterpret_cast<char*>(&dg_in), sizeof(dg_in));
                    ce.req[ri] = {vc_in, dg_in};
                }
            }
            word_cache[widx].has_ext.store(true);
            loaded_w++;
        }
        std::cout << "[EXT-CACHE] Loaded precomputed Pure-D RotOcc on " << loaded_w << " words." << std::endl;
    };

    auto save_ext_cache = [&]() {
        std::ofstream fbin(ext_cache_path, std::ios::binary);
        if (!fbin) return;
        uint32_t n_w = 0;
        for (const auto& we : word_cache) if (we.has_ext.load()) n_w++;
        uint32_t magic = 0x53574558U, pool_sz = (uint32_t)ncfgs_all, ext_cnt = (uint32_t)ext_ids.size();
        fbin.write(reinterpret_cast<const char*>(&magic), sizeof(magic));
        fbin.write(reinterpret_cast<const char*>(&pool_sz), sizeof(pool_sz));
        fbin.write(reinterpret_cast<const char*>(&ext_cnt), sizeof(ext_cnt));
        fbin.write(reinterpret_cast<const char*>(&n_w), sizeof(n_w));
        for (const auto& we : word_cache) {
            if (!we.has_ext.load()) continue;
            int32_t d_out = we.d;
            fbin.write(reinterpret_cast<const char*>(&d_out), sizeof(d_out));
            for (int lv : we.link) {
                int32_t lv_out = lv;
                fbin.write(reinterpret_cast<const char*>(&lv_out), sizeof(lv_out));
            }
            uint32_t n_embs = (uint32_t)we.ext_embs.size();
            fbin.write(reinterpret_cast<const char*>(&n_embs), sizeof(n_embs));
            for (const auto& ce : we.ext_embs) {
                int32_t cid_out = ce.cfg_id;
                uint16_t n_req = (uint16_t)ce.req.size();
                fbin.write(reinterpret_cast<const char*>(&cid_out), sizeof(cid_out));
                fbin.write(reinterpret_cast<const char*>(&n_req), sizeof(n_req));
                for (auto [vc, dg] : ce.req) {
                    int16_t vc_out = (int16_t)vc, dg_out = (int16_t)dg;
                    fbin.write(reinterpret_cast<const char*>(&vc_out), sizeof(vc_out));
                    fbin.write(reinterpret_cast<const char*>(&dg_out), sizeof(dg_out));
                }
            }
        }
    };

    load_ext_cache();

    auto ensure_rsst_words = [&](const std::vector<std::pair<int, std::vector<int>>>& req_words) {
        std::vector<int> to_compute;
        for (const auto& [d, lk] : req_words) {
            std::string key = std::to_string(d) + ":" + link_str(lk);
            if (!word_idx_by_key.count(key)) {
                assert(word_cache.size() + 1 < word_cache.capacity());
                int widx = (int)word_cache.size();
                word_idx_by_key[key] = widx;
                word_cache.emplace_back(d, lk);
                to_compute.push_back(widx);
            }
        }
        if (to_compute.empty()) return;
        std::atomic<size_t> next_i{0};
        auto worker = [&]() {
            while (true) {
                size_t ii = next_i.fetch_add(1);
                if (ii >= to_compute.size()) break;
                int widx = to_compute[ii];
                word_cache[widx].rsst_embs = compute_word_embs_subset(word_cache[widx].W, all_cfgs, rsst_ids);
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < std::min<int>(n_threads, to_compute.size()); ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
    };

    // Index small words by center degree d = 5..8!
    std::vector<int> small_word_indices;
    std::vector<int> small_by_d[9];
    {
        std::vector<std::pair<int, std::vector<int>>> sw;
        for (int d = 5; d <= 8; ++d) {
            for (auto& lk : gen_canon_links_small(d)) sw.push_back({d, std::move(lk)});
        }
        ensure_rsst_words(sw);
        for (const auto& [d, lk] : sw) {
            int widx = word_idx_by_key.at(std::to_string(d) + ":" + link_str(lk));
            small_word_indices.push_back(widx);
            small_by_d[d].push_back(widx);
        }
    }

    std::vector<bool> rsst_only_mask(ncfgs_all, false);
    for (int i = 0; i < 633; ++i) rsst_only_mask[i] = true;

    std::mutex add_d9_mtx;

    // Lock-free reader on existing words; per-word mutex ONLY on first ext_embs computation!
    auto check_or_collect_word = [&](int widx, const std::vector<Part>& tab, std::set<std::vector<int>>& clauses) -> bool {
        auto& we = word_cache[widx];
        if (check_word_covered(we.W, scale_M, tab, we.rsst_embs, nullptr, rsst_only_mask)) {
            return true;
        }
        if (!we.has_ext.load(std::memory_order_acquire)) {
            std::lock_guard<std::mutex> wlk(we.w_mtx);
            if (!we.has_ext.load(std::memory_order_relaxed)) {
                we.ext_embs = compute_word_embs_subset(we.W, all_cfgs, ext_ids);
                we.has_ext.store(true, std::memory_order_release);
            }
        }
        return collect_ext_clauses_on_word(we.W, scale_M, tab, we.rsst_embs, we.ext_embs,
                                           rsst_only_mask, allowed_ext_mask, clauses);
    };

    struct EvalOutcome {
        bool feasible = false;
        int tail_fwd = 999, tail_mir = 999;
        std::vector<int> ext_needed;
        std::set<std::vector<int>> clauses;
        std::vector<int> viol_f, viol_m;
    };

    // Full unfiltered evaluator (used once per step to get exact baseline viol_f/viol_m & verify winning step!)
    auto evaluate_full = [&](const std::vector<Part>& cand) -> EvalOutcome {
        EvalOutcome eo;
        KarpResult kr_f = solve_karp_potential(scale_M, cand);
        if (kr_f.tail_d0 > 17) return eo;
        std::vector<Part> cand_m = make_mirror_table(cand);
        KarpResult kr_m = solve_karp_potential(scale_M, cand_m);
        if (kr_m.tail_d0 > 17) return eo;
        eo.tail_fwd = kr_f.tail_d0;
        eo.tail_mir = kr_m.tail_d0;

        std::vector<std::pair<int, std::vector<int>>> req_f, req_m;
        for (int d = 9; d <= 17; ++d) {
            for (auto& lk : gen_cplus_words_karp(d, scale_M, kr_f)) req_f.push_back({d, std::move(lk)});
            for (auto& lk : gen_cplus_words_karp(d, scale_M, kr_m)) req_m.push_back({d, std::move(lk)});
        }
        ensure_rsst_words(req_f);
        ensure_rsst_words(req_m);

        std::vector<int> words_f = small_word_indices, words_m = small_word_indices;
        for (const auto& [d, l] : req_f) words_f.push_back(word_idx_by_key.at(std::to_string(d) + ":" + link_str(l)));
        for (const auto& [d, l] : req_m) words_m.push_back(word_idx_by_key.at(std::to_string(d) + ":" + link_str(l)));

        auto par_find_viol = [&](const std::vector<Part>& tab, const std::vector<int>& wlist) {
            std::vector<int> viol;
            std::mutex vmtx;
            std::atomic<size_t> nxt{0};
            auto wfn = [&]() {
                while (true) {
                    size_t ii = nxt.fetch_add(1);
                    if (ii >= wlist.size()) break;
                    int widx = wlist[ii];
                    if (!check_word_covered(word_cache[widx].W, scale_M, tab,
                                            word_cache[widx].rsst_embs, nullptr, rsst_only_mask)) {
                        std::lock_guard<std::mutex> lk(vmtx);
                        viol.push_back(widx);
                    }
                }
            };
            std::vector<std::thread> ths;
            for (int t = 0; t < n_threads; ++t) ths.emplace_back(wfn);
            for (auto& th : ths) th.join();
            std::sort(viol.begin(), viol.end());
            return viol;
        };

        eo.viol_f = par_find_viol(cand, words_f);
        eo.viol_m = par_find_viol(cand_m, words_m);

        for (int widx : eo.viol_f) {
            if (!check_or_collect_word(widx, cand, eo.clauses)) return eo;
        }
        for (int widx : eo.viol_m) {
            if (!check_or_collect_word(widx, cand_m, eo.clauses)) return eo;
        }
        eo.ext_needed = solve_hitting_set_greedy(eo.clauses);
        eo.feasible = true;
        return eo;
    };

    // Ultra-fast incremental delta evaluator!
    // Checks ONLY:
    //   1. Sender words (d == p.n where p in rem_parts fits) FIRST (< 0.05ms early abort!)
    //   2. Existing violated words (cur_viol_f / cur_viol_m)
    //   3. Receiver words where any_plus_term_fits(W, add_parts) holds
    //   4. Karp potential + d >= 9 c+-positive words ONLY if (1)-(3) all succeeded!
    auto evaluate_delta = [&](const std::vector<Part>& cand,
                              const std::vector<Part>& rem_f,
                              const std::vector<Part>& add_f,
                              const std::vector<int>& cur_viol_f,
                              const std::vector<int>& cur_viol_m,
                              int abort_ext_cap) -> EvalOutcome {
        EvalOutcome eo;
        std::vector<Part> cand_m = make_mirror_table(cand);
        std::vector<Part> rem_m = make_mirror_table(rem_f);
        std::vector<Part> add_m = make_mirror_table(add_f);

        auto check_side_small = [&](const std::vector<Part>& tab,
                                    const std::vector<Part>& r_pts,
                                    const std::vector<Part>& a_pts,
                                    const std::vector<int>& base_viol) -> bool {
            // 1. Sender check FIRST (90%+ of infeasible moves abort right here in microseconds!)
            std::set<int> checked;
            std::set<int> rem_degs;
            for (const auto& p : r_pts) rem_degs.insert(p.n);
            for (int d : rem_degs) {
                for (int widx : small_by_d[d]) {
                    if (any_minus_term_fits(word_cache[widx].W, r_pts)) {
                        checked.insert(widx);
                        if (!check_or_collect_word(widx, tab, eo.clauses)) return false;
                    }
                }
            }
            // 2. Existing RSST-violated words
            for (int widx : base_viol) {
                if (word_cache[widx].d <= 8) {
                    if (checked.insert(widx).second) {
                        if (!check_or_collect_word(widx, tab, eo.clauses)) return false;
                    }
                }
            }
            // 3. Receiver words where added parts fit as plus_terms
            if (!a_pts.empty()) {
                for (int widx : small_word_indices) {
                    if (checked.count(widx)) continue;
                    if (any_plus_term_fits(word_cache[widx].W, a_pts)) {
                        if (!check_or_collect_word(widx, tab, eo.clauses)) return false;
                    }
                }
            }
            return true;
        };

        if (!check_side_small(cand, rem_f, add_f, cur_viol_f)) return eo;
        if (!check_side_small(cand_m, rem_m, add_m, cur_viol_m)) return eo;

        // Quick greedy bound check before Karp!
        if ((int)solve_hitting_set_greedy(eo.clauses).size() > abort_ext_cap) return eo;

        // 4. Karp potential + d = 9..17 check!
        KarpResult kr_f = solve_karp_potential(scale_M, cand);
        if (kr_f.tail_d0 > 17) return eo;
        KarpResult kr_m = solve_karp_potential(scale_M, cand_m);
        if (kr_m.tail_d0 > 17) return eo;
        eo.tail_fwd = kr_f.tail_d0;
        eo.tail_mir = kr_m.tail_d0;

        auto check_d9 = [&](const std::vector<Part>& tab, const std::vector<Part>& a_pts,
                            const std::vector<int>& base_viol, const KarpResult& kr) -> bool {
            std::set<int> checked_d9;
            for (int widx : base_viol) {
                if (word_cache[widx].d >= 9) {
                    checked_d9.insert(widx);
                    if (!check_or_collect_word(widx, tab, eo.clauses)) return false;
                }
            }
            bool any_sends_9 = false;
            for (const auto& p : a_pts) if (p.weight > 0 && p.subs[2].sp.contains(9)) { any_sends_9 = true; break; }
            if (!any_sends_9) return true;

            for (int d = 9; d <= 17; ++d) {
                for (const auto& lk : gen_cplus_words_karp(d, scale_M, kr)) {
                    // Quick spoke-degree prefilter before constructing Window!
                    bool can_fit = false;
                    for (int lv : lk) {
                        if (lv <= 8) {
                            for (const auto& p : a_pts) {
                                if (p.n == lv && p.weight > 0 && p.subs[2].sp.contains(9)) { can_fit = true; break; }
                            }
                            if (can_fit) break;
                        }
                    }
                    if (!can_fit) continue;
                    Window w_tmp(d, lk);
                    if (!any_plus_term_fits(w_tmp, a_pts)) continue;

                    std::string key = std::to_string(d) + ":" + link_str(lk);
                    int widx = -1;
                    {
                        std::lock_guard<std::mutex> dlk(add_d9_mtx);
                        auto it = word_idx_by_key.find(key);
                        if (it == word_idx_by_key.end()) {
                            assert(word_cache.size() + 1 < word_cache.capacity());
                            widx = (int)word_cache.size();
                            word_idx_by_key[key] = widx;
                            word_cache.emplace_back(d, lk);
                            word_cache[widx].rsst_embs = compute_word_embs_subset(word_cache[widx].W, all_cfgs, rsst_ids);
                        } else {
                            widx = it->second;
                        }
                    }
                    if (checked_d9.count(widx)) continue;
                    if (!check_or_collect_word(widx, tab, eo.clauses)) return false;
                }
            }
            return true;
        };

        if (!check_d9(cand, add_f, cur_viol_f, kr_f)) return eo;
        if (!check_d9(cand_m, add_m, cur_viol_m, kr_m)) return eo;

        eo.ext_needed = solve_hitting_set_greedy(eo.clauses);
        if ((int)eo.ext_needed.size() > abort_ext_cap) return eo;
        eo.feasible = true;
        return eo;
    };

    auto prune_redundant_rsst = [&](const std::vector<Part>& cand, const std::vector<int>& ext_needed) -> std::vector<bool> {
        std::vector<bool> mask = rsst_only_mask;
        for (int cid : ext_needed) mask[cid] = true;

        KarpResult kr_f = solve_karp_potential(scale_M, cand);
        std::vector<Part> cand_m = make_mirror_table(cand);
        KarpResult kr_m = solve_karp_potential(scale_M, cand_m);

        std::vector<int> words_f = small_word_indices, words_m = small_word_indices;
        for (int d = 9; d <= 17; ++d) {
            for (const auto& lk : gen_cplus_words_karp(d, scale_M, kr_f))
                words_f.push_back(word_idx_by_key.at(std::to_string(d) + ":" + link_str(lk)));
            for (const auto& lk : gen_cplus_words_karp(d, scale_M, kr_m))
                words_m.push_back(word_idx_by_key.at(std::to_string(d) + ":" + link_str(lk)));
        }

        std::vector<std::vector<int>> cid_wf(633), cid_wm(633);
        for (int widx : words_f) {
            int prev = -1;
            for (const auto& ce : word_cache[widx].rsst_embs) {
                if (ce.cfg_id != prev) { prev = ce.cfg_id; cid_wf[prev].push_back(widx); }
            }
        }
        for (int widx : words_m) {
            int prev = -1;
            for (const auto& ce : word_cache[widx].rsst_embs) {
                if (ce.cfg_id != prev) { prev = ce.cfg_id; cid_wm[prev].push_back(widx); }
            }
        }

        std::vector<int> try_order(633);
        std::iota(try_order.begin(), try_order.end(), 0);
        auto prio = [&](int cid) {
            int kp = (all_cfgs[cid].kind == "C") ? 0 : (all_cfgs[cid].kind == "C_merge" ? 1 : 2);
            return std::make_tuple(kp, -all_cfgs[cid].ring, -cid);
        };
        std::sort(try_order.begin(), try_order.end(), [&](int a, int b) { return prio(a) < prio(b); });

        for (int cid : try_order) {
            if (!mask[cid]) continue;
            mask[cid] = false;
            bool ok = true;
            for (int widx : cid_wf[cid]) {
                const auto* ext_ptr = word_cache[widx].has_ext.load() ? &word_cache[widx].ext_embs : nullptr;
                if (!check_word_covered(word_cache[widx].W, scale_M, cand,
                                        word_cache[widx].rsst_embs, ext_ptr, mask)) {
                    ok = false; break;
                }
            }
            if (ok) {
                for (int widx : cid_wm[cid]) {
                    const auto* ext_ptr = word_cache[widx].has_ext.load() ? &word_cache[widx].ext_embs : nullptr;
                    if (!check_word_covered(word_cache[widx].W, scale_M, cand_m,
                                            word_cache[widx].rsst_embs, ext_ptr, mask)) {
                        ok = false; break;
                    }
                }
            }
            if (!ok) mask[cid] = true;
        }
        return mask;
    };

    EvalOutcome cur_eo = evaluate_full(parts);
    if (!cur_eo.feasible) {
        std::cerr << "[INFEASIBLE SEED] Starting rules file is not coverable by current pool!" << std::endl;
        return 1;
    }
    std::cout << "[BASE] Verified initial PARTS=" << parts.size()
              << " | ext_needed=" << cur_eo.ext_needed.size()
              << " | tail=(" << cur_eo.tail_fwd << "," << cur_eo.tail_mir << ")" << std::endl;

    int uid_seq = 1;
    int step = 0;

    auto make_fast_mask = [&](const std::vector<int>& ext_needed) {
        std::vector<bool> mask = rsst_only_mask;
        for (int cid : ext_needed) mask[cid] = true;
        return mask;
    };

    {
        auto mask0 = make_fast_mask(cur_eo.ext_needed);
        int c0 = std::count(mask0.begin(), mask0.end(), true);
        std::string pfx = out_dir + "/ckpt_r" + std::to_string(parts.size()) + "_c" + std::to_string(c0);
        save_rules_file(pfx + "_rules.txt", scale_M, parts);
        save_active_file(pfx + "_active.txt", mask0);
        std::ofstream fc(pfx + "_clauses.txt");
        for (const auto& cl : cur_eo.clauses) {
            for (size_t k = 0; k < cl.size(); ++k) fc << (k ? " " : "") << cl[k];
            fc << "\n";
        }
        std::cout << "[CKPT 0] R=" << parts.size() << " C=" << c0 << " (ext=" << cur_eo.ext_needed.size() << ")" << std::endl;
    }

    while (parts.size() > 5) {
        step++;
        auto ts0 = std::chrono::steady_clock::now();
        int P = (int)parts.size();

        std::vector<int> twin_of(P, -1);
        for (int i = 0; i < P; ++i) {
            if (twin_of[i] != -1) continue;
            Part mi = make_mirror_part(parts[i], "");
            if (same_subs(parts[i], mi)) continue;
            for (int j = i + 1; j < P; ++j) {
                if (twin_of[j] == -1 && parts[j].weight == parts[i].weight && same_subs(parts[j], mi)) {
                    twin_of[i] = j;
                    twin_of[j] = i;
                    break;
                }
            }
        }

        struct CandMove {
            std::string desc;
            int delta_R;
            std::vector<Part> next_parts;
            std::vector<Part> rem_parts;
            std::vector<Part> add_parts;
        };
        std::vector<CandMove> moves;

        auto make_move = [&](const std::string& desc, int dR, const std::set<int>& drop_idx, const std::vector<Part>& added) {
            CandMove cm;
            cm.desc = desc;
            cm.delta_R = dR;
            for (int i = 0; i < P; ++i) {
                if (drop_idx.count(i)) cm.rem_parts.push_back(parts[i]);
                else cm.next_parts.push_back(parts[i]);
            }
            for (const auto& ap : added) {
                cm.next_parts.push_back(ap);
                cm.add_parts.push_back(ap);
            }
            moves.push_back(std::move(cm));
        };

        // 1. DELETE_1, DELETE_2, ASYM2W, SYMJOIN (across cap_modes 0, 1, 2, 3!)
        for (int i = 0; i < P; ++i) {
            make_move("DEL1(" + parts[i].tag + ")", 1, {i}, {});
            if (twin_of[i] > i) {
                int j = twin_of[i];
                make_move("DEL2(" + parts[i].tag + "," + parts[j].tag + ")", 2, {i, j}, {});
                if (2 * parts[i].weight <= 30) {
                    Part p2 = parts[i];
                    p2.tag = "SW_asym2w_" + std::to_string(uid_seq++);
                    p2.weight = 2 * parts[i].weight;
                    make_move("ASYM2W(" + parts[i].tag + ")", 1, {i, j}, {p2});
                }
                for (int cmode : {0, 1, 2, 3}) {
                    for (int w_try : {parts[i].weight, 2 * parts[i].weight}) {
                        if (w_try > 30) continue;
                        Part js = join_parts_mode(parts[i], parts[j], w_try, "SW_sym_" + std::to_string(uid_seq++), cmode);
                        make_move("SYMJOIN_m" + std::to_string(cmode) + "(" + parts[i].tag + ",w=" + std::to_string(w_try) + ")", 1, {i, j}, {js});
                    }
                }
            }
        }

        // 2. COALESCE_MIRROR_2 (across cap_modes 0, 1, 2, 3!)
        std::vector<std::pair<int, int>> mpairs;
        for (int i = 0; i < P; ++i) if (twin_of[i] > i) mpairs.push_back({i, twin_of[i]});
        for (size_t a = 0; a < mpairs.size(); ++a) {
            for (size_t b = a + 1; b < mpairs.size(); ++b) {
                auto [i1, j1] = mpairs[a];
                auto [i2, j2] = mpairs[b];
                if (parts[i1].n != parts[i2].n) continue;
                for (int p2_idx : {i2, j2}) {
                    std::vector<int> ws = {std::max(parts[i1].weight, parts[p2_idx].weight)};
                    if (parts[i1].weight + parts[p2_idx].weight <= 24)
                        ws.push_back(parts[i1].weight + parts[p2_idx].weight);
                    for (int cmode : {0, 1, 2, 3}) {
                        for (int w_try : ws) {
                            std::string btag = "SW_h" + std::to_string(parts[i1].n) + "_" + std::to_string(uid_seq++);
                            Part Ja = join_parts_mode(parts[i1], parts[p2_idx], w_try, btag + "a", cmode);
                            Part Jb = make_mirror_part(Ja, btag + "b");
                            if (!same_subs(Ja, Jb)) {
                                make_move("COAL2_m" + std::to_string(cmode) + "(" + parts[i1].tag + "+" + parts[p2_idx].tag + ",w=" + std::to_string(w_try) + ")",
                                          2, {i1, j1, i2, j2}, {Ja, Jb});
                            } else {
                                make_move("COAL3SYM_m" + std::to_string(cmode) + "(" + parts[i1].tag + "+" + parts[p2_idx].tag + ",w=" + std::to_string(w_try) + ")",
                                          3, {i1, j1, i2, j2}, {Ja});
                            }
                        }
                    }
                }
            }
        }

        // 3. COALESCE_1 (singletons + singleton-into-pair across cap_modes 0, 1, 2, 3!)
        for (int i = 0; i < P; ++i) {
            for (int j = i + 1; j < P; ++j) {
                if (parts[i].n != parts[j].n || twin_of[i] == j) continue;
                if (twin_of[i] != -1 && twin_of[j] != -1) continue;
                std::vector<int> ws = {std::max(parts[i].weight, parts[j].weight)};
                if (parts[i].weight + parts[j].weight <= 24)
                    ws.push_back(parts[i].weight + parts[j].weight);
                for (int cmode : {0, 1, 2, 3}) {
                    for (int w_try : ws) {
                        std::string tag = "SW_c1_h" + std::to_string(parts[i].n) + "_" + std::to_string(uid_seq++);
                        Part J = join_parts_mode(parts[i], parts[j], w_try, tag, cmode);
                        make_move("COAL1_m" + std::to_string(cmode) + "(" + parts[i].tag + "+" + parts[j].tag + ",w=" + std::to_string(w_try) + ")",
                                  1, {i, j}, {J});
                    }
                }
            }
        }

        std::cout << "\n--- [STEP " << step << "] Current R=" << P
                  << " (cur_ext=" << cur_eo.ext_needed.size() << ") | Testing " << moves.size() << " moves ---" << std::endl;

        struct ScoredCand {
            int mi;
            double ratio;
            size_t ext_sz;
        };
        std::vector<ScoredCand> feas_cands;
        double best_ratio = 1e18;
        int best_idx = -1;
        std::mutex best_mtx;
        std::atomic<size_t> next_m{0};

        int cur_ext_sz = (int)cur_eo.ext_needed.size();

        auto move_worker = [&]() {
            while (true) {
                size_t mi_sz = next_m.fetch_add(1);
                if (mi_sz >= moves.size()) break;
                int mi = (int)mi_sz;
                int dyn_cap = max_ext_budget;
                {
                    std::lock_guard<std::mutex> lk(best_mtx);
                    if (best_idx != -1) {
                        double lim = cur_ext_sz + best_ratio * moves[mi].delta_R + 12.0;
                        if (lim < dyn_cap) dyn_cap = std::max(cur_ext_sz, (int)std::ceil(lim));
                    }
                }
                auto eo = evaluate_delta(moves[mi].next_parts, moves[mi].rem_parts, moves[mi].add_parts,
                                         cur_eo.viol_f, cur_eo.viol_m, dyn_cap);
                if (!eo.feasible) continue;

                double marg = std::max(0, (int)eo.ext_needed.size() - cur_ext_sz);
                double ratio = marg / (double)moves[mi].delta_R;
                std::lock_guard<std::mutex> lk(best_mtx);
                feas_cands.push_back({mi, ratio, eo.ext_needed.size()});
                if (best_idx == -1 || ratio < best_ratio) {
                    best_ratio = ratio;
                    best_idx = mi;
                }
            }
        };

        std::vector<std::thread> m_ths;
        for (int t = 0; t < n_threads; ++t) m_ths.emplace_back(move_worker);
        for (auto& th : m_ths) th.join();

        save_ext_cache();

        std::sort(feas_cands.begin(), feas_cands.end(), [&](const ScoredCand& a, const ScoredCand& b) {
            if (std::abs(a.ratio - b.ratio) > 1e-9) return a.ratio < b.ratio;
            if (a.ext_sz != b.ext_sz) return a.ext_sz < b.ext_sz;
            if (moves[a.mi].delta_R != moves[b.mi].delta_R) return moves[a.mi].delta_R > moves[b.mi].delta_R;
            return a.mi < b.mi;
        });

        int chosen_mi = -1;
        EvalOutcome ver_eo;
        for (const auto& sc : feas_cands) {
            EvalOutcome chk = evaluate_full(moves[sc.mi].next_parts);
            if (chk.feasible && (int)chk.ext_needed.size() <= max_ext_budget) {
                chosen_mi = sc.mi;
                ver_eo = std::move(chk);
                break;
            }
        }

        if (chosen_mi == -1) {
            std::cout << "[STOP] Reached exact coalescence/deletion floor at R=" << P << "!" << std::endl;
            break;
        }

        parts = std::move(moves[chosen_mi].next_parts);
        cur_eo = std::move(ver_eo);
        best_idx = chosen_mi;

        auto pruned_mask = make_fast_mask(cur_eo.ext_needed);
        int tot_C = std::count(pruned_mask.begin(), pruned_mask.end(), true);
        int pured_cnt = 0;
        for (int cid = 0; cid < ncfgs_all; ++cid) if (pruned_mask[cid] && all_cfgs[cid].kind == "D") pured_cnt++;

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
        std::cout << "[ACCEPT] " << moves[best_idx].desc
                  << " | delta_R=-" << moves[best_idx].delta_R
                  << " -> R=" << parts.size()
                  << " | ext_added=" << cur_eo.ext_needed.size()
                  << " | total_C=" << tot_C
                  << " (Pure-D=" << pured_cnt << "/" << tot_C << ")"
                  << " | clauses=" << cur_eo.clauses.size()
                  << " | tail=(" << cur_eo.tail_fwd << "," << cur_eo.tail_mir << ")"
                  << " | " << std::fixed << std::setprecision(2) << dt << "s" << std::endl;

        std::string pfx = out_dir + "/ckpt_r" + std::to_string(parts.size()) + "_c" + std::to_string(tot_C);
        save_rules_file(pfx + "_rules.txt", scale_M, parts);
        save_active_file(pfx + "_active.txt", pruned_mask);
        {
            std::ofstream fc(pfx + "_clauses.txt");
            for (const auto& cl : cur_eo.clauses) {
                for (size_t k = 0; k < cl.size(); ++k) fc << (k ? " " : "") << cl[k];
                fc << "\n";
            }
        }
    }

    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0_all).count();
    std::cout << "\n[ENGINE COMPLETE] Final R=" << parts.size()
              << " | Total elapsed=" << std::fixed << std::setprecision(2) << tot_s << "s." << std::endl;
    return 0;
}
