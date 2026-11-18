// Fast exact per-ledger target flexibility & Round-2 test engine.
// Reuses exact Window, fit_part, build_ub_terms, Karp, PreparedDFS, PreparedReqs semantics from fast_compress.cpp
// + word_embs_cache_v1.bin from fast_synthesize.cpp.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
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
};

struct Sub {
    Range sp, hat;
    std::vector<Range> fans;
};

struct Part {
    std::string tag;
    int n;
    int weight;
    std::vector<Sub> subs;
};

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

static void verify_config_self_rotok(const Config& c) {
    assert(c.m >= 1);
    for (int a = 0; a < c.m; ++a) {
        int g = (int)c.rot[a].size();
        assert(g == c.deg[a] && g >= 5);
        for (int k = 0; k < g; ++k) {
            const Slot& s = c.rot[a][k];
            if (s.kind == 0) assert(0 <= s.val && s.val < c.m && s.val != a);
            else assert(0 <= s.val && s.val < c.ring);
        }
    }
}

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

    Window() : d(0) {}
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

    std::set<int> all_valid_var_codes() const {
        std::set<int> out;
        for (int i = 0; i < d; ++i) {
            out.insert(100 + i);
            int k = npriv(link[i]);
            for (int j = 1; j <= k; ++j) {
                if (link[i] >= 9 && j == 2) continue;
                out.insert(200 + 3 * i + (j - 1));
            }
        }
        return out;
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

static bool check_rot_ok(int d, const std::vector<int>& link, const Config& cfg,
                         const std::vector<int>& phi) {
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
                pos_in_Z[pj] = (int)Z.size(); Z.push_back(pj);
            }
            int si = 1 + d + i;
            pos_in_Z[si] = (int)Z.size(); Z.push_back(si);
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
        int h = phi[a], g = cfg.deg[a];
        auto& r = rf[a];
        if (h == 0) {
            if (d != g) return false;
            for (int i = 0; i < d; ++i) r.push_back(1 + i);
        } else if (1 <= h && h <= d) {
            int i = h - 1;
            if (link[i] > 8 || link[i] != g) return false;
            r.push_back(0); r.push_back(1 + ((i + d - 1) % d)); r.push_back(1 + d + ((i + d - 1) % d));
            for (int j = 1; j <= link[i] - 5; ++j) r.push_back(1 + 2 * d + 3 * i + (j - 1));
            r.push_back(1 + d + i); r.push_back(1 + ((i + 1) % d));
        } else if (1 + d <= h && h < 1 + 2 * d) {
            if (g < 5 || g > 8) return false;
            int i = h - 1 - d, t = pos_in_Z.at(h), prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
            r.push_back(nxt); r.push_back(1 + ((i + 1) % d)); r.push_back(1 + i); r.push_back(prev);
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
            int t = pos_in_Z.at(h), prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
            r.push_back(nxt); r.push_back(1 + i); r.push_back(prev);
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
                for (int idx = 0; idx < g; ++idx) if (rfa[idx] == target) cand_shifts.push_back(((idx - sg * first_i_pos) % g + g) % g);
            } else for (int sh = 0; sh < g; ++sh) cand_shifts.push_back(sh);
            for (int sh : cand_shifts) {
                bool ok = true;
                std::vector<std::pair<int, int>> added_rho;
                for (int k = 0; k < g; ++k) {
                    int fv = rfa[((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) { if (fv != phi[rc[k].val]) { ok = false; break; } }
                    else {
                        if (phi_set.count(fv)) { ok = false; break; }
                        int ri = rc[k].val;
                        if (rho[ri] == -1) { rho[ri] = fv; added_rho.push_back({ri, -1}); }
                        else if (rho[ri] != fv) { ok = false; break; }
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
}

struct CompactEmb {
    int cfg_id;
    std::vector<std::pair<int, int>> req;
};

static std::vector<CompactEmb> compute_word_embs_all_vars(const Window& W, const std::vector<Config>& cfgs) {
    auto rel_vars = W.all_valid_var_codes();
    std::vector<int> hosts;
    std::unordered_map<int, std::set<int>> host_degs;
    std::unordered_map<int, int> host_var;
    hosts.push_back(0); host_degs[0] = {W.d};
    for (int i = 0; i < W.d; ++i) {
        if (W.link[i] <= 8) { hosts.push_back(1 + i); host_degs[1 + i] = {W.link[i]}; }
        int sv = 1 + W.d + i, sc = 100 + i;
        if (rel_vars.count(sc)) { hosts.push_back(sv); host_degs[sv] = {5, 6, 7, 8}; host_var[sv] = sc; }
        int k = npriv(W.link[i]);
        for (int j = 1; j <= k; ++j) {
            if (W.link[i] >= 9 && j == 2) continue;
            int pv = 1 + 2 * W.d + 3 * i + (j - 1), pc = 200 + 3 * i + (j - 1);
            if (rel_vars.count(pc)) { hosts.push_back(pv); host_degs[pv] = {5, 6, 7, 8}; host_var[pv] = pc; }
        }
    }
    std::unordered_map<int, std::set<int>> adj_set;
    for (int h : hosts) adj_set[h] = {};
    auto add_e = [&](int a, int b) {
        if (a != b && host_degs.count(a) && host_degs.count(b)) { adj_set[a].insert(b); adj_set[b].insert(a); }
    };
    for (int i = 0; i < W.d; ++i) {
        add_e(0, 1 + i); add_e(1 + i, 1 + ((i + 1) % W.d)); add_e(1 + W.d + i, 1 + ((i + 1) % W.d));
        const auto& sg = W.seg[i];
        for (size_t t = 0; t < sg.size(); ++t) { add_e(1 + i, sg[t]); if (t + 1 < sg.size()) add_e(sg[t], sg[t + 1]); }
    }
    std::unordered_map<int, std::vector<int>> adj_vec;
    for (auto& [h, st] : adj_set) adj_vec[h] = std::vector<int>(st.begin(), st.end());
    std::map<int, int> hc;
    for (auto& [h, st] : host_degs) for (int x : st) hc[x]++;

    std::vector<CompactEmb> out;
    for (const auto& cfg : cfgs) {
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
                    if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y) != (adj_set[t].count(phi[y]) > 0)) {
                        ind_ok = false; break;
                    }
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
            for (const auto& kr : ckeep) if (std::includes(rq.begin(), rq.end(), kr.begin(), kr.end())) { sub = true; break; }
            if (!sub) { ckeep.push_back(rq); out.push_back({cfg.id, std::move(rq)}); }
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
        std::vector<bool> p; p.reserve(ts.size());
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
            for (auto [t, lo, hi] : by_p[k]) if (!(lo <= val && val <= hi)) { if (dead_p[t] == 0) np -= plus_w2[t].weight; dead_p[t]++; }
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
    for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) for (int c = 0; c < 5; ++c)
    for (int d = 0; d < 5; ++d) for (int e = 0; e < 5; ++e) {
        int x = a * 125 + b * 25 + c * 5 + d, y = b * 125 + c * 25 + d * 5 + e;
        long long es = kr.Q_den * (long long)kr.CP[a][b][c][d][e] + kr.Phi[y] - kr.Phi[x];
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

static KarpResult solve_karp_potential_inc(
    int scale_M, int scale_mult, const std::vector<Part>& parts,
    const std::vector<Part>& changed_parts, const KarpResult& base_kr) {
    bool karp_changed = false;
    for (const auto& cp : changed_parts) {
        if (cp.subs[2].sp.contains(9)) { karp_changed = true; break; }
    }
    if (!karp_changed && !changed_parts.empty()) {
        KarpResult kr = base_kr;
        kr.max_cp *= scale_mult;
        for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) for (int c = 0; c < 5; ++c)
        for (int d = 0; d < 5; ++d) for (int e = 0; e < 5; ++e)
            kr.CP[a][b][c][d][e] *= scale_mult;
        long long p_scaled = base_kr.P_num * scale_mult;
        long long q_scaled = base_kr.Q_den;
        long long g = std::gcd(std::abs(p_scaled), q_scaled);
        kr.P_num = p_scaled / g;
        kr.Q_den = q_scaled / g;
        return kr;
    }

    KarpResult kr{};
    kr.max_cp = -1000000;
    for (int b = 5; b <= 9; ++b)
    for (int c = 5; c <= 9; ++c)
    for (int d = 5; d <= 9; ++d) {
        bool dirty = false;
        if (c <= 8) {
            dirty = changed_parts.empty();
            if (!dirty) {
                for (const auto& cp : changed_parts) {
                    if (cp.n == c && cp.subs[2].sp.contains(9) &&
                        cp.subs[3 % cp.n].sp.contains(b) && cp.subs[1].sp.contains(d)) {
                        dirty = true;
                        break;
                    }
                }
            }
        }
        for (int a = 5; a <= 9; ++a)
        for (int e = 5; e <= 9; ++e) {
            int val = 0;
            if (c <= 8) {
                if (!dirty) {
                    val = base_kr.CP[a - 5][b - 5][c - 5][d - 5][e - 5] * scale_mult;
                } else {
                    Window W(10, {a, b, c, d, e, 5, 5, 5, 5, 5});
                    std::vector<Inst> plus_t, minus_t, pw2, mw2;
                    build_ub_terms(W, parts, plus_t, minus_t);
                    for (auto& I : plus_t) if (I.hub_w == 2) pw2.push_back(std::move(I));
                    for (auto& I : minus_t) if (I.hub_w == 2) mw2.push_back(std::move(I));
                    val = maxsat_signed(pw2, mw2);
                }
            }
            kr.CP[a - 5][b - 5][c - 5][d - 5][e - 5] = val;
            kr.max_cp = std::max(kr.max_cp, val);
        }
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
    for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) for (int c = 0; c < 5; ++c)
    for (int d = 0; d < 5; ++d) for (int e = 0; e < 5; ++e) {
        int x = a * 125 + b * 25 + c * 5 + d, y = b * 125 + c * 25 + d * 5 + e;
        long long es = kr.Q_den * (long long)kr.CP[a][b][c][d][e] + kr.Phi[y] - kr.Phi[x];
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

static bool is_dihedral_canon(const std::vector<int>& w) {
    int d = (int)w.size();
    for (int r = 0; r < d; ++r) {
        std::vector<int> rot(d), rev(d);
        for (int i = 0; i < d; ++i) { rot[i] = w[(i + r) % d]; rev[i] = w[(r - i % d + d) % d]; }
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
            cur[k] = v; self(self, k + 1);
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

static int check_word_dfs_violated_count(
    const Window& W, int scale_M, const std::vector<Part>& parts,
    const std::vector<CompactEmb>& word_embs, const std::vector<bool>& active_mask,
    bool stop_on_first) {

    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - W.d);
    int init_p = 0, init_m = 0;
    for (const auto& x : plus_t) init_p += x.weight;
    for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
    if (base + init_p - init_m <= 0) return 0;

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
    for (const auto& ce : word_embs) {
        if (!active_mask[ce.cfg_id]) continue;
        bool ok_v = true;
        for (auto [vc, dg] : ce.req) if (!vpos.count(vc)) { ok_v = false; break; }
        if (ok_v) valid_embs.push_back(&ce);
    }
    int nr = (int)valid_embs.size();
    std::vector<int> init_rem_r(nr);
    std::vector<std::vector<std::vector<int>>> sat_r(nv), killed_r(nv);
    for (int k = 0; k < nv; ++k) { sat_r[k].resize(classes[k].size()); killed_r[k].resize(classes[k].size()); }
    for (int r = 0; r < nr; ++r) {
        init_rem_r[r] = (int)valid_embs[r]->req.size();
        if (init_rem_r[r] == 0) return 0;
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
    int viol = 0;

    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        if (stop_on_first && viol > 0) return;
        int ub = base + cur_p - cur_m;
        if (ub <= 0) return;
        for (int r = 0; r < nr; ++r) if (dead_r[r] == 0 && rem_r[r] == 0) return;
        if (depth == nv) { viol++; return; }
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
            if (stop_on_first && viol > 0) return;
        }
    };
    dfs(dfs, 0, init_p, init_m);
    return viol;
}

static bool link_could_match_part(int d, const std::vector<int>& link, const Part& p) {
    if (d == p.n) {
        for (int a = 0; a < d; ++a) {
            bool ok = true;
            for (int j = 0; j < p.n; ++j) {
                if (!p.subs[j].sp.contains(link[(a + j) % d])) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    int d_clamp = std::min(d, 9);
    if (p.subs[2].sp.contains(d_clamp)) {
        for (int i = 0; i < d; ++i) {
            if (link[i] == p.n) {
                if (p.subs[3 % p.n].sp.contains(link[(i + d - 1) % d]) &&
                    p.subs[1].sp.contains(link[(i + 1) % d])) {
                    return true;
                }
            }
        }
    }
    return false;
}

static bool word_could_match_part(const Window& W, const Part& p) {
    return link_could_match_part(W.d, W.link, p);
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path, cache_path, cases_path, out_path;
    int n_threads = 3;
    bool stop_on_word = false, stop_on_case = false, mono_mode = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--cache" && i + 1 < argc) cache_path = argv[++i];
        else if (a == "--cases" && i + 1 < argc) cases_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::max(1, std::stoi(argv[++i]));
        else if (a == "--stop-on-word") stop_on_word = true;
        else if (a == "--stop-on-case") stop_on_case = true;
        else if (a == "--mono") mono_mode = true;
    }
    assert(!pool_path.empty() && !rules_path.empty() && !active_path.empty() && !cache_path.empty() && !cases_path.empty() && !out_path.empty());

    auto t0 = std::chrono::steady_clock::now();
    std::ifstream fpool(pool_path);
    assert(fpool);
    std::string hdr; int tmpM = 0, tmpP = 0;
    fpool >> hdr >> tmpM >> hdr >> tmpP;
    for (int i = 0; i < tmpP; ++i) {
        std::string tg; int n, w; fpool >> tg >> n >> w;
        for (int j = 0; j < n; ++j) {
            int a, b, c, d, nf; fpool >> a >> b >> c >> d >> nf;
            for (int f = 0; f < nf; ++f) { int x, y; fpool >> x >> y; }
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
            int g; fpool >> g; c.deg[u] = g; c.dm[g]++; c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        verify_config_self_rotok(c);
        compute_search_order(c);
    }

    std::vector<bool> active_mask(ncfgs, false);
    std::vector<Config> active_cfgs;
    {
        std::ifstream fa(active_path);
        int cid;
        while (fa >> cid) {
            assert(0 <= cid && cid < ncfgs);
            active_mask[cid] = true;
            active_cfgs.push_back(all_cfgs[cid]);
        }
    }

    std::ifstream fr(rules_path);
    int base_M = 0, nparts = 0;
    fr >> hdr >> base_M >> hdr >> nparts;
    std::vector<Part> base_parts(nparts);
    for (int i = 0; i < nparts; ++i) {
        fr >> base_parts[i].tag >> base_parts[i].n >> base_parts[i].weight;
        base_parts[i].subs.resize(base_parts[i].n);
        for (int j = 0; j < base_parts[i].n; ++j) {
            int nf = 0;
            fr >> base_parts[i].subs[j].sp.lo >> base_parts[i].subs[j].sp.hi
               >> base_parts[i].subs[j].hat.lo >> base_parts[i].subs[j].hat.hi >> nf;
            base_parts[i].subs[j].fans.resize(nf);
            for (int f = 0; f < nf; ++f) fr >> base_parts[i].subs[j].fans[f].lo >> base_parts[i].subs[j].fans[f].hi;
        }
    }

    // Load word_embs_cache_v1.bin
    struct WordEntry {
        int d;
        std::vector<int> link;
        Window W;
        std::vector<CompactEmb> embs;
    };
    std::unordered_map<std::string, int> word_idx_by_key;
    std::deque<WordEntry> word_cache;
    {
        std::ifstream fbin(cache_path, std::ios::binary);
        assert(fbin && "Cannot open word_embs_cache_v1.bin");
        uint32_t magic = 0, n_entries = 0;
        fbin.read(reinterpret_cast<char*>(&magic), sizeof(magic));
        fbin.read(reinterpret_cast<char*>(&n_entries), sizeof(n_entries));
        assert(magic == 0x524F5431U && n_entries > 0);
        word_cache.resize(n_entries);
        for (uint32_t wi = 0; wi < n_entries; ++wi) {
            int32_t d_in = 0;
            fbin.read(reinterpret_cast<char*>(&d_in), sizeof(d_in));
            std::vector<int> lk(d_in);
            for (int k = 0; k < d_in; ++k) {
                int32_t lv = 0; fbin.read(reinterpret_cast<char*>(&lv), sizeof(lv)); lk[k] = lv;
            }
            word_cache[wi].d = d_in;
            word_cache[wi].link = lk;
            word_cache[wi].W = Window(d_in, lk);
            word_idx_by_key[std::to_string(d_in) + ":" + link_str(lk)] = (int)wi;
            uint32_t n_embs = 0;
            fbin.read(reinterpret_cast<char*>(&n_embs), sizeof(n_embs));
            word_cache[wi].embs.reserve(n_embs / 6 + 4);
            for (uint32_t ei = 0; ei < n_embs; ++ei) {
                int32_t cid_in = 0; uint16_t n_req = 0;
                fbin.read(reinterpret_cast<char*>(&cid_in), sizeof(cid_in));
                fbin.read(reinterpret_cast<char*>(&n_req), sizeof(n_req));
                if (0 <= cid_in && cid_in < ncfgs && active_mask[cid_in]) {
                    CompactEmb ce;
                    ce.cfg_id = cid_in;
                    ce.req.resize(n_req);
                    for (uint16_t ri = 0; ri < n_req; ++ri) {
                        int16_t vc_in = 0, dg_in = 0;
                        fbin.read(reinterpret_cast<char*>(&vc_in), sizeof(vc_in));
                        fbin.read(reinterpret_cast<char*>(&dg_in), sizeof(dg_in));
                        ce.req[ri] = {vc_in, dg_in};
                    }
                    word_cache[wi].embs.push_back(std::move(ce));
                } else {
                    fbin.seekg(4LL * n_req, std::ios::cur);
                }
            }
        }
    }
    std::mutex cache_mtx;
    auto get_word_idx = [&](int d, const std::vector<int>& lk) -> int {
        std::string key = std::to_string(d) + ":" + link_str(lk);
        {
            std::lock_guard<std::mutex> lock(cache_mtx);
            auto it = word_idx_by_key.find(key);
            if (it != word_idx_by_key.end()) return it->second;
        }
        Window W(d, lk);
        auto embs = compute_word_embs_all_vars(W, active_cfgs);
        std::lock_guard<std::mutex> lock(cache_mtx);
        auto it = word_idx_by_key.find(key);
        if (it != word_idx_by_key.end()) return it->second;
        int wi = (int)word_cache.size();
        word_cache.push_back({d, lk, std::move(W), std::move(embs)});
        word_idx_by_key[key] = wi;
        return wi;
    };

    // Index all d=5..8 canonical words in cache and precompute matching base part indices per small word
    std::vector<int> small_word_indices;
    for (int d = 5; d <= 8; ++d) {
        auto ws = gen_canon_links_small(d);
        for (const auto& lk : ws) small_word_indices.push_back(get_word_idx(d, lk));
    }
    struct BaseWordMatch {
        int part_idx;
        bool hurts_if_dropped; // true if base part contributes to minus_t on this word
    };
    std::vector<std::vector<BaseWordMatch>> small_base_matches(small_word_indices.size());
    for (size_t si = 0; si < small_word_indices.size(); ++si) {
        const auto& we = word_cache[small_word_indices[si]];
        const Window& W = we.W;
        for (int pi = 0; pi < nparts; ++pi) {
            const Part& p = base_parts[pi];
            if (p.weight == 0 || !link_could_match_part(W.d, W.link, p)) continue;
            bool fits = false, hurts_drop = false;
            if (p.n == W.d) {
                for (int a = 0; a < W.d; ++a) {
                    Inst inst;
                    if (fit_part(W, 0, p, a, inst)) {
                        fits = true;
                        if (p.weight > 0) hurts_drop = true;
                    }
                }
            }
            for (int i = 0; i < W.d; ++i) {
                int L = W.link[i];
                if (L > 8 || p.n != L) continue;
                Inst inst;
                if (fit_part(W, 1 + i, p, L - 2, inst)) {
                    if (p.weight > 0) fits = true;
                    else if (!inst.open) { fits = true; hurts_drop = true; }
                }
            }
            if (fits) small_base_matches[si].push_back({pi, hurts_drop});
        }
    }

    // Parse cases file
    // Format:
    // CASES <N>
    // CASE <label> <scale_mult> <n_drop> <idx1 ...> <n_add>
    //   <tag> <n> <w> <subs...>  (repeated n_add times)
    struct CaseSpec {
        std::string label;
        int scale_mult;
        std::vector<int> drop_indices;
        std::vector<Part> add_parts;
    };
    std::ifstream fcases(cases_path);
    assert(fcases);
    int n_cases = 0;
    fcases >> hdr >> n_cases;
    assert(hdr == "CASES");
    std::vector<CaseSpec> cases(n_cases);
    for (int ci = 0; ci < n_cases; ++ci) {
        auto& cs = cases[ci];
        int nd = 0, na = 0;
        fcases >> hdr >> cs.label >> cs.scale_mult >> nd;
        assert(hdr == "CASE");
        cs.drop_indices.resize(nd);
        for (int k = 0; k < nd; ++k) fcases >> cs.drop_indices[k];
        fcases >> na;
        cs.add_parts.resize(na);
        for (int k = 0; k < na; ++k) {
            auto& p = cs.add_parts[k];
            fcases >> p.tag >> p.n >> p.weight;
            p.subs.resize(p.n);
            for (int j = 0; j < p.n; ++j) {
                int nf = 0;
                fcases >> p.subs[j].sp.lo >> p.subs[j].sp.hi
                       >> p.subs[j].hat.lo >> p.subs[j].hat.hi >> nf;
                p.subs[j].fans.resize(nf);
                for (int f = 0; f < nf; ++f) fcases >> p.subs[j].fans[f].lo >> p.subs[j].fans[f].hi;
            }
        }
    }

    KarpResult base_kr = solve_karp_potential(base_M, base_parts);

    double load_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[INIT] Loaded " << active_cfgs.size() << " active configs, " << base_parts.size()
              << " base parts, " << word_cache.size() << " cached words, " << n_cases << " cases in "
              << std::fixed << std::setprecision(2) << load_s << "s (base tail_d0=" << base_kr.tail_d0 << ").\n" << std::flush;

    std::vector<std::string> results(n_cases);
    std::atomic<int> next_case{0};
    std::atomic<int> done_cases{0};
    auto worker = [&]() {
        bool stop_dfs = (stop_on_word || stop_on_case);
        while (true) {
            int ci = next_case.fetch_add(1);
            if (ci >= n_cases) break;
            const auto& cs = cases[ci];
            int scM = base_M * cs.scale_mult;
            std::vector<bool> keep(nparts, true);
            for (int idx : cs.drop_indices) keep[idx] = false;
            std::vector<Part> parts;
            parts.reserve(nparts - cs.drop_indices.size() + cs.add_parts.size());
            std::vector<Part> changed_parts;
            for (int i = 0; i < nparts; ++i) {
                if (keep[i]) {
                    Part p = base_parts[i];
                    p.weight *= cs.scale_mult;
                    parts.push_back(std::move(p));
                } else {
                    Part p = base_parts[i];
                    p.weight *= cs.scale_mult;
                    changed_parts.push_back(std::move(p));
                }
            }
            for (const auto& p : cs.add_parts) {
                parts.push_back(p);
                changed_parts.push_back(p);
            }

            KarpResult kr = solve_karp_potential_inc(scM, cs.scale_mult, parts, changed_parts, base_kr);
            if (kr.tail_d0 > 30) {
                std::ostringstream oss;
                oss << "{\"label\":\"" << cs.label << "\",\"status\":\"KARP_FAIL\",\"scale_M\":" << scM
                    << ",\"max_cp\":" << kr.max_cp << ",\"lambda_num\":" << kr.P_num
                    << ",\"lambda_den\":" << kr.Q_den << ",\"tail_d0\":" << kr.tail_d0 << "}\n";
                results[ci] = oss.str();
                int dc = ++done_cases;
                int step = (n_cases <= 100) ? 10 : 50;
                if (dc % step == 0 || dc == n_cases) {
                    std::cout << "  progress " << dc << "/" << n_cases << "\n" << std::flush;
                }
                continue;
            }

            int d_max = std::max(17, kr.tail_d0);
            int total_checked = 0, total_viol_words = 0, total_viol_leaves = 0;
            std::string first_fail;

            auto add_part_hurts = [](const Window& W, const Part& p) -> bool {
                if (p.weight == 0 || !link_could_match_part(W.d, W.link, p)) return false;
                if (p.weight < 0 && p.n == W.d) {
                    for (int a = 0; a < W.d; ++a) {
                        Inst inst;
                        if (fit_part(W, 0, p, a, inst)) return true;
                    }
                }
                if (p.weight > 0) {
                    for (int i = 0; i < W.d; ++i) {
                        int L = W.link[i];
                        if (L <= 8 && p.n == L) {
                            Inst inst;
                            if (fit_part(W, 1 + i, p, L - 2, inst)) return true;
                        }
                    }
                }
                return false;
            };

            // Check affected d=5..8 words (or ALL if changed_parts is empty!)
            bool check_all_words = changed_parts.empty();
            for (size_t si = 0; si < small_word_indices.size(); ++si) {
                const auto& we = word_cache[small_word_indices[si]];
                bool relevant = check_all_words;
                if (!relevant) {
                    for (const auto& cp : changed_parts) {
                        if (link_could_match_part(we.d, we.link, cp)) { relevant = true; break; }
                    }
                }
                if (!relevant) continue;
                if (mono_mode && !check_all_words) {
                    bool hurts = false;
                    for (const auto& bm : small_base_matches[si]) {
                        if (!keep[bm.part_idx] && bm.hurts_if_dropped) { hurts = true; break; }
                    }
                    if (!hurts) {
                        for (const auto& ap : cs.add_parts) {
                            if (add_part_hurts(we.W, ap)) { hurts = true; break; }
                        }
                    }
                    if (!hurts) continue;
                }
                std::vector<Part> local_parts;
                local_parts.reserve(small_base_matches[si].size() + cs.add_parts.size());
                for (const auto& bm : small_base_matches[si]) {
                    if (keep[bm.part_idx]) {
                        Part p = base_parts[bm.part_idx];
                        p.weight *= cs.scale_mult;
                        local_parts.push_back(std::move(p));
                    }
                }
                for (const auto& ap : cs.add_parts) {
                    if (link_could_match_part(we.d, we.link, ap)) local_parts.push_back(ap);
                }
                total_checked++;
                int v = check_word_dfs_violated_count(we.W, scM, local_parts, we.embs, active_mask, stop_dfs);
                if (v > 0) {
                    total_viol_words++;
                    total_viol_leaves += v;
                    if (first_fail.empty()) first_fail = std::to_string(we.d) + ":" + link_str(we.link);
                    if (stop_on_case) break;
                }
            }
            bool check_big = check_all_words;
            if (!check_big && !(stop_on_case && total_viol_words > 0)) {
                for (const auto& cp : changed_parts) {
                    assert(cp.n <= 8);
                    if (cp.subs[2].sp.contains(9)) { check_big = true; break; }
                }
            }
            // Check d=9..d_max c+-positive words only if 9+ changed or checking all
            if (check_big && !(stop_on_case && total_viol_words > 0)) {
                for (int d = 9; d <= d_max; ++d) {
                    auto ws = gen_cplus_words_karp(d, scM, kr);
                    for (const auto& lk : ws) {
                        bool relevant = check_all_words;
                        if (!relevant) {
                            for (const auto& cp : changed_parts) {
                                if (link_could_match_part(d, lk, cp)) { relevant = true; break; }
                            }
                        }
                        if (!relevant) continue;
                        int wi = get_word_idx(d, lk);
                        const auto& we = word_cache[wi];
                        if (mono_mode && !check_all_words) {
                            bool hurts = false;
                            for (int di : cs.drop_indices) {
                                const Part& dp = base_parts[di];
                                if (dp.weight < 0 && link_could_match_part(d, lk, dp)) {
                                    for (int i = 0; i < d; ++i) {
                                        if (lk[i] == dp.n) {
                                            Inst inst;
                                            if (fit_part(we.W, 1 + i, dp, lk[i] - 2, inst) && !inst.open) { hurts = true; break; }
                                        }
                                    }
                                    if (hurts) break;
                                }
                            }
                            if (!hurts) {
                                for (const auto& ap : cs.add_parts) {
                                    if (add_part_hurts(we.W, ap)) { hurts = true; break; }
                                }
                            }
                            if (!hurts) continue;
                        }
                        std::vector<Part> local_parts;
                        for (const auto& p : parts) {
                            if (link_could_match_part(d, lk, p)) local_parts.push_back(p);
                        }
                        total_checked++;
                        int v = check_word_dfs_violated_count(we.W, scM, local_parts, we.embs, active_mask, stop_dfs);
                        if (v > 0) {
                            total_viol_words++;
                            total_viol_leaves += v;
                            if (first_fail.empty()) first_fail = std::to_string(we.d) + ":" + link_str(we.link);
                            if (stop_on_case) break;
                        }
                    }
                    if (stop_on_case && total_viol_words > 0) break;
                }
            }

            std::ostringstream oss;
            oss << "{\"label\":\"" << cs.label << "\",\"status\":\"" << (total_viol_leaves == 0 ? "PASS" : "FAIL")
                << "\",\"scale_M\":" << scM << ",\"max_cp\":" << kr.max_cp
                << ",\"lambda_num\":" << kr.P_num << ",\"lambda_den\":" << kr.Q_den
                << ",\"tail_d0\":" << kr.tail_d0 << ",\"checked_words\":" << total_checked
                << ",\"viol_words\":" << total_viol_words << ",\"viol_leaves\":" << total_viol_leaves
                << ",\"first_fail\":\"" << first_fail << "\"}\n";
            results[ci] = oss.str();
            int dc = ++done_cases;
            int step = (n_cases <= 100) ? 10 : 50;
            if (dc % step == 0 || dc == n_cases) {
                std::cout << "  progress " << dc << "/" << n_cases << "\n" << std::flush;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    std::ofstream fout(out_path);
    for (const auto& r : results) fout << r;
    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[DONE] " << n_cases << " cases evaluated in " << std::fixed << std::setprecision(2) << tot_s << "s.\n";
    return 0;
}
