// Fast Multi-Threaded 4CT Unavoidability Separator, Hypergraph Profiler & Certificate Emitter
//
// Supports:
//   - Arbitrary integer scale M (initial charge M * (6 - d))
//   - Arbitrary signed integer part weights w_p != 0 (push rules w_p > 0 and !open anti-rules w_p < 0)
//   - Exact Karp minimum-mean-cycle rational potential phi* on the 625-state 4-gram de Bruijn graph
//   - Zero-allocation in-place symbolic DFS across d = 5 .. max(17, d_tail)
//   - Exact per-config RotOcc hypergraph profiling (no cross-config subsumption masking!)
//   - Modes:
//       --mode sep      : Verify active set S; emit any violated max-depth leaves + all U killers
//       --mode profile  : Emit all max-depth positive leaves with |killers_in_S| <= K_thin (default 3)
//                         matched against ALL pool configs U, plus full 2-ball leaf state for rule synthesis
//       --mode degs D1,D2 : Fast check of specific degrees only (for millisecond rule side-effect screening)
//       --mode cert     : Emit full replayable certificates (cert_karp_tail.json + certs/cert_d*.jsonl)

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
};

struct Sub {
    Range sp;
    Range hat;
    std::vector<Range> fans;
};

struct Part {
    std::string tag;
    int n;
    int weight; // > 0 push, < 0 anti-rule (retention)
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
    std::map<int, int> dm;
    int priority;
};

static int config_priority(const Config& c) {
    if (c.source == "RSST_582") return (c.tier == "L") ? 0 : 1;
    if (c.source == "RSST_2o126_LEAN") return 2;
    if (c.source == "RSST_CMERGE") return 3;
    if (c.source == "SUPER_PATS44") return 4;
    if (c.source == "SUPER_NL51") return 5;
    return 6;
}

static void verify_config_self_rotok(const Config& c) {
    assert(c.m >= 1);
    for (int a = 0; a < c.m; ++a) {
        int g = (int)c.rot[a].size();
        assert(g == c.deg[a] && g >= 5);
        std::set<int> seen_i, seen_r;
        for (int k = 0; k < g; ++k) {
            const Slot& s = c.rot[a][k];
            if (s.kind == 0) {
                assert(0 <= s.val && s.val < c.m && s.val != a);
                seen_i.insert(s.val);
            } else {
                assert(0 <= s.val && s.val < c.ring);
                assert(seen_r.find(s.val) == seen_r.end());
                seen_r.insert(s.val);
            }
        }
        assert((int)seen_i.size() == (int)c.int_adj[a].size());
        for (int k = 0; k < g; ++k) {
            const Slot& s0 = c.rot[a][k];
            const Slot& s1 = c.rot[a][(k + 1) % g];
            if (s1.kind == 0 && s0.kind == 1) assert(c.ring_set[s1.val].count(s0.val) > 0);
            if (s0.kind == 0 && s1.kind == 1) assert(c.ring_set[s0.val].count(s1.val) > 0);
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
            if (sc > best_sc) {
                best_sc = sc;
                best = u;
            }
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
    int hub_w; // -1 for u, 0..d-1 for w_i
    int weight; // signed part weight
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
    // Deduplicate identical conditions on the same instance so rem_conds counts unique conditions!
    std::sort(conds.begin(), conds.end());
    conds.erase(std::unique(conds.begin(), conds.end()), conds.end());
    // Check self-contradictory conditions on the same variable within one instance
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

// Normalize signed-weight instances into unified upper-bound terms!
// In Window2Ball upper bound ub(u) = base + sum_{plus} w_plus * 1_alive - sum_{minus} w_minus * 1_sure:
//   - An incoming part with weight > 0 adds +w whenever ALIVE (may fire).
//   - An outgoing part with weight < 0 adds +|w| whenever ALIVE (may fire).
//   - An outgoing part with weight > 0 subtracts w ONLY when SURE (!open && conds_rem == 0).
//   - An incoming part with weight < 0 subtracts |w| ONLY when SURE (!open && conds_rem == 0).
//     (Note: if open == true on an incoming part with weight < 0, it can NEVER become sure, so omit it from minus!)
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

// --- Strict Global-Chirality rotOK (RotOcc) ---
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
            for (int v : {p1, qL, qR, p3, si}) {
                pos_in_Z[v] = (int)Z.size();
                Z.push_back(v);
            }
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
    auto uf_union = [&](int a, int b) {
        a = uf_find(uf_find, a);
        b = uf_find(uf_find, b);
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
                if (rc[k].kind == 0) {
                    first_i_pos = k;
                    first_i_nb = rc[k].val;
                    break;
                }
            }
            if (first_i_pos != -1) {
                int target = phi[first_i_nb];
                for (int idx = 0; idx < g; ++idx) {
                    if (rfa[idx] == target) {
                        int sh = ((idx - sg * first_i_pos) % g + g) % g;
                        cand_shifts.push_back(sh);
                    }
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
                        if (rho[r_idx] == -1) {
                            rho[r_idx] = fv;
                            added_rho.push_back({r_idx, -1});
                        } else if (rho[r_idx] != fv) {
                            ok = false;
                            break;
                        }
                    }
                }
                if (ok) {
                    shifts[a] = sh;
                    if (self(self, step + 1)) return true;
                }
                for (auto [ri, oldv] : added_rho) rho[ri] = oldv;
            }
            return false;
        };

        if (dfs_rot(dfs_rot, 0)) {
            out_sigma = sg;
            out_shifts = std::move(shifts);
            return true;
        }
    }
    return false;
}

struct EmbWitness {
    std::vector<std::pair<int, int>> req;
    int cfg_id;
    int priority;
    std::vector<int> phi;
    int sigma;
    std::vector<int> shifts;
};

// When cross_prune == false (used in sep/profile modes), every config keeps its own minimal reqs
// without masking other configs! When cross_prune == true (cert mode), keeps one witness per req.
static std::vector<EmbWitness> find_link_embeddings(
    const Window& W, const std::vector<Config>& cfgs, const std::set<int>& rel_vars, bool cross_prune) {
    std::vector<int> hosts;
    std::unordered_map<int, std::set<int>> host_degs;
    std::unordered_map<int, int> host_var;

    hosts.push_back(0);
    host_degs[0] = {W.d};
    for (int i = 0; i < W.d; ++i) {
        if (W.link[i] <= 8) {
            hosts.push_back(1 + i);
            host_degs[1 + i] = {W.link[i]};
        }
        int sv = 1 + W.d + i;
        int sc = 100 + i;
        if (rel_vars.count(sc)) {
            hosts.push_back(sv);
            host_degs[sv] = {5, 6, 7, 8};
            host_var[sv] = sc;
        }
        int k = npriv(W.link[i]);
        for (int j = 1; j <= k; ++j) {
            if (W.link[i] >= 9 && j == 2) continue;
            int pv = 1 + 2 * W.d + 3 * i + (j - 1);
            int pc = 200 + 3 * i + (j - 1);
            if (rel_vars.count(pc)) {
                hosts.push_back(pv);
                host_degs[pv] = {5, 6, 7, 8};
                host_var[pv] = pc;
            }
        }
    }

    std::unordered_map<int, std::set<int>> adj_set;
    for (int h : hosts) adj_set[h] = {};
    auto add_e = [&](int a, int b) {
        if (a != b && host_degs.count(a) && host_degs.count(b)) {
            adj_set[a].insert(b);
            adj_set[b].insert(a);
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

    if (cross_prune) {
        std::map<std::vector<std::pair<int, int>>, EmbWitness> best_by_req;
        for (const auto& cfg : cfgs) {
            if (cfg.m > (int)hosts.size()) continue;
            bool deg_ok = true;
            for (auto [dg, cnt] : cfg.dm) if (hc[dg] < cnt) { deg_ok = false; break; }
            if (!deg_ok) continue;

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
                    auto it_b = best_by_req.find(req);
                    if (it_b != best_by_req.end() &&
                        std::make_pair(it_b->second.priority, it_b->second.cfg_id) <=
                        std::make_pair(cfg.priority, cfg.id)) return;
                    int sg = 0;
                    std::vector<int> shifts;
                    if (check_rot_ok(W.d, W.link, cfg, phi, sg, shifts)) {
                        best_by_req[req] = EmbWitness{req, cfg.id, cfg.priority, phi, sg, std::move(shifts)};
                    }
                    return;
                }
                int x = cfg.order[k];
                int anchor_nb = -1;
                for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                    int y = cfg.order[prev_idx];
                    if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y)) {
                        anchor_nb = y;
                        break;
                    }
                }
                const std::vector<int>& cands = (anchor_nb == -1) ? hosts : adj_vec[phi[anchor_nb]];
                for (int t : cands) {
                    if (used_h.count(t) || !host_degs[t].count(cfg.deg[x])) continue;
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
                    self(self, k + 1);
                    used_h.erase(t);
                    phi[x] = -1;
                }
            };
            rec(rec, 0);
        }
        std::vector<EmbWitness> raw, keep;
        for (auto& [rq, ew] : best_by_req) raw.push_back(std::move(ew));
        std::sort(raw.begin(), raw.end(), [](const EmbWitness& a, const EmbWitness& b) {
            if (a.req.size() != b.req.size()) return a.req.size() < b.req.size();
            if (a.priority != b.priority) return a.priority < b.priority;
            return a.cfg_id < b.cfg_id;
        });
        for (auto& ew : raw) {
            bool sub = false;
            for (const auto& kw : keep) {
                if (std::includes(ew.req.begin(), ew.req.end(), kw.req.begin(), kw.req.end())) {
                    sub = true; break;
                }
            }
            if (!sub) keep.push_back(std::move(ew));
        }
        return keep;
    }

    // Per-config minimal reqs (NO cross-config pruning!)
    std::vector<EmbWitness> all_out;
    for (const auto& cfg : cfgs) {
        if (cfg.m > (int)hosts.size()) continue;
        bool deg_ok = true;
        for (auto [dg, cnt] : cfg.dm) if (hc[dg] < cnt) { deg_ok = false; break; }
        if (!deg_ok) continue;

        std::map<std::vector<std::pair<int, int>>, EmbWitness> cfg_reqs;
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
                int sg = 0;
                std::vector<int> shifts;
                if (check_rot_ok(W.d, W.link, cfg, phi, sg, shifts)) {
                    cfg_reqs[req] = EmbWitness{req, cfg.id, cfg.priority, phi, sg, std::move(shifts)};
                }
                return;
            }
            int x = cfg.order[k];
            int anchor_nb = -1;
            for (int prev_idx = 0; prev_idx < k; ++prev_idx) {
                int y = cfg.order[prev_idx];
                if (std::binary_search(cfg.int_adj[x].begin(), cfg.int_adj[x].end(), y)) {
                    anchor_nb = y;
                    break;
                }
            }
            const std::vector<int>& cands = (anchor_nb == -1) ? hosts : adj_vec[phi[anchor_nb]];
            for (int t : cands) {
                if (used_h.count(t) || !host_degs[t].count(cfg.deg[x])) continue;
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
                self(self, k + 1);
                used_h.erase(t);
                phi[x] = -1;
            }
        };
        rec(rec, 0);

        std::vector<EmbWitness> craw;
        for (auto& [rq, ew] : cfg_reqs) craw.push_back(std::move(ew));
        std::sort(craw.begin(), craw.end(), [](const EmbWitness& a, const EmbWitness& b) {
            return a.req.size() < b.req.size();
        });
        std::vector<EmbWitness> ckeep;
        for (auto& ew : craw) {
            bool sub = false;
            for (const auto& kw : ckeep) {
                if (std::includes(ew.req.begin(), ew.req.end(), kw.req.begin(), kw.req.end())) {
                    sub = true; break;
                }
            }
            if (!sub) ckeep.push_back(std::move(ew));
        }
        for (auto& ew : ckeep) all_out.push_back(std::move(ew));
    }
    return all_out;
}

static std::tuple<int, int, int> site_key(int c) {
    if (c < 200) return {c - 100, 0, 0};
    return {(c - 200) / 3, 1, (c - 200) % 3};
}

static std::vector<std::vector<int>> classes_of(int v, const std::vector<Inst>& allc) {
    std::vector<std::pair<int, int>> ts;
    for (const auto& inst : allc) {
        for (const auto& cd : inst.conds) {
            if (cd.var_code == v) ts.push_back({cd.lo, cd.hi});
        }
    }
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

// --- Signed-weight 5-gram maxsat & Exact Karp Minimum-Mean-Cycle Potential ---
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

    std::vector<int> dead_p(plus_w2.size(), 0);
    std::vector<int> dead_m(minus_w2.size(), 0);
    std::vector<int> rem_m(minus_w2.size(), 0);
    int init_sure_m = 0;
    for (int t = 0; t < (int)minus_w2.size(); ++t) {
        rem_m[t] = (int)minus_w2[t].conds.size();
        if (rem_m[t] == 0) init_sure_m += minus_w2[t].weight;
    }

    int best = -1000000000;
    auto rec = [&](auto& self, int k, int cur_p, int cur_sure_m) -> void {
        if (cur_p - cur_sure_m <= best) return;
        if (k == nv) {
            best = cur_p - cur_sure_m;
            return;
        }
        for (int val : {5, 6, 7, 8, 9}) {
            int np = cur_p, nm = cur_sure_m;
            for (auto [t, lo, hi] : by_p[k]) {
                if (!(lo <= val && val <= hi)) {
                    if (dead_p[t] == 0) np -= plus_w2[t].weight;
                    dead_p[t]++;
                }
            }
            for (auto [t, lo, hi] : by_m[k]) {
                if (lo <= val && val <= hi) {
                    rem_m[t]--;
                    if (rem_m[t] == 0 && dead_m[t] == 0) nm += minus_w2[t].weight;
                } else {
                    dead_m[t]++;
                }
            }
            self(self, k + 1, np, nm);
            for (auto [t, lo, hi] : by_p[k]) {
                if (!(lo <= val && val <= hi)) dead_p[t]--;
            }
            for (auto [t, lo, hi] : by_m[k]) {
                if (lo <= val && val <= hi) rem_m[t]++;
                else dead_m[t]--;
            }
        }
    };
    rec(rec, 0, init_p, init_sure_m);
    return (best == -1000000000) ? 0 : best;
}

struct KarpResult {
    int CP[5][5][5][5][5];
    int max_cp;
    long long P_num; // reduced numerator of lambda*
    long long Q_den; // reduced denominator of lambda*
    long long Phi[625]; // integer potential so Q*CP + Phi[y] - Phi[x] <= P
    long long E_shift[5][5][5][5][5]; // Q*CP + Phi[y] - Phi[x] <= P
    long long emax_center[10];
    long long emax_all;
    int tail_d0; // smallest d >= 9 such that scale_M*(6 - d)*Q + P*d <= 0 for all d >= tail_d0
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

    // Karp's exact max-mean-cycle DP on 625-vertex 4-gram de Bruijn graph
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
        // Compute min_{0 <= k < N} (dp[N][v] - dp[k][v]) / (N - k)
        long long min_p = 0, min_q = 1;
        bool has_k = false;
        for (int k = 0; k < N; ++k) {
            if (dp[k][v] == NEG_INF) continue;
            long long p = dp[N][v] - dp[k][v];
            long long q = N - k;
            if (!has_k || p * min_q < min_p * q) {
                min_p = p;
                min_q = q;
                has_k = true;
            }
        }
        if (has_k && (!has_v || min_p * best_Q > best_P * min_q)) {
            best_P = min_p;
            best_Q = min_q;
            has_v = true;
        }
    }
    long long g = std::gcd(std::abs(best_P), best_Q);
    kr.P_num = best_P / g;
    kr.Q_den = best_Q / g;

    // Bellman-Ford for exact integer potential Phi: dist[y] = max(dist[y], dist[x] + Q*W - P)
    std::vector<long long> dist(N, 0);
    for (int iter = 0; iter <= N; ++iter) {
        bool changed = false;
        for (int x = 0; x < N; ++x) {
            int a = (x / 125) % 5, b = (x / 25) % 5, c = (x / 5) % 5, d = x % 5;
            for (int e = 0; e < 5; ++e) {
                int y = b * 125 + c * 25 + d * 5 + e;
                long long wp = kr.Q_den * (long long)kr.CP[a][b][c][d][e] - kr.P_num;
                if (dist[x] + wp > dist[y]) {
                    assert(iter < N && "Positive cycle in Bellman-Ford despite Karp optimum!");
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
        int x = a * 125 + b * 25 + c * 5 + d;
        int y = b * 125 + c * 25 + d * 5 + e;
        long long es = kr.Q_den * (long long)kr.CP[a][b][c][d][e] + kr.Phi[y] - kr.Phi[x];
        assert(es <= kr.P_num);
        kr.E_shift[a][b][c][d][e] = es;
        kr.emax_center[c + 5] = std::max(kr.emax_center[c + 5], es);
        kr.emax_all = std::max(kr.emax_all, es);
    }

    // Compute tail_d0: need scale_M * (6 - d) * Q + P * d <= 0 <=> (scale_M * Q - P) * d >= 6 * scale_M * Q
    long long denom = (long long)scale_M * kr.Q_den - kr.P_num;
    if (denom <= 0) {
        kr.tail_d0 = 999999; // Tail does NOT close!
    } else {
        long long numer = 6LL * scale_M * kr.Q_den;
        kr.tail_d0 = (int)((numer + denom - 1) / denom);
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
        if (k == d) {
            if (is_dihedral_canon(cur)) out.push_back(cur);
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

static std::vector<std::vector<int>> gen_cplus_words_karp(int d, int scale_M, const KarpResult& kr) {
    std::vector<std::vector<int>> out;
    long long base_Q = (long long)scale_M * (6 - d) * kr.Q_den;
    std::vector<int> L(d, 0);
    auto partial_bound = [&](int k) {
        long long s = base_Q;
        for (int i = 0; i < d; ++i) {
            if (i - 2 >= 0 && i + 2 <= k - 1) {
                s += kr.E_shift[L[i - 2] - 5][L[i - 1] - 5][L[i] - 5][L[i + 1] - 5][L[i + 2] - 5];
            } else if (i <= k - 1) {
                s += kr.emax_center[L[i]];
            } else {
                s += kr.emax_all;
            }
        }
        return s;
    };
    auto rec = [&](auto& self, int k) -> void {
        if (k == d) {
            if (!is_dihedral_canon(L)) return;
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

static std::string link_str(const std::vector<int>& link) {
    std::string s;
    s.reserve(link.size());
    for (int x : link) s.push_back(char('0' + x));
    return s;
}

// --- Zero-Allocation In-Place Symbolic DFS ---
struct PreparedDFS {
    int base;
    int nv;
    std::vector<int> vars;
    std::vector<std::vector<std::vector<int>>> classes; // classes[depth][branch_idx]
    std::vector<int> w_plus, w_minus;
    int init_plus_sum = 0;
    int init_sure_minus_sum = 0;
    std::vector<int> init_rem_minus;
    // Per-(depth, branch_idx) transitions:
    //   killed_plus[depth][b] : indices t in plus_terms falsified on class b
    //   sat_minus[depth][b]   : indices t in minus_terms whose condition on vars[depth] is satisfied on class b
    //   killed_minus[depth][b]: indices t in minus_terms falsified on class b
    std::vector<std::vector<std::vector<int>>> killed_plus, sat_minus, killed_minus;

    PreparedDFS(int base_, const std::vector<Inst>& plus_t, const std::vector<Inst>& minus_t) : base(base_) {
        std::vector<Inst> allc = plus_t;
        allc.insert(allc.end(), minus_t.begin(), minus_t.end());
        std::set<int> rel_set;
        for (const auto& I : allc) for (const auto& cd : I.conds) rel_set.insert(cd.var_code);
        vars.assign(rel_set.begin(), rel_set.end());
        std::sort(vars.begin(), vars.end(), [](int a, int b) { return site_key(a) < site_key(b); });
        nv = (int)vars.size();
        std::unordered_map<int, int> vpos;
        for (int k = 0; k < nv; ++k) vpos[vars[k]] = k;

        classes.resize(nv);
        killed_plus.resize(nv);
        sat_minus.resize(nv);
        killed_minus.resize(nv);
        for (int k = 0; k < nv; ++k) {
            classes[k] = classes_of(vars[k], allc);
            int nb = (int)classes[k].size();
            killed_plus[k].resize(nb);
            sat_minus[k].resize(nb);
            killed_minus[k].resize(nb);
        }

        w_plus.resize(plus_t.size());
        for (size_t t = 0; t < plus_t.size(); ++t) {
            w_plus[t] = plus_t[t].weight;
            init_plus_sum += w_plus[t];
            for (const auto& cd : plus_t[t].conds) {
                int k = vpos.at(cd.var_code);
                for (int b = 0; b < (int)classes[k].size(); ++b) {
                    int rep = classes[k][b][0];
                    if (!(cd.lo <= rep && rep <= cd.hi)) killed_plus[k][b].push_back((int)t);
                }
            }
        }

        w_minus.resize(minus_t.size());
        init_rem_minus.resize(minus_t.size());
        for (size_t t = 0; t < minus_t.size(); ++t) {
            w_minus[t] = minus_t[t].weight;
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
    int nr;
    std::vector<int> cfg_of;
    std::vector<int> init_rem;
    std::vector<std::vector<std::vector<int>>> sat_req, killed_req;

    PreparedReqs(const PreparedDFS& pd, const std::vector<EmbWitness>& cands) {
        nr = (int)cands.size();
        cfg_of.resize(nr);
        init_rem.resize(nr);
        std::unordered_map<int, int> vpos;
        for (int k = 0; k < pd.nv; ++k) vpos[pd.vars[k]] = k;

        sat_req.resize(pd.nv);
        killed_req.resize(pd.nv);
        for (int k = 0; k < pd.nv; ++k) {
            int nb = (int)pd.classes[k].size();
            sat_req[k].resize(nb);
            killed_req[k].resize(nb);
        }

        for (int r = 0; r < nr; ++r) {
            cfg_of[r] = cands[r].cfg_id;
            init_rem[r] = (int)cands[r].req.size();
            for (auto [vc, deg_req] : cands[r].req) {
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

struct LeafRecord {
    int d;
    std::string link;
    int ub;
    std::vector<std::pair<int, std::vector<int>>> var_classes; // (var_code, class_vec)
    std::vector<int> killers_S;
    std::vector<int> killers_U;
};


#include <array>
#include <cstdint>
#include <deque>
#include <memory>

struct CompactWitness {
    int cfg_id;
    std::vector<std::pair<int, int>> req;
};

struct EmbCache {
    static constexpr int N_SHARDS = 256;
    struct Shard {
        std::mutex mtx;
        std::unordered_map<std::string, std::shared_ptr<const std::vector<CompactWitness>>> map;
    };
    std::array<Shard, N_SHARDS> shards;
    std::atomic<long long> hits{0}, misses{0};

    static std::string make_key(int d, const std::vector<int>& link) {
        std::string k;
        k.reserve(1 + d);
        k.push_back(char(d));
        for (int x : link) k.push_back(char(x));
        return k;
    }

    std::shared_ptr<const std::vector<CompactWitness>> get_or_build(
        const Window& W, const std::vector<Config>& active_cfgs) {
        std::string key = make_key(W.d, W.link);
        size_t h = std::hash<std::string>{}(key) & (N_SHARDS - 1);
        {
            std::lock_guard<std::mutex> lk(shards[h].mtx);
            auto it = shards[h].map.find(key);
            if (it != shards[h].map.end()) {
                hits.fetch_add(1, std::memory_order_relaxed);
                return it->second;
            }
        }
        misses.fetch_add(1, std::memory_order_relaxed);
        std::set<int> full_rel;
        for (int i = 0; i < W.d; ++i) {
            full_rel.insert(100 + i);
            int kp = npriv(W.link[i]);
            for (int j = 1; j <= kp; ++j) {
                if (W.link[i] >= 9 && j == 2) continue;
                full_rel.insert(200 + 3 * i + (j - 1));
            }
        }
        auto raw = find_link_embeddings(W, active_cfgs, full_rel, false);
        auto vec = std::make_shared<std::vector<CompactWitness>>();
        vec->reserve(raw.size());
        for (auto& ew : raw) {
            vec->push_back({ew.cfg_id, std::move(ew.req)});
        }
        std::lock_guard<std::mutex> lk(shards[h].mtx);
        auto [it, inserted] = shards[h].map.emplace(std::move(key), std::move(vec));
        return it->second;
    }
};

struct CachedReqs {
    int nr = 0;
    std::vector<int> cfg_of;
    std::vector<int> init_rem;
    std::vector<std::vector<std::vector<int>>> sat_req, killed_req;

    CachedReqs(const PreparedDFS& pd, const std::vector<CompactWitness>& full_cands) {
        std::array<uint8_t, 512> in_rel{};
        std::set<int> big_rel;
        for (int vc : pd.vars) {
            if (0 <= vc && vc < 512) in_rel[vc] = 1;
            else big_rel.insert(vc);
        }
        std::vector<const CompactWitness*> kept;
        kept.reserve(full_cands.size());
        for (const auto& cw : full_cands) {
            bool ok = true;
            for (const auto& [vc, dg] : cw.req) {
                if (0 <= vc && vc < 512) {
                    if (!in_rel[vc]) { ok = false; break; }
                } else if (!big_rel.count(vc)) {
                    ok = false; break;
                }
            }
            if (ok) kept.push_back(&cw);
        }

        nr = (int)kept.size();
        cfg_of.resize(nr);
        init_rem.resize(nr);
        int vpos[512];
        std::fill(std::begin(vpos), std::end(vpos), -1);
        std::unordered_map<int, int> big_vpos;
        for (int k = 0; k < pd.nv; ++k) {
            if (0 <= pd.vars[k] && pd.vars[k] < 512) vpos[pd.vars[k]] = k;
            else big_vpos[pd.vars[k]] = k;
        }

        sat_req.resize(pd.nv);
        killed_req.resize(pd.nv);
        for (int k = 0; k < pd.nv; ++k) {
            int nb = (int)pd.classes[k].size();
            sat_req[k].resize(nb);
            killed_req[k].resize(nb);
        }

        for (int r = 0; r < nr; ++r) {
            cfg_of[r] = kept[r]->cfg_id;
            init_rem[r] = (int)kept[r]->req.size();
            for (const auto& [vc, deg_req] : kept[r]->req) {
                int k = (0 <= vc && vc < 512) ? vpos[vc] : big_vpos.at(vc);
                for (int b = 0; b < (int)pd.classes[k].size(); ++b) {
                    const auto& S = pd.classes[k][b];
                    if (S.size() == 1 && S[0] == deg_req) sat_req[k][b].push_back(r);
                    else killed_req[k][b].push_back(r);
                }
            }
        }
    }
};

struct TermSig {
    bool is_plus;
    int weight;
    bool open;
    std::vector<Cond> conds;
    bool operator<(const TermSig& o) const {
        return std::tie(is_plus, weight, open, conds) < std::tie(o.is_plus, o.weight, o.open, o.conds);
    }
    bool operator==(const TermSig& o) const {
        return std::tie(is_plus, weight, open, conds) == std::tie(o.is_plus, o.weight, o.open, o.conds);
    }
};

static void collect_subset_terms(const Window& W, const std::vector<Part>& parts,
                                 const std::vector<int>& part_idxs, std::vector<TermSig>& out) {
    out.clear();
    for (int pidx : part_idxs) {
        const Part& p = parts[pidx];
        if (p.weight == 0) continue;
        if (5 <= W.d && W.d <= 8 && p.n == W.d) {
            for (int a = 0; a < W.d; ++a) {
                Inst inst;
                if (fit_part(W, 0, p, a, inst)) {
                    assert(!inst.open);
                    if (p.weight > 0) {
                        out.push_back({false, p.weight, false, std::move(inst.conds)});
                    } else {
                        out.push_back({true, -p.weight, false, std::move(inst.conds)});
                    }
                }
            }
        }
        for (int i = 0; i < W.d; ++i) {
            int L = W.link[i];
            if (L <= 8 && p.n == L) {
                Inst inst;
                if (fit_part(W, 1 + i, p, L - 2, inst)) {
                    if (p.weight > 0) {
                        out.push_back({true, p.weight, inst.open, std::move(inst.conds)});
                    } else if (!inst.open) {
                        out.push_back({false, -p.weight, false, std::move(inst.conds)});
                    }
                }
            }
        }
    }
    std::sort(out.begin(), out.end());
}

static bool same_dirty_terms(const Window& W, const std::vector<Part>& cur_parts,
                             const std::vector<Part>& cand_parts, const std::vector<int>& dirty_idxs) {
    std::vector<TermSig> s_cur, s_cand;
    collect_subset_terms(W, cur_parts, dirty_idxs, s_cur);
    collect_subset_terms(W, cand_parts, dirty_idxs, s_cand);
    return s_cur == s_cand;
}

static bool check_single_word(const Window& W, int scale_M, const std::vector<Part>& parts,
                              const std::vector<Config>& active_cfgs, EmbCache& cache,
                              const std::atomic<bool>* ext_abort = nullptr) {
    std::vector<Inst> plus_t, minus_t;
    build_ub_terms(W, parts, plus_t, minus_t);
    int base = scale_M * (6 - W.d);
    int init_p = 0, init_m = 0;
    for (const auto& x : plus_t) init_p += x.weight;
    for (const auto& x : minus_t) if (x.conds.empty()) init_m += x.weight;
    if (base + init_p - init_m <= 0) return true; // safe

    PreparedDFS pd(base, plus_t, minus_t);
    auto full_cands = cache.get_or_build(W, active_cfgs);
    CachedReqs pr_S(pd, *full_cands);

    std::vector<int> dead_p(plus_t.size(), 0), dead_m(minus_t.size(), 0);
    std::vector<int> rem_m = pd.init_rem_minus;
    std::vector<int> dead_r(pr_S.nr, 0), rem_r = pr_S.init_rem;
    bool violated = false;

    auto dfs = [&](auto& self, int depth, int cur_p, int cur_m) -> void {
        if (violated || (ext_abort && ext_abort->load(std::memory_order_relaxed))) return;
        int ub = base + cur_p - cur_m;
        if (ub <= 0) return;

        for (int r = 0; r < pr_S.nr; ++r) {
            if (dead_r[r] == 0 && rem_r[r] == 0) return;
        }
        if (depth == pd.nv) {
            violated = true;
            return;
        }
        int nb = (int)pd.classes[depth].size();
        for (int b = 0; b < nb; ++b) {
            int np = cur_p, nm = cur_m;
            for (int t : pd.killed_plus[depth][b]) {
                if (dead_p[t] == 0) np -= pd.w_plus[t];
                dead_p[t]++;
            }
            for (int t : pd.sat_minus[depth][b]) {
                rem_m[t]--;
                if (rem_m[t] == 0 && dead_m[t] == 0) nm += pd.w_minus[t];
            }
            for (int t : pd.killed_minus[depth][b]) dead_m[t]++;
            for (int r : pr_S.sat_req[depth][b]) rem_r[r]--;
            for (int r : pr_S.killed_req[depth][b]) dead_r[r]++;

            self(self, depth + 1, np, nm);

            for (int t : pd.killed_plus[depth][b]) dead_p[t]--;
            for (int t : pd.sat_minus[depth][b]) rem_m[t]++;
            for (int t : pd.killed_minus[depth][b]) dead_m[t]--;
            for (int r : pr_S.sat_req[depth][b]) rem_r[r]++;
            for (int r : pr_S.killed_req[depth][b]) dead_r[r]--;

            if (violated || (ext_abort && ext_abort->load(std::memory_order_relaxed))) return;
        }
    };
    dfs(dfs, 0, pd.init_plus_sum, pd.init_sure_minus_sum);
    return !violated;
}

static bool same_kr(const KarpResult& a, const KarpResult& b) {
    if (a.P_num != b.P_num || a.Q_den != b.Q_den || a.tail_d0 != b.tail_d0) return false;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            for (int k = 0; k < 5; ++k)
                for (int l = 0; l < 5; ++l)
                    for (int m = 0; m < 5; ++m)
                        if (a.CP[i][j][k][l][m] != b.CP[i][j][k][l][m] ||
                            a.E_shift[i][j][k][l][m] != b.E_shift[i][j][k][l][m]) return false;
    return true;
}

static bool word_is_karp_cplus(int d, const std::vector<int>& L, int scale_M, const KarpResult& kr) {
    long long cyc = (long long)scale_M * (6 - d);
    for (int i = 0; i < d; ++i) {
        cyc += kr.CP[L[(i + d - 2) % d] - 5][L[(i + d - 1) % d] - 5][L[i] - 5]
                    [L[(i + 1) % d] - 5][L[(i + 2) % d] - 5];
    }
    return cyc > 0;
}

struct Verifier {
    int scale_M;
    int n_threads;
    const std::vector<Config>& active_cfgs;
    EmbCache& cache;
    std::vector<std::vector<Window>> small_windows; // d = 5..8
    std::map<int, std::vector<Window>> cur_karp_windows; // d >= 9 for current cur_kr
    std::deque<std::pair<int, std::vector<int>>> hot_words;
    std::mutex hot_mtx;

    long long checks_total = 0;
    long long karp_rejects = 0;
    long long hot_rejects = 0;
    long long dfs_rejects = 0;
    long long full_passes = 0;
    std::atomic<long long> dirty_skipped{0};
    std::atomic<long long> words_checked{0};

    Verifier(int scale_M_, int n_threads_, const std::vector<Config>& active_cfgs_, EmbCache& cache_)
        : scale_M(scale_M_), n_threads(n_threads_), active_cfgs(active_cfgs_), cache(cache_), small_windows(9) {
        for (int d = 5; d <= 8; ++d) {
            auto words = gen_canon_links_small(d);
            small_windows[d].reserve(words.size());
            for (const auto& w : words) small_windows[d].emplace_back(d, w);
        }
    }

    void init_karp_windows(const KarpResult& kr) {
        cur_karp_windows.clear();
        int d_max = std::max(17, kr.tail_d0);
        for (int d = 9; d <= d_max; ++d) {
            auto words = gen_cplus_words_karp(d, scale_M, kr);
            if (words.empty()) continue;
            auto& vec = cur_karp_windows[d];
            vec.reserve(words.size());
            for (const auto& w : words) vec.emplace_back(d, w);
        }
    }

    void add_hot(int d, const std::vector<int>& link) {
        std::lock_guard<std::mutex> lk(hot_mtx);
        for (auto it = hot_words.begin(); it != hot_words.end(); ++it) {
            if (it->first == d && it->second == link) {
                auto item = std::move(*it);
                hot_words.erase(it);
                hot_words.push_front(std::move(item));
                return;
            }
        }
        hot_words.push_front({d, link});
        if (hot_words.size() > 512) hot_words.pop_back();
    }

    static bool touches_mask(int d, const std::vector<int>& link, uint32_t h_mask) {
        if (d < 32 && ((h_mask >> d) & 1U)) return true;
        for (int v : link) if (v < 32 && ((h_mask >> v) & 1U)) return true;
        return false;
    }

    bool verify(const std::vector<Part>& cur_parts, const std::vector<Part>& cand_parts,
                const KarpResult& cur_kr, uint32_t h_mask, const std::vector<int>& dirty_idxs,
                KarpResult& out_kr, bool force_all = false) {
        checks_total++;
        out_kr = solve_karp_potential(scale_M, cand_parts);
        if (out_kr.tail_d0 > 30 || out_kr.P_num >= (long long)scale_M * out_kr.Q_den) {
            karp_rejects++;
            return false;
        }
        bool kr_eq = (!force_all && same_kr(cur_kr, out_kr));

        // 1. Check hot counterexamples first
        if (!hot_words.empty()) {
            std::vector<std::pair<int, std::vector<int>>> hw_snap;
            {
                std::lock_guard<std::mutex> lk(hot_mtx);
                hw_snap.assign(hot_words.begin(), hot_words.end());
            }
            for (const auto& [hd, hlink] : hw_snap) {
                if (kr_eq && !touches_mask(hd, hlink, h_mask)) continue;
                if (hd >= 9 && !word_is_karp_cplus(hd, hlink, scale_M, out_kr)) continue;
                Window W(hd, hlink);
                if (!force_all && (hd <= 8 || kr_eq) && same_dirty_terms(W, cur_parts, cand_parts, dirty_idxs)) {
                    continue;
                }
                words_checked.fetch_add(1, std::memory_order_relaxed);
                if (!check_single_word(W, scale_M, cand_parts, active_cfgs, cache, nullptr)) {
                    add_hot(hd, hlink);
                    hot_rejects++;
                    return false;
                }
            }
        }

        // Build Karp windows if kr changed (or force_all)
        int d_max = std::max(17, out_kr.tail_d0);
        std::map<int, std::vector<Window>> temp_karp_windows;
        if (!kr_eq) {
            for (int d = 9; d <= d_max; ++d) {
                auto words = gen_cplus_words_karp(d, scale_M, out_kr);
                if (words.empty()) continue;
                auto& vec = temp_karp_windows[d];
                vec.reserve(words.size());
                for (const auto& w : words) vec.emplace_back(d, w);
            }
        }

        // 2. Check all degrees d = 5 .. d_max (dirty hubs first among 5..8, then remaining 5..8, then 9..d_max)
        std::vector<int> deg_order;
        for (int d = 5; d <= 8; ++d) if ((h_mask >> d) & 1U) deg_order.push_back(d);
        for (int d = 5; d <= 8; ++d) if (!((h_mask >> d) & 1U)) deg_order.push_back(d);
        for (int d = 9; d <= d_max; ++d) deg_order.push_back(d);

        for (int d : deg_order) {
            const std::vector<Window>* wlist = nullptr;
            if (d <= 8) {
                wlist = &small_windows[d];
            } else {
                const auto& kmap = kr_eq ? cur_karp_windows : temp_karp_windows;
                auto it = kmap.find(d);
                if (it == kmap.end() || it->second.empty()) continue;
                wlist = &it->second;
            }
            int nw = (int)wlist->size();
            if (nw == 0) continue;

            std::atomic<int> next_idx{0};
            std::atomic<bool> failed{false};
            int fail_idx = -1;
            std::mutex fail_mtx;

            int nt = std::min(n_threads, nw);
            std::vector<std::thread> threads;
            threads.reserve(nt);
            for (int ti = 0; ti < nt; ++ti) {
                threads.emplace_back([&]() {
                    std::vector<TermSig> s_cur, s_cand;
                    while (!failed.load(std::memory_order_relaxed)) {
                        int idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                        if (idx >= nw) break;
                        const Window& W = (*wlist)[idx];
                        if (!force_all && (d <= 8 || kr_eq)) {
                            if (!touches_mask(W.d, W.link, h_mask)) {
                                dirty_skipped.fetch_add(1, std::memory_order_relaxed);
                                continue;
                            }
                            collect_subset_terms(W, cur_parts, dirty_idxs, s_cur);
                            collect_subset_terms(W, cand_parts, dirty_idxs, s_cand);
                            if (s_cur == s_cand) {
                                dirty_skipped.fetch_add(1, std::memory_order_relaxed);
                                continue;
                            }
                        }
                        words_checked.fetch_add(1, std::memory_order_relaxed);
                        if (!check_single_word(W, scale_M, cand_parts, active_cfgs, cache, &failed)) {
                            std::lock_guard<std::mutex> lk(fail_mtx);
                            if (!failed.load()) {
                                failed.store(true);
                                fail_idx = idx;
                            }
                            return;
                        }
                    }
                });
            }
            for (auto& th : threads) th.join();
            if (failed.load()) {
                if (fail_idx >= 0) add_hot(d, (*wlist)[fail_idx].link);
                dfs_rejects++;
                return false;
            }
        }
        if (!kr_eq) {
            cur_karp_windows = std::move(temp_karp_windows);
        }
        full_passes++;
        return true;
    }
};

// --- Rule Cleaning & Mirror-Class Orbit Extraction ---
static void clean_part(Part& p) {
    for (auto& sb : p.subs) {
        if (!sb.fans.empty()) {
            bool all_full = true;
            for (const auto& f : sb.fans) if (!f.is_full()) { all_full = false; break; }
            if (all_full) sb.fans.clear();
        }
    }
}

using SlotKey = std::tuple<int, std::vector<std::tuple<int, int, int, int, std::vector<std::pair<int, int>>>>>;
static SlotKey part_slot_key(const Part& p) {
    std::vector<std::tuple<int, int, int, int, std::vector<std::pair<int, int>>>> v;
    v.reserve(p.n);
    for (const auto& sb : p.subs) {
        std::vector<std::pair<int, int>> fs;
        for (const auto& f : sb.fans) fs.push_back({f.lo, f.hi});
        v.emplace_back(sb.sp.lo, sb.sp.hi, sb.hat.lo, sb.hat.hi, std::move(fs));
    }
    return {p.n, std::move(v)};
}

static Part mirror_part_geom(const Part& p) {
    Part mp = p;
    int n = p.n;
    for (int k = 0; k < n; ++k) {
        int sk = (4 - k + n * 10) % n;
        int hk = (5 - k + n * 10) % n;
        mp.subs[k].sp = p.subs[sk].sp;
        mp.subs[k].hat = p.subs[hk].hat;
        mp.subs[k].fans = p.subs[sk].fans;
        std::reverse(mp.subs[k].fans.begin(), mp.subs[k].fans.end());
    }
    clean_part(mp);
    return mp;
}

struct MirrorClass {
    int p1 = -1;
    int p2 = -1;
};

static std::vector<MirrorClass> build_mirror_classes(const std::vector<Part>& parts) {
    int np = (int)parts.size();
    std::map<std::pair<SlotKey, int>, std::vector<int>> by_key;
    for (int i = 0; i < np; ++i) {
        Part cp = parts[i];
        clean_part(cp);
        by_key[{part_slot_key(cp), cp.weight}].push_back(i);
    }
    std::vector<bool> used(np, false);
    std::vector<MirrorClass> classes;
    for (int i = 0; i < np; ++i) {
        if (used[i]) continue;
        Part mp = mirror_part_geom(parts[i]);
        auto mk = std::make_pair(part_slot_key(mp), mp.weight);
        if (mk == std::make_pair(part_slot_key(parts[i]), parts[i].weight) && by_key[mk].size() % 2 == 1) {
            used[i] = true;
            classes.push_back({i, -1});
        } else {
            auto& vec = by_key[mk];
            int j = -1;
            for (int cand : vec) {
                if (!used[cand] && cand != i) { j = cand; break; }
            }
            if (j == -1 && mk == std::make_pair(part_slot_key(parts[i]), parts[i].weight)) {
                used[i] = true;
                classes.push_back({i, -1});
            } else {
                assert(j != -1 && "Input rules must be mirror-closed!");
                used[i] = true;
                used[j] = true;
                classes.push_back({i, j});
            }
        }
    }
    return classes;
}

struct Coord {
    int pidx;
    int kind; // 0=fan, 1=hat, 2=sp
    int j;
    int k;
};

struct Orbit {
    int h;
    int w;
    int kind; // 0=fan, 1=hat, 2=sp
    Range iv;
    std::vector<Coord> coords;
};

static std::vector<Orbit> extract_orbits(const std::vector<Part>& parts, const std::vector<MirrorClass>& classes) {
    std::vector<Orbit> out;
    for (const auto& mc : classes) {
        int idx0 = mc.p1;
        bool is_self = (mc.p2 == -1);
        const Part& p0 = parts[idx0];
        int h = p0.n;
        std::set<std::tuple<int, int, int>> seen;
        for (int j = 0; j < h; ++j) {
            const Sub& sb = p0.subs[j];
            if (!sb.fans.empty()) {
                int nf = (int)sb.fans.size();
                int mj = (4 - j + h * 10) % h;
                for (int k = 0; k < nf; ++k) {
                    if (!sb.fans[k].is_full() && !seen.count({0, j, k})) {
                        int mk = nf - 1 - k;
                        std::vector<Coord> coords;
                        if (is_self) {
                            seen.insert({0, j, k});
                            seen.insert({0, mj, mk});
                            coords.push_back({idx0, 0, j, k});
                            if (!(j == mj && k == mk)) coords.push_back({idx0, 0, mj, mk});
                        } else {
                            seen.insert({0, j, k});
                            coords.push_back({mc.p1, 0, j, k});
                            coords.push_back({mc.p2, 0, mj, mk});
                        }
                        out.push_back({h, p0.weight, 0, sb.fans[k], std::move(coords)});
                    }
                }
            }
            if (!sb.hat.is_full() && !seen.count({1, j, 0})) {
                int mj = (5 - j + h * 10) % h;
                std::vector<Coord> coords;
                if (is_self) {
                    seen.insert({1, j, 0});
                    seen.insert({1, mj, 0});
                    coords.push_back({idx0, 1, j, 0});
                    if (j != mj) coords.push_back({idx0, 1, mj, 0});
                } else {
                    seen.insert({1, j, 0});
                    coords.push_back({mc.p1, 1, j, 0});
                    coords.push_back({mc.p2, 1, mj, 0});
                }
                out.push_back({h, p0.weight, 1, sb.hat, std::move(coords)});
            }
            if (!sb.sp.is_full() && sb.fans.empty() && !seen.count({2, j, 0})) {
                int mj = (4 - j + h * 10) % h;
                std::vector<Coord> coords;
                if (is_self) {
                    seen.insert({2, j, 0});
                    seen.insert({2, mj, 0});
                    coords.push_back({idx0, 2, j, 0});
                    if (j != mj) coords.push_back({idx0, 2, mj, 0});
                } else {
                    seen.insert({2, j, 0});
                    coords.push_back({mc.p1, 2, j, 0});
                    coords.push_back({mc.p2, 2, mj, 0});
                }
                out.push_back({h, p0.weight, 2, sb.sp, std::move(coords)});
            }
        }
    }
    return out;
}

static uint32_t apply_orbits(std::vector<Part>& parts, const std::vector<Orbit>& orbits,
                             const std::vector<int>& idxs, Range target_iv, std::vector<int>& dirty_idxs) {
    uint32_t h_mask = 0;
    std::set<int> touched;
    for (int oid : idxs) {
        const auto& orb = orbits[oid];
        for (const auto& c : orb.coords) {
            Part& p = parts[c.pidx];
            touched.insert(c.pidx);
            h_mask |= (1U << p.n);
            Sub& sb = p.subs[c.j];
            if (c.kind == 0) {
                assert(c.k < (int)sb.fans.size());
                sb.fans[c.k] = target_iv;
            } else if (c.kind == 1) {
                sb.hat = target_iv;
            } else {
                assert(sb.fans.empty());
                sb.sp = target_iv;
            }
        }
    }
    dirty_idxs.assign(touched.begin(), touched.end());
    for (int pidx : dirty_idxs) clean_part(parts[pidx]);
    return h_mask;
}

static void save_rules_txt(const std::string& path, int scale_M, const std::vector<Part>& parts) {
    std::ofstream out(path);
    out << "SCALE " << scale_M << "\n";
    out << "PARTS " << parts.size() << "\n";
    for (const auto& p : parts) {
        out << p.tag << " " << p.n << " " << p.weight;
        for (const auto& sb : p.subs) {
            out << " " << sb.sp.lo << " " << sb.sp.hi
                << " " << sb.hat.lo << " " << sb.hat.hi
                << " " << sb.fans.size();
            for (const auto& f : sb.fans) out << " " << f.lo << " " << f.hi;
        }
        out << "\n";
    }
}

static void count_literals(const std::vector<Part>& parts, int& tot, int& sp_c, int& hat_c, int& fan_c,
                           int& thr_lo_c, int& thr_hi_c, int& sing_c, int& mid_c) {
    tot = sp_c = hat_c = fan_c = thr_lo_c = thr_hi_c = sing_c = mid_c = 0;
    auto cls_range = [&](const Range& r) {
        if (r.is_full()) return;
        tot++;
        if (r.hi == 9) thr_lo_c++;
        else if (r.lo == 5) thr_hi_c++;
        else if (r.lo == r.hi) sing_c++;
        else mid_c++;
    };
    for (const auto& p : parts) {
        for (const auto& sb : p.subs) {
            if (!sb.sp.is_full()) { int b = tot; cls_range(sb.sp); sp_c += (tot - b); }
            if (!sb.hat.is_full()) { int b = tot; cls_range(sb.hat); hat_c += (tot - b); }
            for (const auto& f : sb.fans) {
                if (!f.is_full()) { int b = tot; cls_range(f); fan_c += (tot - b); }
            }
        }
    }
}

int main(int argc, char** argv) {
    std::string pool_path, rules_path, active_path, out_path;
    int n_threads = 6;
    int batch_size = 16;
    double max_secs = 0.0;
    bool verify_start = false;
    bool skip_final_verify = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--rules" && i + 1 < argc) rules_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::max(1, std::stoi(argv[++i]));
        else if (a == "--batch" && i + 1 < argc) batch_size = std::max(1, std::stoi(argv[++i]));
        else if (a == "--max-secs" && i + 1 < argc) max_secs = std::stod(argv[++i]);
        else if (a == "--verify-start") verify_start = true;
        else if (a == "--skip-final-verify") skip_final_verify = true;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::ifstream fpool(pool_path);
    assert(fpool && "Cannot open pool");
    std::string hdr;
    int scale_M = 0, nparts = 0;
    fpool >> hdr >> scale_M >> hdr >> nparts;
    for (int i = 0; i < nparts; ++i) {
        std::string tag; int n, w;
        fpool >> tag >> n >> w;
        for (int j = 0; j < n; ++j) {
            int a, b, c, d, nf;
            fpool >> a >> b >> c >> d >> nf;
            for (int f = 0; f < nf; ++f) { int x, y; fpool >> x >> y; }
        }
    }
    int ncfgs = 0;
    fpool >> hdr >> ncfgs;
    assert(hdr == "CONFIGS");
    std::vector<Config> all_cfgs(ncfgs);
    for (int i = 0; i < ncfgs; ++i) {
        Config& c = all_cfgs[i];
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
        verify_config_self_rotok(c);
        compute_search_order(c);
        c.priority = config_priority(c);
    }

    std::vector<Part> cur_parts;
    {
        std::ifstream fr(rules_path);
        assert(fr && "Cannot open rules");
        fr >> hdr >> scale_M >> hdr >> nparts;
        cur_parts.resize(nparts);
        for (int i = 0; i < nparts; ++i) {
            fr >> cur_parts[i].tag >> cur_parts[i].n >> cur_parts[i].weight;
            cur_parts[i].subs.resize(cur_parts[i].n);
            for (int j = 0; j < cur_parts[i].n; ++j) {
                int nf = 0;
                fr >> cur_parts[i].subs[j].sp.lo >> cur_parts[i].subs[j].sp.hi
                   >> cur_parts[i].subs[j].hat.lo >> cur_parts[i].subs[j].hat.hi >> nf;
                cur_parts[i].subs[j].fans.resize(nf);
                for (int f = 0; f < nf; ++f) fr >> cur_parts[i].subs[j].fans[f].lo >> cur_parts[i].subs[j].fans[f].hi;
            }
            clean_part(cur_parts[i]);
        }
    }

    std::vector<Config> active_cfgs;
    {
        std::ifstream fa(active_path);
        assert(fa);
        std::set<int> act; int cid;
        while (fa >> cid) act.insert(cid);
        for (int i = 0; i < ncfgs; ++i) if (act.count(i)) active_cfgs.push_back(all_cfgs[i]);
    }

    EmbCache cache;
    Verifier ver(scale_M, n_threads, active_cfgs, cache);
    KarpResult cur_kr = solve_karp_potential(scale_M, cur_parts);
    assert(cur_kr.tail_d0 <= 30 && cur_kr.P_num < (long long)scale_M * cur_kr.Q_den);
    ver.init_karp_windows(cur_kr);
    std::cout << "[START] parts=" << cur_parts.size() << " lam=" << cur_kr.P_num << "/" << cur_kr.Q_den
              << " tail_d0=" << cur_kr.tail_d0 << " karp_deg_buckets=" << ver.cur_karp_windows.size() << std::endl;

    if (verify_start) {
        KarpResult tmp_kr;
        assert(ver.verify(cur_parts, cur_parts, cur_kr, 0xFFFFU, {}, tmp_kr, true));
    }

    // Fast NC check (widen 1 fan of first h=5 w=-6 part -> must fail via delta check!)
    {
        std::vector<Part> nc = cur_parts;
        int nc_idx = -1;
        for (int i = 0; i < (int)nc.size(); ++i) {
            if (nc[i].n == 5 && nc[i].weight == -6) {
                for (auto& sb : nc[i].subs) {
                    if (!sb.fans.empty()) { sb.fans.clear(); nc_idx = i; break; }
                }
                if (nc_idx != -1) break;
            }
        }
        assert(nc_idx != -1);
        KarpResult nc_kr;
        auto tnc0 = std::chrono::steady_clock::now();
        bool ok_nc = ver.verify(cur_parts, nc, cur_kr, (1U << 5), {nc_idx}, nc_kr, false);
        double nc_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - tnc0).count();
        std::cout << "[NC SELFTEST] ok=" << ok_nc << " (expected 0) time=" << std::fixed << std::setprecision(4) << nc_s << "s" << std::endl;
        assert(!ok_nc);
    }

    auto classes = build_mirror_classes(cur_parts);
    int init_tot, sp_c, hat_c, fan_c, tl, th, sg, md;
    count_literals(cur_parts, init_tot, sp_c, hat_c, fan_c, tl, th, sg, md);
    std::cout << "[INIT] parts=" << cur_parts.size() << " mirror_classes=" << classes.size()
              << " lits=" << init_tot << " (sp=" << sp_c << ", hat=" << hat_c << ", fan=" << fan_c << ")" << std::endl;

    auto run_target_sweep = [&](Range target_iv, const std::string& label, bool strict_superset_only, double budget_secs) {
        auto orbits = extract_orbits(cur_parts, classes);
        std::vector<int> cand_ids;
        for (int i = 0; i < (int)orbits.size(); ++i) {
            const auto& o = orbits[i];
            if (o.iv.lo == target_iv.lo && o.iv.hi == target_iv.hi) continue;
            if (strict_superset_only) {
                if (!(target_iv.lo <= o.iv.lo && o.iv.hi <= target_iv.hi)) continue;
            }
            cand_ids.push_back(i);
        }
        std::sort(cand_ids.begin(), cand_ids.end(), [&](int a, int b) {
            const auto& oa = orbits[a];
            const auto& ob = orbits[b];
            auto key = [&](int idx, const Orbit& o) {
                int neg = (o.w < 0) ? 1 : 0;
                uint32_t h = (uint32_t)idx * 2654435761u;
                return std::tuple<int, uint32_t>{neg, h};
            };
            return key(a, oa) < key(b, ob);
        });

        int accepted_orbits = 0;
        int rejected_orbits = 0;
        size_t tested_orbits = 0;
        auto ts0 = std::chrono::steady_clock::now();

        auto process_batch = [&](auto& self, const std::vector<int>& batch) -> void {
            if (batch.empty()) return;
            std::vector<Part> cand = cur_parts;
            std::vector<int> dirty_idxs;
            uint32_t h_mask = apply_orbits(cand, orbits, batch, target_iv, dirty_idxs);
            KarpResult cand_kr;
            if (ver.verify(cur_parts, cand, cur_kr, h_mask, dirty_idxs, cand_kr, false)) {
                cur_parts = std::move(cand);
                cur_kr = cand_kr;
                accepted_orbits += (int)batch.size();
                return;
            }
            if (batch.size() == 1) {
                rejected_orbits++;
                return;
            }
            size_t mid = batch.size() / 2;
            std::vector<int> left(batch.begin(), batch.begin() + mid);
            std::vector<int> right(batch.begin() + mid, batch.end());
            self(self, left);
            self(self, right);
        };

        for (size_t off = 0; off < cand_ids.size(); off += batch_size) {
            double el_before = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
            if (budget_secs > 0.0 && off > 0 && el_before >= budget_secs) break;
            size_t end = std::min(cand_ids.size(), off + batch_size);
            std::vector<int> b(cand_ids.begin() + off, cand_ids.begin() + end);
            process_batch(process_batch, b);
            tested_orbits = end;
            int cur_tot, sc, hc, fc, tl2, th2, sg2, md2;
            count_literals(cur_parts, cur_tot, sc, hc, fc, tl2, th2, sg2, md2);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();
            if (((off / batch_size) % 4 == 0) || end == cand_ids.size() || (budget_secs > 0.0 && el >= budget_secs)) {
                std::cout << "  [" << label << "] tested=" << tested_orbits << "/" << cand_ids.size()
                          << " acc=" << accepted_orbits << " rej=" << rejected_orbits
                          << " lits=" << cur_tot << " lam=" << cur_kr.P_num << "/" << cur_kr.Q_den
                          << " (" << std::fixed << std::setprecision(1) << el << "s)" << std::endl;
                if (budget_secs > 0.0 && el >= budget_secs) break;
            }
        }
        return accepted_orbits;
    };

    double full_budget = (max_secs > 0.0) ? (0.60 * max_secs) : 0.0;
    double thr_budget = (max_secs > 0.0) ? (0.40 * max_secs / 6.0) : 0.0;

    // Phase 1: Full [5, 9] wildcard relaxation
    for (int rnd = 1; rnd <= 2; ++rnd) {
        double b = (full_budget > 0.0) ? std::max(5.0, full_budget - std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count()) : 0.0;
        if (full_budget > 0.0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= full_budget) break;
        int acc = run_target_sweep({5, 9}, "FULL_5_9_r" + std::to_string(rnd), true, b);
        if (acc == 0) break;
    }

    // Phase 2: Threshold widenings [6,9], [5,8], [7,9], [5,7], [8,9], [5,6] (strict supersets, widest first)
    const std::vector<std::pair<Range, std::string>> thrs = {
        {{6, 9}, "THR_ge6_[6,9]"},
        {{5, 8}, "THR_le8_[5,8]"},
        {{7, 9}, "THR_ge7_[7,9]"},
        {{5, 7}, "THR_le7_[5,7]"},
        {{8, 9}, "THR_ge8_[8,9]"},
        {{5, 6}, "THR_le6_[5,6]"},
    };
    for (const auto& [rng, lbl] : thrs) {
        run_target_sweep(rng, lbl, true, thr_budget);
    }

    // Save immediately after sweeps, then run full force_all verification unless --skip-final-verify
    if (!out_path.empty()) {
        save_rules_txt(out_path, scale_M, cur_parts);
        std::cout << "Saved raw widened rules to: " << out_path << std::endl;
    }

    KarpResult final_kr = cur_kr;
    bool ok_final = true;
    if (!skip_final_verify) {
        ok_final = ver.verify(cur_parts, cur_parts, cur_kr, 0xFFFFU, {}, final_kr, true);
    }
    int fin_tot, sc, hc, fc, tl2, th2, sg2, md2;
    count_literals(cur_parts, fin_tot, sc, hc, fc, tl2, th2, sg2, md2);
    double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    std::cout << "\n[FINAL] ok=" << ok_final << " parts=" << cur_parts.size()
              << " lam=" << final_kr.P_num << "/" << final_kr.Q_den << " tail_d0=" << final_kr.tail_d0 << "\n"
              << "[LITS] total=" << init_tot << " -> " << fin_tot
              << " (removed=" << (init_tot - fin_tot) << ", "
              << std::fixed << std::setprecision(1) << (100.0 * (init_tot - fin_tot) / init_tot) << "%)\n"
              << "       sp=" << sc << " hat=" << hc << " fan=" << fc << "\n"
              << "       thresholds: [k,9]=" << tl2 << ", [5,k]=" << th2
              << ", singletons=" << sg2 << ", other=" << md2 << "\n"
              << "[STATS] total_secs=" << std::fixed << std::setprecision(2) << tot_s
              << " checks=" << ver.checks_total << " karp_rej=" << ver.karp_rejects
              << " hot_rej=" << ver.hot_rejects << " dfs_rej=" << ver.dfs_rejects
              << " full_pass=" << ver.full_passes
              << " dirty_skipped=" << ver.dirty_skipped.load()
              << " words_checked=" << ver.words_checked.load()
              << " cache_hits=" << cache.hits.load() << " cache_misses=" << cache.misses.load() << std::endl;

    return ok_final ? 0 : 1;
}
