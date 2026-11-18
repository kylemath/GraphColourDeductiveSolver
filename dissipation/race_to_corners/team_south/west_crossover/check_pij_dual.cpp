// Fast multi-threaded p_{i,j} survival checker with early-exit on first surviving p_{i,j}.
// Reads targets (d w s) from argv[1], prints "d w s ALIVE" or "d w s DEAD".
#include <algorithm>
#include <atomic>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>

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
    int c5 = 0, c6 = 0, c7 = 0;
};

static void compute_search_order(Config& c) {
    std::vector<bool> vis(c.m, false);
    c.order.clear();
    int best0 = 0;
    for (int u = 1; u < c.m; ++u)
        if (std::make_pair(c.deg[u], (int)c.int_adj[u].size()) > std::make_pair(c.deg[best0], (int)c.int_adj[best0].size()))
            best0 = u;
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

static bool check_rot_ok(int d, const std::vector<int>& link, const Config& cfg, const std::vector<int>& phi) {
    std::vector<int> Z;
    std::unordered_map<int, int> pos_in_Z;
    for (int i = 0; i < d; ++i) {
        int L = link[i];
        for (int j = 1; j <= L - 5; ++j) {
            int pj = 1 + 2 * d + 3 * i + (j - 1);
            pos_in_Z[pj] = (int)Z.size();
            Z.push_back(pj);
        }
        int si = 1 + d + i;
        pos_in_Z[si] = (int)Z.size();
        Z.push_back(si);
    }
    int M = (int)Z.size();
    std::vector<int> uf(M);
    std::iota(uf.begin(), uf.end(), 0);
    auto uf_find = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto uf_union = [&](int a, int b) { a = uf_find(uf_find, a); b = uf_find(uf_find, b); if (a != b) uf[b] = a; };
    for (int a = 0; a < cfg.m; ++a) {
        int h = phi[a];
        if (1 + d <= h && h < 1 + 2 * d && cfg.deg[a] == 5) uf_union((pos_in_Z.at(h) + M - 1) % M, pos_in_Z.at(h));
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
            if (link[i] != g) return false;
            r.push_back(0);
            r.push_back(1 + ((i + d - 1) % d));
            r.push_back(1 + d + ((i + d - 1) % d));
            for (int j = 1; j <= link[i] - 5; ++j) r.push_back(1 + 2 * d + 3 * i + (j - 1));
            r.push_back(1 + d + i);
            r.push_back(1 + ((i + 1) % d));
        } else if (1 + d <= h && h < 1 + 2 * d) {
            int i = h - 1 - d, t = pos_in_Z.at(h);
            int prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
            r.push_back(nxt); r.push_back(1 + ((i + 1) % d)); r.push_back(1 + i); r.push_back(prev);
            if (g == 5) r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
            else {
                r.push_back(2000 + uf_find(uf_find, (t + M - 1) % M));
                for (int k = 0; k < g - 6; ++k) r.push_back(next_fresh++);
                r.push_back(2000 + uf_find(uf_find, t));
            }
        } else {
            int q = h - 1 - 2 * d, i = q / 3, t = pos_in_Z.at(h);
            int prev = Z[(t + M - 1) % M], nxt = Z[(t + 1) % M];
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
            const auto& rc = cfg.rot[a]; const auto& rfa = rf[a];
            std::vector<int> cand_shifts;
            int fp = -1, fn = -1;
            for (int k = 0; k < g; ++k) if (rc[k].kind == 0) { fp = k; fn = rc[k].val; break; }
            if (fp != -1) {
                int target = phi[fn];
                for (int idx = 0; idx < g; ++idx) if (rfa[idx] == target) cand_shifts.push_back(((idx - sg * fp) % g + g) % g);
            } else for (int sh = 0; sh < g; ++sh) cand_shifts.push_back(sh);
            for (int sh : cand_shifts) {
                bool ok = true;
                std::vector<std::pair<int, int>> added;
                for (int k = 0; k < g; ++k) {
                    int fv = rfa[((sh + sg * k) % g + g) % g];
                    if (rc[k].kind == 0) { if (fv != phi[rc[k].val]) { ok = false; break; } }
                    else {
                        if (phi_set.count(fv)) { ok = false; break; }
                        int ri = rc[k].val;
                        if (rho[ri] == -1) { rho[ri] = fv; added.push_back({ri, -1}); }
                        else if (rho[ri] != fv) { ok = false; break; }
                    }
                }
                if (ok && self(self, step + 1)) return true;
                for (auto [ri, ov] : added) rho[ri] = ov;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) return true;
    }
    return false;
}

static bool is_killed_full_2ball(int d, const std::vector<int>& w, const std::vector<int>& s,
                                  const std::vector<int>& p_hosts, const std::vector<int>& p_degs,
                                  const std::vector<Config>& cfgs) {
    std::vector<int> hosts;
    std::unordered_map<int, int> hdeg;
    hosts.push_back(0); hdeg[0] = d;
    int c5 = (d==5), c6 = (d==6), c7 = (d==7);
    for (int i = 0; i < d; ++i) {
        hosts.push_back(1 + i); hdeg[1 + i] = w[i];
        hosts.push_back(1 + d + i); hdeg[1 + d + i] = s[i];
        if (w[i]==5) c5++; else if (w[i]==6) c6++; else c7++;
        if (s[i]==5) c5++; else if (s[i]==6) c6++; else c7++;
    }
    for (size_t idx = 0; idx < p_hosts.size(); ++idx) {
        hosts.push_back(p_hosts[idx]);
        hdeg[p_hosts[idx]] = p_degs[idx];
        if (p_degs[idx]==5) c5++; else if (p_degs[idx]==6) c6++; else c7++;
    }
    std::unordered_map<int, std::vector<int>> hadj;
    auto add_e = [&](int a, int b) {
        if (a != b && hdeg.count(a) && hdeg.count(b)) {
            if (std::find(hadj[a].begin(), hadj[a].end(), b) == hadj[a].end()) {
                hadj[a].push_back(b); hadj[b].push_back(a);
            }
        }
    };
    for (int i = 0; i < d; ++i) {
        add_e(0, 1 + i);
        add_e(1 + i, 1 + ((i + 1) % d));
        add_e(1 + d + i, 1 + ((i + 1) % d));
        std::vector<int> seg = {1 + d + ((i + d - 1) % d)};
        for (int j = 1; j <= w[i] - 5; ++j) seg.push_back(1 + 2 * d + 3 * i + (j - 1));
        seg.push_back(1 + d + i);
        for (size_t t = 0; t < seg.size(); ++t) {
            add_e(1 + i, seg[t]);
            if (t + 1 < seg.size()) add_e(seg[t], seg[t + 1]);
        }
    }
    for (const auto& cfg : cfgs) {
        if (cfg.m > (int)hosts.size() || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        std::vector<int> phi(cfg.m, -1);
        std::set<int> used;
        bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) { if (check_rot_ok(d, w, cfg, phi)) found = true; return; }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            int fp = -1;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) { fp = phi[nb]; break; }
            const auto& cand = (fp == -1) ? hosts : hadj[fp];
            for (int h : cand) {
                if (used.count(h) || hdeg[h] != wd || (int)hadj[h].size() < nd) continue;
                bool ok = true;
                for (int nb : cfg.int_adj[u]) if (phi[nb] != -1 && phi[nb] != fp) {
                    if (std::find(hadj[h].begin(), hadj[h].end(), phi[nb]) == hadj[h].end()) { ok = false; break; }
                }
                if (!ok) continue;
                phi[u] = h; used.insert(h);
                self(self, k + 1);
                phi[u] = -1; used.erase(h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    assert(argc >= 2);
    std::string target_path = argv[1];
    std::string pool_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/pured_bank/work/pool_sw_megapool.txt";
    std::string active_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/active_pured_r14_raw.txt";
    std::set<int> act_ids;
    { std::ifstream fa(active_path); int x; while (fa >> x) act_ids.insert(x); }
    std::ifstream fpool(pool_path);
    std::string line; int ncfgs = 0;
    while (std::getline(fpool, line)) if (line.rfind("CONFIGS ", 0) == 0) { ncfgs = std::stoi(line.substr(8)); break; }
    std::vector<Config> cfgs;
    for (int i = 0; i < ncfgs; ++i) {
        Config c;
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m); c.rot.resize(c.m); c.int_adj.resize(c.m); c.ring_set.resize(c.m);
        bool only567 = true;
        for (int u = 0; u < c.m; ++u) {
            int g = 0; fpool >> g; c.deg[u] = g;
            if (g==5) c.c5++; else if (g==6) c.c6++; else if (g==7) c.c7++; else only567 = false;
            c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        if (only567 && act_ids.count(c.id)) { compute_search_order(c); cfgs.push_back(std::move(c)); }
    }
    std::sort(cfgs.begin(), cfgs.end(), [](const Config& a, const Config& b){ return std::tie(a.m, a.ring) < std::tie(b.m, b.ring); });

    struct Target { int d; std::string ws, ss; };
    std::vector<Target> targets;
    {
        std::ifstream ft(target_path);
        Target t;
        while (ft >> t.d >> t.ws >> t.ss) targets.push_back(t);
    }

    for (const auto& t : targets) {
        std::vector<int> w(t.d), s(t.d), p_hosts;
        for (int i = 0; i < t.d; ++i) {
            w[i] = t.ws[i] - '0';
            s[i] = t.ss[i] - '0';
            for (int j = 1; j <= w[i] - 5; ++j) p_hosts.push_back(1 + 2 * t.d + 3 * i + (j - 1));
        }
        int np = (int)p_hosts.size();
        int tot = 1; for (int i = 0; i < np; ++i) tot *= 3;
        std::atomic<bool> any_alive{false};
        std::atomic<int> next_code{0};
        int nth = 8;
        std::vector<std::thread> threads;
        for (int th = 0; th < nth; ++th) {
            threads.emplace_back([&]() {
                std::vector<int> p_degs(np);
                while (!any_alive.load(std::memory_order_relaxed)) {
                    int start = next_code.fetch_add(16);
                    if (start >= tot) break;
                    int end = std::min(start + 16, tot);
                    for (int code = start; code < end && !any_alive.load(std::memory_order_relaxed); ++code) {
                        int x = code;
                        for (int i = 0; i < np; ++i) { p_degs[i] = 5 + (x % 3); x /= 3; }
                        if (!is_killed_full_2ball(t.d, w, s, p_hosts, p_degs, cfgs)) {
                            any_alive.store(true, std::memory_order_relaxed);
                            break;
                        }
                    }
                }
            });
        }
        for (auto& th : threads) th.join();
        std::cout << t.d << " " << t.ws << " " << t.ss << " " << (any_alive.load() ? "ALIVE" : "DEAD") << "\n";
    }
    return 0;
}
