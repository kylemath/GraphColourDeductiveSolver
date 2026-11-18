// Enumerate all dihedral {5,6,7}-world 2-balls (d, w, s) for d in {5,6,7},
// filter against Pure-D (ring <= 14) configs embedding in {0} U w U s,
// and output surviving 2-balls + canonical 8-tuple edge keys for exact R->inf LP.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>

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
    int c5 = 0, c6 = 0, c7 = 0;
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
            if (sc > best_sc) {
                best_sc = sc;
                best = u;
            }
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
            if (link[i] != g) return false;
            r.push_back(0);
            r.push_back(1 + ((i + d - 1) % d));
            r.push_back(1 + d + ((i + d - 1) % d));
            for (int j = 1; j <= link[i] - 5; ++j) r.push_back(1 + 2 * d + 3 * i + (j - 1));
            r.push_back(1 + d + i);
            r.push_back(1 + ((i + 1) % d));
        } else {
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
        }
        if ((int)r.size() != g) return false;
        std::set<int> uniq(r.begin(), r.end());
        if ((int)uniq.size() != g) return false;
    }

    for (int sg : {1, -1}) {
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
                if (ok && self(self, step + 1)) return true;
                for (auto [ri, oldv] : added_rho) rho[ri] = oldv;
            }
            return false;
        };
        if (dfs_rot(dfs_rot, 0)) return true;
    }
    return false;
}

struct TwoBall {
    int d;
    std::vector<int> w;
    std::vector<int> s;
};

static bool is_canon_ws(int d, const std::vector<int>& w, const std::vector<int>& s) {
    auto cmp_le = [&](const std::vector<int>& w2, const std::vector<int>& s2) {
        if (w != w2) return w < w2;
        return s <= s2;
    };
    std::vector<int> w2(d), s2(d);
    for (int r = 0; r < d; ++r) {
        for (int i = 0; i < d; ++i) {
            w2[i] = w[(i + r) % d];
            s2[i] = s[(i + r) % d];
        }
        if (!cmp_le(w2, s2)) return false;
        for (int i = 0; i < d; ++i) {
            w2[i] = w[(r - i + d) % d];
            s2[i] = s[(r - i - 1 + 2 * d) % d];
        }
        if (!cmp_le(w2, s2)) return false;
    }
    return true;
}

static bool is_killed_no_p(const TwoBall& tb, const std::vector<Config>& cfgs) {
    int d = tb.d;
    int nh = 1 + 2 * d;
    std::vector<int> hdeg(nh);
    hdeg[0] = d;
    int h5 = (d == 5), h6 = (d == 6), h7 = (d == 7);
    for (int i = 0; i < d; ++i) {
        hdeg[1 + i] = tb.w[i];
        hdeg[1 + d + i] = tb.s[i];
        if (tb.w[i] == 5) h5++; else if (tb.w[i] == 6) h6++; else h7++;
        if (tb.s[i] == 5) h5++; else if (tb.s[i] == 6) h6++; else h7++;
    }
    // Adjacency in {0} U w U s
    std::vector<std::vector<int>> hadj(nh);
    for (int i = 0; i < d; ++i) {
        int wi = 1 + i;
        int wn = 1 + ((i + 1) % d);
        int si = 1 + d + i;
        hadj[0].push_back(wi); hadj[wi].push_back(0);
        hadj[wi].push_back(wn); hadj[wn].push_back(wi);
        hadj[wi].push_back(si); hadj[si].push_back(wi);
        hadj[wn].push_back(si); hadj[si].push_back(wn);
    }

    std::vector<uint32_t> hadj_mask(nh, 0);
    for (int h = 0; h < nh; ++h) {
        for (int nb : hadj[h]) hadj_mask[h] |= (1u << nb);
    }

    for (const auto& cfg : cfgs) {
        if (cfg.m > nh || cfg.c5 > h5 || cfg.c6 > h6 || cfg.c7 > h7) continue;
        std::vector<int> phi(cfg.m, -1);
        uint32_t used_mask = 0;
        bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if (check_rot_ok(d, tb.w, cfg, phi)) found = true;
                return;
            }
            int u = cfg.order[k];
            int want_d = cfg.deg[u];
            int need_deg = (int)cfg.int_adj[u].size();
            uint32_t req_mask = 0;
            int first_placed = -1;
            for (int nb : cfg.int_adj[u]) {
                if (phi[nb] != -1) {
                    req_mask |= (1u << phi[nb]);
                    if (first_placed == -1) first_placed = phi[nb];
                }
            }
            if (first_placed == -1) {
                for (int h = 0; h < nh; ++h) {
                    if ((used_mask & (1u << h)) || hdeg[h] != want_d || (int)hadj[h].size() < need_deg) continue;
                    phi[u] = h; used_mask |= (1u << h);
                    self(self, k + 1);
                    phi[u] = -1; used_mask &= ~(1u << h);
                    if (found) return;
                }
            } else {
                for (int h : hadj[first_placed]) {
                    if ((used_mask & (1u << h)) || hdeg[h] != want_d || (int)hadj[h].size() < need_deg) continue;
                    if ((hadj_mask[h] & req_mask) != req_mask) continue;
                    phi[u] = h; used_mask |= (1u << h);
                    self(self, k + 1);
                    phi[u] = -1; used_mask &= ~(1u << h);
                    if (found) return;
                }
            }
        };
        rec(rec, 0);
        if (found) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    std::string pool_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/pured_bank/work/pool_sw_megapool.txt";
    std::string active_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/active_pured_r14_raw.txt";
    std::string out_path = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt";
    int n_threads = 8;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--pool" && i + 1 < argc) pool_path = argv[++i];
        else if (a == "--active" && i + 1 < argc) active_path = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--threads" && i + 1 < argc) n_threads = std::stoi(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    std::set<int> act_ids;
    {
        std::ifstream fa(active_path);
        int x;
        while (fa >> x) act_ids.insert(x);
    }

    std::ifstream fpool(pool_path);
    assert(fpool);
    std::string line;
    int ncfgs = 0;
    while (std::getline(fpool, line)) {
        if (line.rfind("CONFIGS ", 0) == 0) {
            ncfgs = std::stoi(line.substr(8));
            break;
        }
    }
    assert(ncfgs > 0);

    std::vector<Config> cfgs;
    for (int i = 0; i < ncfgs; ++i) {
        Config c;
        fpool >> c.id >> c.name >> c.source >> c.kind >> c.tier >> c.rim_pinned >> c.ring >> c.m;
        c.deg.resize(c.m);
        c.rot.resize(c.m);
        c.int_adj.resize(c.m);
        c.ring_set.resize(c.m);
        bool only567 = true;
        for (int u = 0; u < c.m; ++u) {
            int g = 0;
            fpool >> g;
            c.deg[u] = g;
            if (g == 5) c.c5++; else if (g == 6) c.c6++; else if (g == 7) c.c7++; else only567 = false;
            c.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                fpool >> c.rot[u][k].kind >> c.rot[u][k].val;
                if (c.rot[u][k].kind == 0) c.int_adj[u].push_back(c.rot[u][k].val);
                else c.ring_set[u].insert(c.rot[u][k].val);
            }
            std::sort(c.int_adj[u].begin(), c.int_adj[u].end());
        }
        if (only567 && act_ids.count(c.id) && c.m <= 15) {
            compute_search_order(c);
            cfgs.push_back(std::move(c));
        }
    }
    std::sort(cfgs.begin(), cfgs.end(), [](const Config& a, const Config& b) {
        return std::tie(a.m, a.ring) < std::tie(b.m, b.ring);
    });
    std::cout << "Loaded " << cfgs.size() << " {5,6,7}-only active configs (m<=15), sorted by m\n";

    std::vector<TwoBall> all_tb;
    for (int d : {5, 6, 7}) {
        int tot = 1;
        for (int i = 0; i < 2 * d; ++i) tot *= 3;
        std::vector<int> w(d), s(d);
        int cnt_d = 0;
        for (int code = 0; code < tot; ++code) {
            int x = code;
            for (int i = 0; i < d; ++i) { w[i] = 5 + (x % 3); x /= 3; }
            for (int i = 0; i < d; ++i) { s[i] = 5 + (x % 3); x /= 3; }
            if (is_canon_ws(d, w, s)) {
                all_tb.push_back({d, w, s});
                cnt_d++;
            }
        }
        std::cout << "d=" << d << " dihedral 2-balls: " << cnt_d << "\n";
    }
    std::cout << "Total dihedral {5,6,7} 2-balls: " << all_tb.size() << "\n";

    std::vector<uint8_t> alive(all_tb.size(), 0);
    std::atomic<size_t> next_idx{0};
    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) {
        threads.emplace_back([&]() {
            while (true) {
                size_t start = next_idx.fetch_add(256);
                if (start >= all_tb.size()) break;
                size_t end = std::min(start + 256, all_tb.size());
                for (size_t i = start; i < end; ++i) {
                    if (!is_killed_no_p(all_tb[i], cfgs)) alive[i] = 1;
                }
            }
        });
    }
    for (auto& th : threads) th.join();

    std::ofstream fout(out_path);
    int surv[8] = {0};
    for (size_t i = 0; i < all_tb.size(); ++i) {
        if (!alive[i]) continue;
        const auto& tb = all_tb[i];
        surv[tb.d]++;
        fout << tb.d << " ";
        for (int x : tb.w) fout << x;
        fout << " ";
        for (int x : tb.s) fout << x;
        fout << "\n";
    }
    auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Surviving (not killed in 0+w+s): d=5:" << surv[5] << " d=6:" << surv[6] << " d=7:" << surv[7]
              << " total=" << (surv[5]+surv[6]+surv[7]) << " in " << dt << "s\n";
    return 0;
}
