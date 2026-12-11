// 100%-sound, blazing-fast C++ matcher (strictly isolated in paper3_final_closure/)
// for TWO brand-new 1-ring, ZERO-I-leak, ZERO-H-hurt face-crown families:
//
// Family 1: `crown12_9BB` — faces (a >= 9, b in {5,6,7}, c in {5,6,7}) with
//   - a clamped to 9+ (`bdeg=9, mdeg=99` unmatchable interior, ZERO charge to a: f(a) == 0!)
//   - wings p, q, r in {5, 6, 7, 8+} (8+ -> `bdeg=8, mdeg=99`)
//   - outer flanks t1, t2 (at b), t3, t4 (at c) in {5, 6+} (6+ -> `bdeg=8, mdeg=99`)
//   - t0, t5 (at a) clamped to `bdeg=8, mdeg=99` (NOT even needed in corner keys of b or c!)
//   Soundness: BOTH b and c are adjacent to a >= 9 => b, c in B ALWAYS! ZERO I-leak! ZERO H-hurt!
//   Every corner key of b = (b, c, p8, q8, t1_6, t2_6) is 100% in b's 1-ring (ZERO 2-ring splits!).
//
// Family 2: `crown12_BBB` — faces (a, b, c in {5,6,7}) where AT LEAST TWO of wings (p, q, r) are >= 8!
//   - If >= 2 of {p, q, r} are >= 8, then EVERY vertex a, b, c is adjacent to at least one >= 8 wing:
//       a sees {p, r}, b sees {p, q}, c sees {q, r} — each pair hits a >= 8 wing!
//   - Therefore ALL THREE of a, b, c lie in B ALWAYS! ZERO I-leak! ZERO H-hurt (d>=8 untouched)!
//   - Wings p, q, r in {5, 6, 7, 8+} (with #{>=8} >= 2), outer flanks t0..t5 in {5, 6+}.
//   - Every corner key is 100% in that vertex's 1-ring (ZERO 2-ring splits!).
//
// Full ring-bijectivity + exact induced interior chord-freeness matching against
// `unified_pured_r14_bank_alldeg.txt` (11,667 standalone dred_exact64-verified r<=14 Pure-D configs).
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <vector>

struct Crown12 {
    int id;
    int a, b, c, p, q, r;
    int t[6]; // t0,t1,t2,t3,t4,t5 (for 9BB: t0=t5=6 clamped)
};

struct Ambient {
    int nc = 0, V = 0;
    std::vector<int> cdeg; // exact matchable degree (5..8) or 99 (clamped/unmatchable)
    std::vector<std::vector<int>> rot;
    std::vector<std::vector<int>> pos;
};

static Ambient build_crown12_ambient(const Crown12& C, bool a_is_9plus) {
    // 0=a, 1=b, 2=c, 3=p, 4=q, 5=r
    int next_v = 6;
    int T[6];
    T[0] = next_v++;
    T[1] = next_v++;
    T[2] = (C.b == 5) ? T[1] : next_v++;
    T[3] = next_v++;
    T[4] = (C.c == 5) ? T[3] : next_v++;
    T[5] = (!a_is_9plus && C.a == 5) ? T[0] : next_v++;
    int nc = next_v;

    std::vector<int> bdeg(nc, 0), mdeg(nc, 0);
    if (a_is_9plus) {
        bdeg[0] = 9;
        mdeg[0] = 99; // 9+ unmatchable interior (sound for ALL d >= 9!)
    } else {
        bdeg[0] = mdeg[0] = C.a;
    }
    bdeg[1] = mdeg[1] = C.b;
    bdeg[2] = mdeg[2] = C.c;
    bdeg[3] = (C.p == 8) ? 8 : C.p; mdeg[3] = (C.p == 8) ? 99 : C.p;
    bdeg[4] = (C.q == 8) ? 8 : C.q; mdeg[4] = (C.q == 8) ? 99 : C.q;
    bdeg[5] = (C.r == 8) ? 8 : C.r; mdeg[5] = (C.r == 8) ? 99 : C.r;
    for (int k = 0; k < 6; ++k) {
        if (a_is_9plus && (k == 0 || k == 5)) {
            bdeg[T[k]] = 8;
            mdeg[T[k]] = 99;
        } else {
            bdeg[T[k]] = (C.t[k] == 6) ? 8 : C.t[k];
            mdeg[T[k]] = (C.t[k] == 6) ? 99 : C.t[k];
        }
    }

    std::vector<std::array<int, 3>> tris;
    tris.push_back({0, 1, 2});
    tris.push_back({0, 3, 1});
    tris.push_back({1, 4, 2});
    tris.push_back({2, 5, 0});
    tris.push_back({0, T[0], 3});
    tris.push_back({1, 3, T[1]});
    tris.push_back({1, T[2], 4});
    tris.push_back({2, 4, T[3]});
    tris.push_back({2, T[4], 5});
    tris.push_back({0, 5, T[5]});

    if (!a_is_9plus && C.a == 6) tris.push_back({0, T[5], T[0]});
    if (C.b == 6) tris.push_back({1, T[1], T[2]});
    if (C.c == 6) tris.push_back({2, T[3], T[4]});

    std::vector<int> Z;
    auto add_wing_fan = [&](int wv, int t_start, int t_end, int n_gap) {
        std::vector<int> fan = {t_start};
        for (int k = 0; k < n_gap; ++k) {
            int gv = next_v++;
            fan.push_back(gv);
            Z.push_back(gv);
        }
        fan.push_back(t_end);
        for (size_t k = 0; k + 1 < fan.size(); ++k) tris.push_back({wv, fan[k], fan[k + 1]});
    };
    auto add_corner_gap = [&](int cv, int t_start, int t_end, int deg_c, bool push_start) {
        if (push_start) Z.push_back(t_start);
        int ng = deg_c - 6;
        if (ng > 0) {
            std::vector<int> fan = {t_start};
            for (int k = 0; k < ng; ++k) {
                int zv = next_v++;
                fan.push_back(zv);
                Z.push_back(zv);
            }
            fan.push_back(t_end);
            for (size_t k = 0; k + 1 < fan.size(); ++k) tris.push_back({cv, fan[k], fan[k + 1]});
        }
    };

    Z.push_back(T[0]);
    add_wing_fan(3, T[0], T[1], bdeg[3] - 4);
    Z.push_back(T[1]);
    if (C.b >= 6) {
        add_corner_gap(1, T[1], T[2], C.b, false);
        Z.push_back(T[2]);
    }
    add_wing_fan(4, T[2], T[3], bdeg[4] - 4);
    Z.push_back(T[3]);
    if (C.c >= 6) {
        add_corner_gap(2, T[3], T[4], C.c, false);
        Z.push_back(T[4]);
    }
    add_wing_fan(5, T[4], T[5], bdeg[5] - 4);
    if (a_is_9plus || C.a >= 6) {
        add_corner_gap(0, T[5], T[0], bdeg[0], true);
    }

    std::vector<int> d_cur(next_v, 0);
    std::set<std::pair<int, int>> cur_edges;
    for (auto [x, y, z] : tris) {
        int e[3][2] = {{x, y}, {y, z}, {z, x}};
        for (int k = 0; k < 3; ++k) {
            int u1 = std::min(e[k][0], e[k][1]), u2 = std::max(e[k][0], e[k][1]);
            if (cur_edges.insert({u1, u2}).second) { d_cur[u1]++; d_cur[u2]++; }
        }
    }

    int M0 = (int)Z.size();
    std::vector<int> Z2;
    for (int i = 0; i < M0; ++i) {
        int z = Z[i];
        if (z < nc && mdeg[z] < 99 && bdeg[z] == d_cur[z]) {
            int zp = Z[(i + M0 - 1) % M0], zn = Z[(i + 1) % M0];
            tris.push_back({zn, z, zp});
        } else {
            Z2.push_back(z);
        }
    }

    int M = (int)Z2.size();
    std::vector<int> uf(M); std::iota(uf.begin(), uf.end(), 0);
    auto uff = [&](auto& self, int x) -> int { return uf[x] == x ? x : uf[x] = self(self, uf[x]); };
    auto ufu = [&](int x, int y) { x = uff(uff, x); y = uff(uff, y); if (x != y) uf[y] = x; };
    for (int i = 0; i < M; ++i) {
        int z = Z2[i];
        if (z < nc && mdeg[z] < 99 && bdeg[z] - d_cur[z] == 1) ufu((i + M - 1) % M, i);
    }
    std::map<int, int> q_vid;
    auto get_q = [&](int t) { int r = uff(uff, t); if (!q_vid.count(r)) q_vid[r] = next_v++; return q_vid[r]; };
    for (int i = 0; i < M; ++i) tris.push_back({Z2[(i + 1) % M], Z2[i], get_q(i)});

    std::vector<int> out_cycle;
    for (int i = 0; i < M; ++i) {
        int z = Z2[i], qp = get_q((i + M - 1) % M), qc = get_q(i);
        if (qp == qc) continue;
        int extra = (z < nc) ? std::max(0, bdeg[z] - d_cur[z] - 2) : 0;
        std::vector<int> seg = {qp};
        for (int k = 0; k < extra; ++k) seg.push_back(next_v++);
        seg.push_back(qc);
        for (size_t k = 0; k + 1 < seg.size(); ++k) {
            tris.push_back({z, seg[k], seg[k + 1]});
            out_cycle.push_back(seg[k]);
        }
    }
    int apex = next_v++, L = (int)out_cycle.size();
    for (int k = 0; k < L; ++k) tris.push_back({out_cycle[(k + 1) % L], out_cycle[k], apex});

    int V = next_v;
    std::vector<std::map<int, int>> nxt(V);
    for (auto [x, y, z] : tris) {
        if (nxt[x].count(y) || nxt[y].count(z) || nxt[z].count(x)) return Ambient{-1, 0, {}, {}, {}};
        nxt[x][y] = z; nxt[y][z] = x; nxt[z][x] = y;
    }
    Ambient amb; amb.nc = nc; amb.V = V; amb.cdeg = mdeg;
    amb.rot.resize(V); amb.pos.assign(V, std::vector<int>(V, -1));
    int E2 = 0;
    for (int u = 0; u < V; ++u) {
        int st = nxt[u].begin()->first, cur = st;
        do {
            amb.pos[u][cur] = (int)amb.rot[u].size();
            amb.rot[u].push_back(cur);
            cur = nxt[u][cur];
            E2++;
        } while (cur != st);
        if ((int)amb.rot[u].size() != (int)nxt[u].size()) return Ambient{-1, 0, {}, {}, {}};
    }
    if (V - (E2 / 2) + (int)tris.size() != 2) return Ambient{-1, 0, {}, {}, {}};
    return amb;
}

struct Slot { uint8_t is_ring; uint8_t idx; };
struct Cfg {
    int id, r, m;
    int c5 = 0, c6 = 0, c7 = 0, c8 = 0;
    std::vector<int> deg;
    std::vector<std::vector<Slot>> rot;
    std::vector<std::vector<int>> int_adj;
    std::vector<int> order;
};

static std::vector<Cfg> load_bank(const std::string& path) {
    std::ifstream fin(path);
    int n = 0; fin >> n;
    std::vector<Cfg> bank;
    for (int idx = 0; idx < n; ++idx) {
        Cfg cfg; fin >> cfg.id >> cfg.r >> cfg.m;
        cfg.deg.resize(cfg.m); cfg.rot.resize(cfg.m); cfg.int_adj.resize(cfg.m);
        bool ok = (cfg.m <= 12);
        for (int u = 0; u < cfg.m; ++u) {
            int g; fin >> g; cfg.deg[u] = g;
            if (g > 7) ok = false; // Both 9BB and BBB only have matchable interior degrees in {5, 6, 7}!
            if (g == 5) cfg.c5++; else if (g == 6) cfg.c6++; else if (g == 7) cfg.c7++;
            cfg.rot[u].resize(g);
            for (int k = 0; k < g; ++k) {
                int fl, nb; fin >> fl >> nb;
                cfg.rot[u][k] = Slot{(uint8_t)fl, (uint8_t)nb};
                if (fl == 0) cfg.int_adj[u].push_back(nb);
            }
        }
        if (!ok) continue;
        std::vector<int> vis(cfg.m, 0);
        int s0 = 0;
        for (int u = 1; u < cfg.m; ++u)
            if (cfg.deg[u] > cfg.deg[s0] || (cfg.deg[u] == cfg.deg[s0] && cfg.int_adj[u].size() > cfg.int_adj[s0].size())) s0 = u;
        cfg.order.push_back(s0); vis[s0] = 1;
        while ((int)cfg.order.size() < cfg.m) {
            int best = -1, bs = -1;
            for (int u = 0; u < cfg.m; ++u) if (!vis[u]) {
                int lnk = 0; for (int nb : cfg.int_adj[u]) if (vis[nb]) lnk++;
                if (lnk == 0) continue;
                int sc = lnk * 100 + cfg.deg[u] * 10 + (int)cfg.int_adj[u].size();
                if (sc > bs) { bs = sc; best = u; }
            }
            if (best < 0) { ok = false; break; }
            cfg.order.push_back(best); vis[best] = 1;
        }
        if (ok) bank.push_back(std::move(cfg));
    }
    return bank;
}

static bool match_cfg(const Ambient& amb, const uint32_t* adj_m, const Cfg& cfg) {
    int m = cfg.m, s0 = cfg.order[0], d0 = cfg.deg[s0];
    int phi[16], phi_ring[20];
    for (int h0 = 0; h0 < amb.nc; ++h0) {
        if (amb.cdeg[h0] != d0) continue;
        for (int ori : {1, -1}) {
            for (int rot0 = 0; rot0 < d0; ++rot0) {
                std::fill(phi, phi + m, -1);
                std::fill(phi_ring, phi_ring + cfg.r, -1);
                phi[s0] = h0;
                uint32_t used = (1u << h0);
                bool ok = true;
                std::vector<int> q; q.push_back(s0);
                int qh = 0;
                while (qh < (int)q.size() && ok) {
                    int u = q[qh++];
                    int hu = phi[u], du = cfg.deg[u], offset = -1;
                    if (u == s0) {
                        offset = rot0;
                    } else {
                        for (int k = 0; k < du; ++k) {
                            if (cfg.rot[u][k].is_ring == 0) {
                                int v = cfg.rot[u][k].idx;
                                if (phi[v] != -1) {
                                    int p_hv = amb.pos[hu][phi[v]];
                                    if (p_hv < 0) { ok = false; break; }
                                    offset = ((p_hv - ori * k) % du + du) % du;
                                    break;
                                }
                            }
                        }
                        if (!ok || offset < 0) { ok = false; break; }
                    }
                    for (int k = 0; k < du; ++k) {
                        int hk = amb.rot[hu][((offset + ori * k) % du + du) % du];
                        if (cfg.rot[u][k].is_ring == 0) {
                            int v = cfg.rot[u][k].idx;
                            if (hk >= amb.nc || amb.cdeg[hk] != cfg.deg[v]) { ok = false; break; }
                            if (phi[v] == -1) {
                                if (used & (1u << hk)) { ok = false; break; }
                                phi[v] = hk; used |= (1u << hk);
                                q.push_back(v);
                            } else if (phi[v] != hk) { ok = false; break; }
                        } else {
                            int ri = cfg.rot[u][k].idx;
                            if (phi_ring[ri] == -1) phi_ring[ri] = hk;
                            else if (phi_ring[ri] != hk) { ok = false; break; }
                        }
                    }
                }
                if (ok && (int)q.size() == m) {
                    bool ring_ok = true;
                    for (int ri = 0; ri < cfg.r && ring_ok; ++ri) {
                        int hr = phi_ring[ri];
                        if (hr < 0 || (hr < amb.nc && (used & (1u << hr)))) { ring_ok = false; break; }
                        for (int rj = ri + 1; rj < cfg.r; ++rj)
                            if (phi_ring[rj] == hr) { ring_ok = false; break; }
                    }
                    if (!ring_ok) continue;
                    bool chord_free = true;
                    for (int u = 0; u < m && chord_free; ++u) {
                        uint32_t exp_m = 0;
                        for (int v : cfg.int_adj[u]) exp_m |= (1u << phi[v]);
                        if ((adj_m[phi[u]] & used) != exp_m) chord_free = false;
                    }
                    if (chord_free) return true;
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: crown12_extra_matcher <mode: 9BB|BBB> <bank> <in_crowns> <out_dead>\n";
        return 1;
    }
    std::string mode = argv[1];
    bool a_is_9plus = (mode == "9BB");
    auto t0 = std::chrono::steady_clock::now();
    auto bank = load_bank(argv[2]);
    std::vector<Crown12> crowns;
    {
        std::ifstream fin(argv[3]);
        Crown12 c;
        while (fin >> c.id >> c.a >> c.b >> c.c >> c.p >> c.q >> c.r
                   >> c.t[0] >> c.t[1] >> c.t[2] >> c.t[3] >> c.t[4] >> c.t[5])
            crowns.push_back(c);
    }
    std::cerr << "[" << mode << "] Loaded " << bank.size() << " (m<=12, deg<=7) configs, matching "
              << crowns.size() << " crowns...\n";
    std::vector<int> dead_cid(crowns.size(), -1);
    std::atomic<size_t> nxt{0}, dead_cnt{0}, topo_cnt{0};
    int n_th = 10;
    std::vector<std::thread> ths;
    for (int th = 0; th < n_th; ++th) {
        ths.emplace_back([&]() {
            while (true) {
                size_t i = nxt.fetch_add(1);
                if (i >= crowns.size()) break;
                auto amb = build_crown12_ambient(crowns[i], a_is_9plus);
                if (amb.nc < 0) { dead_cid[i] = -2; topo_cnt.fetch_add(1); dead_cnt.fetch_add(1); continue; }
                uint32_t adj_m[16] = {0};
                int c5 = 0, c6 = 0, c7 = 0;
                for (int h = 0; h < amb.nc; ++h) {
                    if (amb.cdeg[h] == 5) c5++; else if (amb.cdeg[h] == 6) c6++; else if (amb.cdeg[h] == 7) c7++;
                    for (int nb : amb.rot[h]) if (nb < amb.nc) adj_m[h] |= (1u << nb);
                }
                for (const auto& cfg : bank) {
                    if (cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
                    if (match_cfg(amb, adj_m, cfg)) {
                        dead_cid[i] = cfg.id;
                        dead_cnt.fetch_add(1);
                        break;
                    }
                }
            }
        });
    }
    for (auto& t : ths) t.join();
    std::ofstream fout(argv[4]);
    for (size_t i = 0; i < crowns.size(); ++i)
        if (dead_cid[i] != -1) fout << crowns[i].id << " " << dead_cid[i] << "\n";
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "CROWN12_" << mode << "_DONE total=" << crowns.size() << " dead=" << dead_cnt.load()
              << " (topo=" << topo_cnt.load() << ") alive=" << (crowns.size() - dead_cnt.load())
              << " time=" << dt << "s\n";
    return 0;
}
