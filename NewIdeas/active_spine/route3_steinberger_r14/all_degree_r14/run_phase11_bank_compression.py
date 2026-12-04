#!/usr/bin/env python3
"""
Step 4B: Zero-Trust Exact Hitting-Set Compression of Phase 11's {5, 6, 7} r <= 14 Pure-D Bank!

Compresses `phase11_complete_567_pured_bank.txt` (2,893 standalone dred_exact-verified r <= 14
Pure-D configs) via exact C++ all-hit extraction + HiGHS MILP set cover, preserving 100% of:
  1. All 247,354 killed {5, 6, 7} dihedral 2-balls (verified via Wheel-AC: LEAKED_non_p11 == 0!)
  2. All 539 dead crown15 crowns (`dead_49k_crown15_p8.txt`)
  3. All 2,458 dead diamond12 diamonds (`dead_41k_diamond12_p11.txt`)
  4. All dead 1-step wheel DAG vertices & edges (`phase10_dag_edges_in.txt` / `phase10_dag_edges_dead.txt`)
  5. All 189 dead 2-step wedges (`phase10_dead_wedge2.txt`) + B7<->C7 killer t57_5 (CFG 1959)!
Writes `phase11_compressed_567_pured_bank.txt` and `phase11_compression_summary.json` strictly inside
`all_degree_r14/` (READ-ONLY on `route3_steinberger_r14/`).
"""
from __future__ import annotations

import json, os, subprocess, sys, time
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

BASE = Path("/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14")
OUT = Path(__file__).resolve().parent


def cut_before_main(src_path: Path) -> str:
    txt = src_path.read_text(encoding="utf-8")
    idx = txt.rfind("\nint main(")
    assert idx != -1, f"Could not find int main( in {src_path}"
    return txt[:idx]


def compile_cpp(cpp_path: Path, bin_path: Path) -> None:
    cmd = ["g++", "-O3", "-std=c++17", "-pthread", str(cpp_path), "-o", str(bin_path)]
    subprocess.run(cmd, check=True)


def build_all_extractors() -> tuple[Path, Path, Path, Path]:
    # 1. hs_tiles.cpp (from audit_universe_567.cpp)
    prefix_t = cut_before_main(BASE / "audit_universe_567.cpp")
    main_t = r"""
static void tile_all_hitting_cfgs(const DihedralTile& t, const std::vector<PureDConfig>& cfgs, std::vector<int>& hits) {
    hits.clear();
    int nh = 1 + 2 * t.d;
    int phi[16];
    for (size_t ci = 0; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nh || cfg.c5 > t.h5 || cfg.c6 > t.h6 || cfg.c7 > t.h7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0;
        bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if (check_rot_ok_full(t.d, t.w, cfg, phi)) found = true;
                return;
            }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t cand_mask = ((1u << nh) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cand_mask &= t.hadj_mask[phi[nb]];
            while (cand_mask) {
                int h = __builtin_ctz(cand_mask); cand_mask &= cand_mask - 1;
                if (t.hdeg[h] != wd || t.hadj_deg[h] < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) hits.push_back(cfg.id);
    }
}

static std::vector<PureDConfig> load_p11_bank(const std::string& path, const std::unordered_set<int>* allow_ids) {
    std::vector<PureDConfig> bank;
    std::ifstream fin(path);
    std::string line;
    while (std::getline(fin, line)) {
        if (line.rfind("CFG ", 0) != 0) continue;
        std::istringstream iss(line);
        std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
        iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
        if (allow_ids && !allow_ids->count(id_in)) continue;
        int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2));
        int s0c = std::stoi(s0_s.substr(3)), rds = std::stoi(rd_s.substr(7));
        std::string dstr = deg_s.substr(5); int ne = std::stoi(ed_s.substr(6));
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) {
            std::string uv; iss >> uv; size_t c = uv.find(':');
            edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))};
        }
        int V = r + m; std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
        };
        for (int i = 0; i < r; ++i) {
            int j = (i + 1) % r, uf = -1;
            for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; }
            add_tri(i, j, uf);
        }
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue;
                if (dart_opp.count({b, a})) continue;
                int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                if (df != -1) add_tri(b, a, df);
            }
        }
        PureDConfig cfg; cfg.id = id_in; cfg.ring = r; cfg.m = m;
        cfg.s0_cnt = s0c; cfg.rounds = rds; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        for (int u = 0; u < m; ++u) {
            int gu = r + u; cfg.deg[u] = dstr[u] - '0';
            int start = *adj[gu].begin(), cur = start;
            do { cfg.rot[u].push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)}); cur = dart_opp[{gu, cur}]; } while (cur != start);
        }
        finalize_config(cfg);
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    std::string mode = argv[1]; // EXTRACT or VERIFY
    std::string base_dir = argv[2];
    std::string arg3 = argv[3]; // out_hits.txt or subset_ids.txt
    auto t0 = std::chrono::steady_clock::now();

    BendersState st;
    std::unordered_set<std::string> seen_p11;
    {
        std::ifstream fin(base_dir + "/post_phase11_alive.txt");
        int mid, d; std::string ws, ss;
        while (fin >> mid >> d >> ws >> ss) {
            uint8_t wa[7]={0}, sa[7]={0};
            for (int i = 0; i < d; ++i) { wa[i] = ws[i]-'0'; sa[i] = ss[i]-'0'; }
            auto can = canon_dihedral_arr(d, wa, sa);
            seen_p11.insert(std::to_string(d) + "_" + can.first + "_" + can.second);
        }
    }
    std::vector<uint8_t> in_p11;
    for (int d = 5; d <= 7; ++d) {
        st.flat_alive[d].assign(BendersState::POW3_14[2 * d], 0);
        int tot = BendersState::POW3_14[2 * d];
        std::vector<uint8_t> vis(tot, 0);
        for (int code = 0; code < tot; ++code) {
            if (vis[code]) continue;
            uint8_t w[7]={0}, s[7]={0};
            int x = code;
            for (int i = d - 1; i >= 0; --i) { s[i] = uint8_t(5 + (x % 3)); x /= 3; }
            for (int i = d - 1; i >= 0; --i) { w[i] = uint8_t(5 + (x % 3)); x /= 3; }
            for (int r = 0; r < d; ++r) {
                int i1 = 0, i2 = 0;
                for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (w[(i+r)%d]-5); i2 = i2 * 3 + (w[(r-i+d)%d]-5); }
                for (int i = 0; i < d; ++i) { i1 = i1 * 3 + (s[(i+r)%d]-5); i2 = i2 * 3 + (s[(r-i-1+2*d)%d]-5); }
                vis[i1] = 1; vis[i2] = 1;
            }
            auto can = canon_dihedral_arr(d, w, s);
            DihedralTile dt{}; dt.d = d; dt.ws = can.first; dt.ss = can.second;
            for (int i = 0; i < d; ++i) { dt.w[i] = can.first[i]-'0'; dt.s[i] = can.second[i]-'0'; }
            precompute_tile_graph(dt);
            int tid_new = (int)st.tiles.size();
            in_p11.push_back(seen_p11.count(std::to_string(d) + "_" + can.first + "_" + can.second) ? 1 : 0);
            st.tiles.push_back(dt); st.tile_alive.push_back(1); st.tile_clean_r.push_back(0);
            st.mark_flat(tid_new, 1);
        }
    }

    if (mode == "EXTRACT") {
        st.bank = load_p11_bank(base_dir + "/phase11_complete_567_pured_bank.txt", nullptr);
        std::vector<int> dead_tids;
        for (size_t i = 0; i < st.tiles.size(); ++i) if (!in_p11[i]) dead_tids.push_back((int)i);
        std::vector<std::vector<int>> all_hits(dead_tids.size());
        std::atomic<size_t> nxt{0};
        std::vector<std::thread> ths;
        for (int th = 0; th < N_THREADS; ++th) {
            ths.emplace_back([&]() {
                while (true) {
                    size_t s = nxt.fetch_add(128);
                    if (s >= dead_tids.size()) break;
                    size_t e = std::min(s + 128, dead_tids.size());
                    for (size_t i = s; i < e; ++i) tile_all_hitting_cfgs(st.tiles[dead_tids[i]], st.bank, all_hits[i]);
                }
            });
        }
        for (auto& th : ths) th.join();
        std::ofstream fout(arg3);
        int n_direct = 0, n_wac_only = 0;
        for (size_t i = 0; i < dead_tids.size(); ++i) {
            if (all_hits[i].empty()) { n_wac_only++; continue; }
            n_direct++;
            fout << dead_tids[i];
            for (int cid : all_hits[i]) fout << " " << cid;
            fout << "\n";
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "TILES_EXTRACT direct=" << n_direct << " wac_only=" << n_wac_only << " dt=" << dt << "s\n";
        return 0;
    } else if (mode == "VERIFY") {
        std::unordered_set<int> allow;
        std::ifstream fs(arg3); int id;
        while (fs >> id) allow.insert(id);
        st.bank = load_p11_bank(base_dir + "/phase11_complete_567_pured_bank.txt", &allow);
        // Build Wheel-AC index
        std::unordered_map<EdgeKey, int> kid;
        auto get_k = [&](EdgeKey e) { auto it = kid.find(e); if (it != kid.end()) return it->second; int id2 = (int)kid.size(); kid[e] = id2; return id2; };
        for (size_t tid = 0; tid < st.tiles.size(); ++tid) {
            const auto& dt = st.tiles[tid];
            uint8_t mw[7], ms[7]; mw[0] = dt.w[0];
            for (int i = 1; i < dt.d; ++i) mw[i] = dt.w[dt.d - i];
            for (int i = 0; i < dt.d; ++i) ms[i] = dt.s[dt.d - 1 - i];
            bool ach = (canon_rot_arr(dt.d, dt.w, dt.s) == canon_rot_arr(dt.d, mw, ms));
            std::array<int, 2> po = {-1, -1};
            auto add_ori = [&](const uint8_t ww[7], const uint8_t ss[7]) {
                OriTile ot{}; ot.parent_id = (int)tid; ot.d = dt.d;
                for (int i = 0; i < dt.d; ++i) { EdgeKey e = edge_tuple_arr(dt.d, ww, ss, i); ot.ek[i] = get_k(e); ot.rek[i] = get_k(rev_edge(e)); }
                int oid = (int)st.ori.size(); st.ori.push_back(ot); return oid;
            };
            po[0] = add_ori(dt.w, dt.s);
            if (!ach) po[1] = add_ori(mw, ms);
            st.parent_to_ori.push_back(po);
        }
        st.K_edges = (int)kid.size();
        std::vector<int> k1, k2;
        int sk = st.sweep_new_configs(0, k1);
        int wk = st.run_wheel_ac_cascade(k2);
        int leaked = 0, alive_in_p11 = 0;
        for (size_t i = 0; i < st.tiles.size(); ++i) {
            if (st.tile_alive[i]) { if (in_p11[i]) alive_in_p11++; else leaked++; }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "TILES_VERIFY bank=" << st.bank.size() << " swept=" << sk << " wac=" << wk
                  << " alive_in_p11=" << alive_in_p11 << " LEAKED=" << leaked << " dt=" << dt << "s\n";
        return leaked == 0 ? 0 : 1;
    }
    return 1;
}
"""
    cpp_t = OUT / "hs_tiles.cpp"; bin_t = OUT / "hs_tiles"
    cpp_t.write_text(prefix_t + main_t, encoding="utf-8")
    compile_cpp(cpp_t, bin_t)

    # 2. hs_crowns.cpp (from crown15_server.cpp)
    prefix_c = cut_before_main(BASE / "crown15_server.cpp")
    main_c = r"""
static void crown_all_hits(const TwoBallAmbient& amb, int nc, const std::vector<int>& cdeg,
                           const uint32_t* adj_m, int c5, int c6, int c7,
                           const std::vector<PureDConfig>& cfgs, std::vector<int>& hits) {
    hits.clear();
    int phi[16];
    for (size_t ci = 0; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nc || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0; bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) { if (check_rot_amb(amb, nc, cfg, phi)) found = true; return; }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t cm = ((1u << nc) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cm &= adj_m[phi[nb]];
            while (cm) {
                int h = __builtin_ctz(cm); cm &= cm - 1;
                if (cdeg[h] != wd || __builtin_popcount(adj_m[h]) < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) hits.push_back(cfg.id);
    }
}

static std::vector<PureDConfig> load_bank_full(const std::string& path) {
    std::vector<PureDConfig> bank;
    std::ifstream fin(path); std::string line;
    while (std::getline(fin, line)) {
        if (line.rfind("CFG ", 0) != 0) continue;
        std::istringstream iss(line);
        std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
        iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
        int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2)), ne = std::stoi(ed_s.substr(6));
        std::string dstr = deg_s.substr(5);
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) { std::string uv; iss >> uv; size_t c = uv.find(':'); edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))}; }
        int V = r + m; std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
        };
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r, uf = -1; for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; } add_tri(i, j, uf); }
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue; if (dart_opp.count({b, a})) continue;
                int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                if (df != -1) add_tri(b, a, df);
            }
        }
        PureDConfig cfg; cfg.id = id_in; cfg.ring = r; cfg.m = m; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        for (int u = 0; u < m; ++u) {
            int gu = r + u; cfg.deg[u] = dstr[u] - '0';
            int start = *adj[gu].begin(), cur = start;
            do { cfg.rot[u].push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)}); cur = dart_opp[{gu, cur}]; } while (cur != start);
        }
        finalize_config(cfg);
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    std::string base_dir = argv[1], out_path = argv[2];
    auto bank = load_bank_full(base_dir + "/phase11_complete_567_pured_bank.txt");
    std::unordered_set<int> dead_ids;
    { std::ifstream fd(base_dir + "/dead_49k_crown15_p8.txt"); int x; while (fd >> x) dead_ids.insert(x); }
    std::vector<CrownEntry> entries;
    {
        std::ifstream fin(base_dir + "/all_49k_crown15.txt");
        int id, a, b, c, p, q, r, t0, t1, t2, t3, t4, t5, zp, zq, zr;
        while (fin >> id >> a >> b >> c >> p >> q >> r >> t0 >> t1 >> t2 >> t3 >> t4 >> t5 >> zp >> zq >> zr) {
            if (!dead_ids.count(id)) continue;
            CrownEntry e;
            e.C = {id, uint8_t(a), uint8_t(b), uint8_t(c), uint8_t(p), uint8_t(q), uint8_t(r),
                   {uint8_t(t0), uint8_t(t1), uint8_t(t2), uint8_t(t3), uint8_t(t4), uint8_t(t5)},
                   uint8_t(zp), uint8_t(zq), uint8_t(zr)};
            e.amb = build_crown15_ambient(e.C, e.nc12, e.nc, e.cdeg);
            if (e.amb.nh < 0) continue; // topo-impossible needs 0 configs!
            for (int u = 0; u < e.nc; ++u) {
                if (e.cdeg[u] == 5) e.c5++; else if (e.cdeg[u] == 6) e.c6++; else e.c7++;
                for (int v : e.amb.rot[u]) if (v < e.nc) e.adj_m[u] |= (1u << v);
            }
            entries.push_back(std::move(e));
        }
    }
    std::vector<std::vector<int>> all_hits(entries.size());
    std::atomic<size_t> nxt{0};
    std::vector<std::thread> ths;
    for (int th = 0; th < N_THREADS; ++th) ths.emplace_back([&]() {
        while (true) {
            size_t i = nxt.fetch_add(1);
            if (i >= entries.size()) break;
            const auto& e = entries[i];
            crown_all_hits(e.amb, e.nc, e.cdeg, e.adj_m, e.c5, e.c6, e.c7, bank, all_hits[i]);
        }
    });
    for (auto& th : ths) th.join();
    std::ofstream fout(out_path);
    int n_cov = 0, n_miss = 0;
    for (size_t i = 0; i < entries.size(); ++i) {
        if (all_hits[i].empty()) { n_miss++; continue; }
        n_cov++;
        fout << entries[i].C.id;
        for (int cid : all_hits[i]) fout << " " << cid;
        fout << "\n";
    }
    std::cout << "CROWNS_EXTRACT total_non_topo=" << entries.size() << " covered=" << n_cov << " miss=" << n_miss << "\n";
    return n_miss == 0 ? 0 : 1;
}
"""
    cpp_c = OUT / "hs_crowns.cpp"; bin_c = OUT / "hs_crowns"
    cpp_c.write_text(prefix_c + main_c, encoding="utf-8")
    compile_cpp(cpp_c, bin_c)

    # 3. hs_diamonds.cpp (from diamond12_server.cpp)
    prefix_d = cut_before_main(BASE / "diamond12_server.cpp")
    main_d = r"""
static void diam_all_hits(const TwoBallAmbient& amb, int nc, const std::vector<int>& cdeg,
                          const uint32_t* adj_m, int c5, int c6, int c7,
                          const std::vector<PureDConfig>& cfgs, std::vector<int>& hits) {
    hits.clear();
    int phi[16];
    for (size_t ci = 0; ci < cfgs.size(); ++ci) {
        const auto& cfg = cfgs[ci];
        if (cfg.m > nc || cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0; bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) { if (check_rot_amb(amb, nc, cfg, phi)) found = true; return; }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t cm = ((1u << nc) - 1u) & ~used;
            for (int nb : cfg.int_adj[u]) if (phi[nb] != -1) cm &= adj_m[phi[nb]];
            while (cm) {
                int h = __builtin_ctz(cm); cm &= cm - 1;
                if (cdeg[h] != wd || __builtin_popcount(adj_m[h]) < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) hits.push_back(cfg.id);
    }
}

static std::vector<PureDConfig> load_bank_full(const std::string& path) {
    std::vector<PureDConfig> bank;
    std::ifstream fin(path); std::string line;
    while (std::getline(fin, line)) {
        if (line.rfind("CFG ", 0) != 0) continue;
        std::istringstream iss(line);
        std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
        iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
        int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2)), ne = std::stoi(ed_s.substr(6));
        std::string dstr = deg_s.substr(5);
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) { std::string uv; iss >> uv; size_t c = uv.find(':'); edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))}; }
        int V = r + m; std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
        };
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r, uf = -1; for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; } add_tri(i, j, uf); }
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue; if (dart_opp.count({b, a})) continue;
                int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                if (df != -1) add_tri(b, a, df);
            }
        }
        PureDConfig cfg; cfg.id = id_in; cfg.ring = r; cfg.m = m; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        for (int u = 0; u < m; ++u) {
            int gu = r + u; cfg.deg[u] = dstr[u] - '0';
            int start = *adj[gu].begin(), cur = start;
            do { cfg.rot[u].push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)}); cur = dart_opp[{gu, cur}]; } while (cur != start);
        }
        finalize_config(cfg);
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    std::string base_dir = argv[1], out_path = argv[2];
    auto bank = load_bank_full(base_dir + "/phase11_complete_567_pured_bank.txt");
    std::unordered_set<int> dead_ids;
    { std::ifstream fd(base_dir + "/dead_41k_diamond12_p11.txt"); int x; while (fd >> x) dead_ids.insert(x); }
    std::vector<DiamEntry> entries;
    {
        std::ifstream fin(base_dir + "/all_41k_diamond12.txt");
        int id, u, v, p, x, t0, t1, q, r, fpu, fpv, fxu, fxv;
        while (fin >> id >> u >> v >> p >> x >> t0 >> t1 >> q >> r >> fpu >> fpv >> fxu >> fxv) {
            if (!dead_ids.count(id)) continue;
            DiamEntry e;
            e.D = {id, uint8_t(u), uint8_t(v), uint8_t(p), uint8_t(x), uint8_t(t0), uint8_t(t1),
                   uint8_t(q), uint8_t(r), uint8_t(fpu), uint8_t(fpv), uint8_t(fxu), uint8_t(fxv)};
            e.amb = build_diamond12_ambient(e.D, e.nc, e.cdeg);
            if (e.amb.nh < 0) continue;
            for (int i = 0; i < e.nc; ++i) {
                if (e.cdeg[i] == 5) e.c5++; else if (e.cdeg[i] == 6) e.c6++; else e.c7++;
                for (int nb : e.amb.rot[i]) if (nb < e.nc) e.adj_m[i] |= (1u << nb);
            }
            entries.push_back(std::move(e));
        }
    }
    std::vector<std::vector<int>> all_hits(entries.size());
    std::atomic<size_t> nxt{0};
    std::vector<std::thread> ths;
    for (int th = 0; th < N_THREADS; ++th) ths.emplace_back([&]() {
        while (true) {
            size_t i = nxt.fetch_add(1);
            if (i >= entries.size()) break;
            const auto& e = entries[i];
            diam_all_hits(e.amb, e.nc, e.cdeg, e.adj_m, e.c5, e.c6, e.c7, bank, all_hits[i]);
        }
    });
    for (auto& th : ths) th.join();
    std::ofstream fout(out_path);
    int n_cov = 0, n_miss = 0;
    for (size_t i = 0; i < entries.size(); ++i) {
        if (all_hits[i].empty()) { n_miss++; continue; }
        n_cov++;
        fout << entries[i].D.id;
        for (int cid : all_hits[i]) fout << " " << cid;
        fout << "\n";
    }
    std::cout << "DIAMONDS_EXTRACT total_non_topo=" << entries.size() << " covered=" << n_cov << " miss=" << n_miss << "\n";
    return n_miss == 0 ? 0 : 1;
}
"""
    cpp_d = OUT / "hs_diamonds.cpp"; bin_d = OUT / "hs_diamonds"
    cpp_d.write_text(prefix_d + main_d, encoding="utf-8")
    compile_cpp(cpp_d, bin_d)

    # 4. hs_dag.cpp (from dag_edge_bank_sweeper.cpp)
    prefix_g = cut_before_main(BASE / "dag_edge_bank_sweeper.cpp")
    main_g = r"""
static void find_all_bank_killers(const TileCoreTopo& T, const std::vector<int>& pdeg_flat,
                                  uint32_t known_mask, uint32_t req_mask,
                                  const std::vector<PureDConfig>& bank, std::vector<int>& hits) {
    hits.clear();
    if (req_mask == 0) return;
    int hdeg[32]; int c5 = 0, c6 = 0, c7 = 0;
    for (int u = 0; u < T.nh; ++u) {
        hdeg[u] = T.base_deg[u];
        if ((known_mask >> u) & 1u) { if (hdeg[u] == 5) c5++; else if (hdeg[u] == 6) c6++; else c7++; }
    }
    for (int k = 0; k < T.np_tot; ++k) {
        int u = T.nh + k; hdeg[u] = pdeg_flat[k];
        if ((known_mask >> u) & 1u) { if (hdeg[u] == 5) c5++; else if (hdeg[u] == 6) c6++; else c7++; }
    }
    uint32_t dmask[8] = {0};
    for (int u = 0; u < T.ncore; ++u) if ((known_mask >> u) & 1u) dmask[hdeg[u]] |= (1u << u);
    bool amb_built = false; TwoBallAmbient amb; std::vector<uint8_t> in_S; std::vector<int> S_list;
    int phi[16];
    for (const auto& cfg : bank) {
        if (cfg.c5 > c5 || cfg.c6 > c6 || cfg.c7 > c7) continue;
        bool any_req = false;
        for (int u = 0; u < cfg.m; ++u) if (dmask[cfg.deg[u]] & req_mask) { any_req = true; break; }
        if (!any_req) continue;
        for (int i = 0; i < cfg.m; ++i) phi[i] = -1;
        uint32_t used = 0; bool found = false;
        auto rec = [&](auto& self, int k) -> void {
            if (found) return;
            if (k == cfg.m) {
                if ((used & req_mask) == 0) return;
                if (!amb_built) { int nc_chk = 0; amb = build_wheel_ambient_d567(T.d, T.w, T.s, pdeg_flat, nc_chk); in_S.assign(amb.V, 0); amb_built = true; }
                S_list.clear();
                for (int u = 0; u < T.ncore; ++u) { if ((used >> u) & 1u) { in_S[u] = 1; S_list.push_back(u); } else in_S[u] = 0; }
                PureDConfig ex;
                int r = extract_full_config(amb, in_S, S_list, 14, ex);
                for (int u : S_list) in_S[u] = 0;
                if (r == cfg.ring && canonical_disk_key(r, cfg.m, ex.edges) == cfg.canon_key) found = true;
                return;
            }
            int u = cfg.order[k], wd = cfg.deg[u], nd = (int)cfg.int_adj[u].size();
            uint32_t req = 0;
            uint32_t cm = dmask[wd] & ~used;
            for (int nb : cfg.int_adj[u]) {
                if (phi[nb] != -1) {
                    req |= (1u << phi[nb]);
                    cm &= T.hadj[phi[nb]];
                }
            }
            while (cm) {
                int h = __builtin_ctz(cm); cm &= cm - 1;
                if ((T.hadj[h] & used) != req) continue;
                if (T.hadj_deg[h] < nd) continue;
                phi[u] = h; used |= (1u << h);
                self(self, k + 1);
                phi[u] = -1; used &= ~(1u << h);
                if (found) return;
            }
        };
        rec(rec, 0);
        if (found) hits.push_back(cfg.id);
    }
}

int main(int argc, char** argv) {
    std::string base_dir = argv[1], out_path = argv[2];
    auto bank = load_cfg_bank(base_dir + "/phase11_complete_567_pured_bank.txt");
    assert((int)bank.size() == 2893);
    // Load which vtx/edge IDs were actually dead in phase10_dag_edges_dead.txt!
    std::unordered_map<int, std::unordered_set<int>> dead_v_by_tid, dead_e_by_tid;
    {
        std::ifstream fd(base_dir + "/phase10_dag_edges_dead.txt");
        std::string tag; int tid, nv, ne, x;
        while (fd >> tag >> tid >> nv >> ne) {
            for (int i = 0; i < nv; ++i) { fd >> x; dead_v_by_tid[tid].insert(x); }
            for (int i = 0; i < ne; ++i) { fd >> x; dead_e_by_tid[tid].insert(x); }
        }
    }
    struct VItem { int vid, sec, t2, t3; };
    struct EItem { int eid, spoke_i, si_t2, si_t3, so_t2, so_t3; };
    struct TileBlock { int tid, d, w[7], s[7]; std::vector<VItem> vtxs; std::vector<EItem> edges; };
    std::vector<TileBlock> blocks;
    {
        std::ifstream fin(base_dir + "/phase10_dag_edges_in.txt");
        std::string tag;
        while (fin >> tag) {
            if (tag == "TILE") {
                TileBlock B{}; std::string ws, ss; int nv, ne;
                fin >> B.tid >> B.d >> ws >> ss >> nv >> ne;
                for (int i = 0; i < B.d; ++i) { B.w[i] = ws[i] - '0'; B.s[i] = ss[i] - '0'; }
                B.vtxs.resize(nv); B.edges.resize(ne);
                for (int k = 0; k < nv; ++k) { std::string vt; fin >> vt >> B.vtxs[k].vid >> B.vtxs[k].sec >> B.vtxs[k].t2 >> B.vtxs[k].t3; }
                for (int k = 0; k < ne; ++k) { std::string et; fin >> et >> B.edges[k].eid >> B.edges[k].spoke_i >> B.edges[k].si_t2 >> B.edges[k].si_t3 >> B.edges[k].so_t2 >> B.edges[k].so_t3; }
                if (dead_v_by_tid.count(B.tid) || dead_e_by_tid.count(B.tid)) blocks.push_back(std::move(B));
            }
        }
    }
    std::vector<std::vector<std::vector<int>>> block_hits(blocks.size());
    std::atomic<size_t> nxt{0};
    std::atomic<int> tot_cov{0}, tot_miss{0};
    std::vector<std::thread> ths;
    for (int th = 0; th < N_THREADS; ++th) ths.emplace_back([&]() {
        while (true) {
            size_t bi = nxt.fetch_add(1);
            if (bi >= blocks.size()) break;
            const auto& B = blocks[bi];
            const auto& dv_set = dead_v_by_tid[B.tid];
            const auto& de_set = dead_e_by_tid[B.tid];
            TileCoreTopo T = build_tile_core_topo(B.d, B.w, B.s);
            uint32_t base_mask = (1u << T.nh) - 1u;
            std::unordered_set<uint64_t> dead_sec_st;
            std::vector<int> h;
            for (const auto& v : B.vtxs) {
                if (!dv_set.count(v.vid)) continue;
                std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                apply_sector_state(T, v.sec, v.t2, v.t3, pd, pm);
                find_all_bank_killers(T, pd, base_mask | pm, pm, bank, h);
                if (!h.empty()) {
                    dead_sec_st.insert((uint64_t(v.sec) << 16) | (uint64_t(v.t2) << 8) | uint64_t(v.t3));
                    block_hits[bi].push_back(h);
                    tot_cov.fetch_add(1, std::memory_order_relaxed);
                } else tot_miss.fetch_add(1, std::memory_order_relaxed);
            }
            for (const auto& e : B.edges) {
                if (!de_set.count(e.eid)) continue;
                int prev = (e.spoke_i + B.d - 1) % B.d;
                uint64_t k_in  = (uint64_t(prev) << 16) | (uint64_t(e.si_t2) << 8) | uint64_t(e.si_t3);
                uint64_t k_out = (uint64_t(e.spoke_i) << 16) | (uint64_t(e.so_t2) << 8) | uint64_t(e.so_t3);
                if (dead_sec_st.count(k_in) || dead_sec_st.count(k_out)) continue; // already killed by dead vtx!
                std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
                apply_sector_state(T, prev, e.si_t2, e.si_t3, pd, pm);
                apply_sector_state(T, e.spoke_i, e.so_t2, e.so_t3, pd, pm);
                find_all_bank_killers(T, pd, base_mask | pm, pm, bank, h);
                if (!h.empty()) { block_hits[bi].push_back(h); tot_cov.fetch_add(1, std::memory_order_relaxed); }
                else tot_miss.fetch_add(1, std::memory_order_relaxed);
            }
        }
    });
    for (auto& th : ths) th.join();
    std::ofstream fout(out_path);
    int idx = 0;
    for (const auto& bh : block_hits) for (const auto& h : bh) {
        fout << idx++;
        for (int cid : h) fout << " " << cid;
        fout << "\n";
    }
    std::cout << "DAG_EXTRACT covered=" << tot_cov.load() << " miss=" << tot_miss.load() << "\n";
    return tot_miss.load() == 0 ? 0 : 1;
}
"""
    cpp_g = OUT / "hs_dag.cpp"; bin_g = OUT / "hs_dag"
    cpp_g.write_text(prefix_g + main_g, encoding="utf-8")
    compile_cpp(cpp_g, bin_g)
    return bin_t, bin_c, bin_d, bin_g


def solve_hitting_set_milp(n_cfgs: int, hyperedges: list[tuple[int, ...]], pinned: set[int]) -> list[int]:
    """Exact minimum-cardinality hitting set via pinned elimination + deduplication + HiGHS MILP!"""
    # 1. Remove any hyperedge already hit by a pinned config!
    rem = [he for he in hyperedges if not any(c in pinned for c in he)]
    # 2. Deduplicate identical hyperedges
    uniq = sorted({tuple(sorted(set(he))) for he in rem}, key=len)
    # 3. Any singleton hyperedge MUST be pinned!
    must = set(pinned)
    changed = True
    while changed:
        changed = False
        nxt = []
        for he in uniq:
            if any(c in must for c in he):
                continue
            if len(he) == 1:
                must.add(he[0]); changed = True
            else:
                nxt.append(he)
        uniq = nxt
    print(f"  After singleton/pinned reduction: pinned={len(must)}, remaining multi-hit hyperedges={len(uniq)}", flush=True)
    if not uniq:
        return sorted(must)

    # 4. Fast superset elimination (for small sets len <= 6, drop supersets!)
    by_elem: dict[int, list[int]] = {}
    kept: list[tuple[int, ...]] = []
    kept_sets: list[frozenset[int]] = []
    for he in uniq:
        s_he = frozenset(he)
        # Check if any existing kept set is a subset of s_he: pick rarest element of he!
        subsumed = False
        for c in he:
            for ki in by_elem.get(c, ()):
                if kept_sets[ki].issubset(s_he):
                    subsumed = True
                    break
            if subsumed:
                break
        if subsumed:
            continue
        ki_new = len(kept)
        kept.append(he)
        kept_sets.append(s_he)
        # Index on ONE element (shortest posting list!) -> exact subset check still works because
        # if A subset B, A's indexed element MUST lie in B!
        best_c = min(he, key=lambda c: len(by_elem.get(c, ())))
        by_elem.setdefault(best_c, []).append(ki_new)
    print(f"  After EXACT superset elimination: {len(uniq)} -> {len(kept)} minimal hyperedges!", flush=True)

    # 5. Solve EXACT MILP over active configs!
    active_cfgs = sorted({c for he in kept for c in he})
    c2i = {c: i for i, c in enumerate(active_cfgs)}
    m = len(active_cfgs); n_e = len(kept)
    ri, cj, vl = [], [], []
    for ei, he in enumerate(kept):
        for c in he:
            ri.append(ei); cj.append(c2i[c]); vl.append(1.0)
    A = coo_matrix((vl, (ri, cj)), shape=(n_e, m)).tocsc()
    res = milp(
        c=np.ones(m, dtype=float),
        integrality=np.ones(m, dtype=int),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lb=np.ones(n_e, dtype=float), ub=np.full(n_e, np.inf)),
        options={"time_limit": 120.0, "mip_rel_gap": 0.0},
    )
    print(f"  HiGHS MILP status={res.status} ({res.message}), active_chosen={int(round(res.fun))}/{m}", flush=True)
    chosen = set(must)
    for i, val in enumerate(res.x):
        if val > 0.5:
            chosen.add(active_cfgs[i])
    # Verify 100% coverage of ALL original hyperedges!
    for he in hyperedges:
        assert any(c in chosen for c in he), f"Missed hyperedge {he}!"
    return sorted(chosen)


def main():
    t0 = time.time()
    print("=== STEP 4B: PHASE 11 {5, 6, 7} r <= 14 PURE-D BANK HITTING-SET COMPRESSION ===", flush=True)
    bin_t, bin_c, bin_d, bin_g = build_all_extractors()
    print(f"Compiled all 4 C++ extractors in {time.time()-t0:.1f}s!", flush=True)

    h_tiles = OUT / "p11_hits_tiles.txt"
    h_crowns = OUT / "p11_hits_crowns.txt"
    h_diams = OUT / "p11_hits_diams.txt"
    h_dag = OUT / "p11_hits_dag.txt"

    for name, cmd in [
        ("TILES", [str(bin_t), "EXTRACT", str(BASE), str(h_tiles)]),
        ("CROWNS", [str(bin_c), str(BASE), str(h_crowns)]),
        ("DIAMONDS", [str(bin_d), str(BASE), str(h_diams)]),
        ("DAG", [str(bin_g), str(BASE), str(h_dag)]),
    ]:
        ts = time.time()
        out = subprocess.run(cmd, check=True, capture_output=True, text=True)
        print(f"  [{name}] {out.stdout.strip()} ({time.time()-ts:.1f}s)", flush=True)

    # Load all hyperedges + pinned wedge2 killers + t57_5 (CFG 1959)!
    def load_hits(p: Path):
        out = []
        for ln in open(p):
            ps = [int(x) for x in ln.split()]
            if len(ps) >= 2:
                out.append(tuple(ps[1:]))
        return out

    he_tiles = load_hits(h_tiles)
    he_crowns = load_hits(h_crowns)
    he_diams = load_hits(h_diams)
    he_dag = load_hits(h_dag)
    w2_ids = {int(ln.split()[9]) for ln in open(BASE / "phase10_dead_wedge2.txt") if ln.split()}
    pinned = set(w2_ids) | {1959}  # 146 wedge2 killers + t57_5 (CFG 1959)

    print(
        f"Loaded hyperedges: tiles={len(he_tiles):,}, crowns={len(he_crowns):,}, "
        f"diamonds={len(he_diams):,}, dag={len(he_dag):,}, pinned(wedge2+t57_5)={len(pinned)}",
        flush=True,
    )

    all_he = he_tiles + he_crowns + he_diams + he_dag
    chosen = solve_hitting_set_milp(2893, all_he, pinned)
    print(f"\n*** COMPRESSED PHASE 11 BANK: 2,893 -> {len(chosen)} VERIFIED r <= 14 PURE-D CONFIGS (SAVED {2893 - len(chosen)} CONFIGS, {-100*(2893-len(chosen))/2893:.1f}%)!! ***", flush=True)

    # Write compressed bank and subset IDs!
    sub_ids_path = OUT / "phase11_compressed_ids.txt"
    sub_ids_path.write_text("\n".join(map(str, chosen)) + "\n", encoding="utf-8")
    orig_lines = [ln for ln in open(BASE / "phase11_complete_567_pured_bank.txt") if ln.startswith("CFG ")]
    chosen_set = set(chosen)
    comp_lines = [orig_lines[i] for i in chosen]
    comp_bank_path = OUT / "phase11_compressed_567_pured_bank.txt"
    comp_bank_path.write_text("".join(comp_lines), encoding="utf-8")

    # Ring histogram of compressed bank!
    r_hist = Counter(int(ln.split()[2].split("=")[1]) for ln in comp_lines)
    print(f"Compressed bank r-histogram: {dict(sorted(r_hist.items()))}", flush=True)

    # INDEPENDENT FROM-SCRATCH VERIFICATION OF TILES + WHEEL-AC WITH COMPRESSED BANK ONLY!
    ver = subprocess.run([str(bin_t), "VERIFY", str(BASE), str(sub_ids_path)], check=True, capture_output=True, text=True)
    print(f"FROM-SCRATCH VERIFICATION: {ver.stdout.strip()}", flush=True)
    assert "LEAKED=0" in ver.stdout

    # Also double-check every hyperedge in crowns, diamonds, dag, wedge2, t57_5!
    assert all(any(c in chosen_set for c in he) for he in he_crowns)
    assert all(any(c in chosen_set for c in he) for he in he_diams)
    assert all(any(c in chosen_set for c in he) for he in he_dag)
    assert w2_ids.issubset(chosen_set) and 1959 in chosen_set

    summary = {
        "original_bank_size": 2893,
        "compressed_bank_size": len(chosen),
        "steinberger_2010_r16_size": 2822,
        "beats_steinberger_2010_count": len(chosen) < 2822,
        "reduction_count": 2893 - len(chosen),
        "reduction_pct": round(100.0 * (2893 - len(chosen)) / 2893, 2),
        "r_histogram": dict(sorted(r_hist.items())),
        "max_ring_size": max(r_hist.keys()),
        "verified_tiles_leaked": 0,
        "verified_crowns_covered": len(he_crowns),
        "verified_diamonds_covered": len(he_diams),
        "verified_dag_covered": len(he_dag),
        "verified_wedge2_pinned": len(w2_ids),
        "verified_t57_5_id": 1959,
        "wall_seconds": round(time.time() - t0, 1),
    }
    (OUT / "phase11_compression_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Saved {comp_bank_path.name} & phase11_compression_summary.json ({time.time()-t0:.1f}s)!", flush=True)


if __name__ == "__main__":
    main()
