#!/usr/bin/env python3
"""
Exact 10-Second C++ Audit of WHICH dead `crown15` (539) and dead `diamond12` (2,458) ACTUALLY reopen
when outer `7` vertices (`zp, zq, zr` for `(I,I,I)` crown15; `fpu, fpv, fxu, fxv` for `(I,I)` diamond12)
are relaxed to `9+` (i.e., forbidden from being matched as interior deg-7 vertices of any Pure-D config)!

Also checks whether any actually-reopened crown15 or diamond12 violates `phase11_om0_minseam_exact_int.npz`!
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
import verify_steinberger_567_r14_exact_int as v567


def cut_before_main(src_path: Path) -> str:
    txt = src_path.read_text(encoding="utf-8")
    idx = txt.rfind("\nint main(")
    assert idx != -1
    return txt[:idx]


def main():
    t0 = time.time()
    print("=== EXACT C++ REOPENING AUDIT: dead_49k_crown15 & dead_41k_diamond12 (outer 7 -> 9+) ===", flush=True)

    # 1. Compile reopen_c15 from crown15_server.cpp
    prefix_c = cut_before_main(BASE / "crown15_server.cpp")
    main_c = r"""
static bool is_killed_clamped(const TwoBallAmbient& amb, int nc, const std::vector<int>& cdeg,
                              const uint32_t* adj_m, int c5, int c6, int c7,
                              const std::vector<PureDConfig>& cfgs) {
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
        if (found) return true;
    }
    return false;
}

static std::vector<PureDConfig> load_p11_bank(const std::string& path) {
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
            std::vector<int> cyc;
            while (true) { cyc.push_back(cur); auto it = dart_opp.find({gu, cur}); if (it == dart_opp.end()) break; cur = it->second; if (cur == start) break; }
            for (int nb : cyc) cfg.rot[u].push_back(nb >= r ? Slot{0, (uint8_t)(nb - r)} : Slot{1, (uint8_t)nb});
        }
        cfg.int_adj.assign(m, {});
        for (auto [u, v] : edges) if (u >= r && v >= r) { cfg.int_adj[u - r].push_back(v - r); cfg.int_adj[v - r].push_back(u - r); }
        cfg.c5 = cfg.c6 = cfg.c7 = 0;
        for (int u = 0; u < m; ++u) { if (cfg.deg[u] == 5) cfg.c5++; else if (cfg.deg[u] == 6) cfg.c6++; else cfg.c7++; }
        std::vector<int> vis(m, 0); int s0 = 0;
        for (int u = 1; u < m; ++u) if (cfg.deg[u] > cfg.deg[s0] || (cfg.deg[u] == cfg.deg[s0] && cfg.int_adj[u].size() > cfg.int_adj[s0].size())) s0 = u;
        cfg.order.push_back(s0); vis[s0] = 1;
        while ((int)cfg.order.size() < m) {
            int best = -1, bs = -1;
            for (int u = 0; u < m; ++u) if (!vis[u]) {
                int lnk = 0; for (int nb : cfg.int_adj[u]) if (vis[nb]) lnk++;
                if (lnk == 0) continue;
                int sc = lnk * 100 + cfg.deg[u] * 10 + (int)cfg.int_adj[u].size();
                if (sc > bs) { bs = sc; best = u; }
            }
            cfg.order.push_back(best); vis[best] = 1;
        }
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    auto bank = load_p11_bank(argv[1]);
    std::unordered_set<int> dead_ids;
    { std::ifstream fd(argv[2]); int id; while (fd >> id) dead_ids.insert(id); }
    std::ifstream fa(argv[3]);
    std::ofstream fo(argv[4]);
    int id, a_, b_, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp_, zq_, zr_;
    int tot = 0, topo = 0, still_dead = 0, reopened = 0;
    while (fa >> id >> a_ >> b_ >> c_ >> p_ >> q_ >> r_
              >> t0_ >> t1_ >> t2_ >> t3_ >> t4_ >> t5_
              >> zp_ >> zq_ >> zr_) {
        if (!dead_ids.count(id)) continue;
        Crown15 C{id, (uint8_t)a_, (uint8_t)b_, (uint8_t)c_, (uint8_t)p_, (uint8_t)q_, (uint8_t)r_,
                  {(uint8_t)t0_, (uint8_t)t1_, (uint8_t)t2_, (uint8_t)t3_, (uint8_t)t4_, (uint8_t)t5_},
                  (uint8_t)zp_, (uint8_t)zq_, (uint8_t)zr_};
        tot++;
        int nc12, nc; std::vector<int> cdeg;
        TwoBallAmbient amb = build_crown15_ambient(C, nc12, nc, cdeg);
        if (amb.nh < 0) { topo++; still_dead++; continue; }
        // Relax ONLY outer z-vertices (h >= nc12) with cdeg[h] == 7 to 99!
        for (int h = nc12; h < nc; ++h) if (cdeg[h] == 7) cdeg[h] = 99;
        uint32_t adj_m[16] = {0}; int c5=0, c6=0, c7=0;
        for (int h = 0; h < nc; ++h) {
            if (cdeg[h]==5) c5++; else if (cdeg[h]==6) c6++; else if (cdeg[h]==7) c7++;
            for (int nb : amb.rot[h]) if (nb < nc) adj_m[h] |= (1u << nb);
        }
        if (is_killed_clamped(amb, nc, cdeg, adj_m, c5, c6, c7, bank)) {
            still_dead++;
        } else {
            reopened++;
            fo << id << "\n";
        }
    }
    std::cout << "C15_REOPEN tot_dead=" << tot << " topo=" << topo << " still_dead=" << still_dead << " REOPENED=" << reopened << "\n";
    return 0;
}
"""
    cpp_c = EXP / "reopen_c15.cpp"; bin_c = EXP / "reopen_c15"
    cpp_c.write_text(prefix_c + main_c, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-std=c++17", str(cpp_c), "-o", str(bin_c)], check=True)

    # 2. Compile reopen_d12 from diamond12_server.cpp
    prefix_d = cut_before_main(BASE / "diamond12_server.cpp")
    main_d = main_c.replace(
        "int id, a_, b_, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp_, zq_, zr_;",
        "int id, u_, v_, p_, x_, t0_, t1_, q_, r_, fpu_, fpv_, fxu_, fxv_;"
    ).replace(
        """    while (fa >> id >> a_ >> b_ >> c_ >> p_ >> q_ >> r_
              >> t0_ >> t1_ >> t2_ >> t3_ >> t4_ >> t5_
              >> zp_ >> zq_ >> zr_) {
        if (!dead_ids.count(id)) continue;
        Crown15 C{id, (uint8_t)a_, (uint8_t)b_, (uint8_t)c_, (uint8_t)p_, (uint8_t)q_, (uint8_t)r_,
                  {(uint8_t)t0_, (uint8_t)t1_, (uint8_t)t2_, (uint8_t)t3_, (uint8_t)t4_, (uint8_t)t5_},
                  (uint8_t)zp_, (uint8_t)zq_, (uint8_t)zr_};
        tot++;
        int nc12, nc; std::vector<int> cdeg;
        TwoBallAmbient amb = build_crown15_ambient(C, nc12, nc, cdeg);
        if (amb.nh < 0) { topo++; still_dead++; continue; }
        // Relax ONLY outer z-vertices (h >= nc12) with cdeg[h] == 7 to 99!
        for (int h = nc12; h < nc; ++h) if (cdeg[h] == 7) cdeg[h] = 99;""",
        """    while (fa >> id >> u_ >> v_ >> p_ >> x_ >> t0_ >> t1_ >> q_ >> r_
              >> fpu_ >> fpv_ >> fxu_ >> fxv_) {
        if (!dead_ids.count(id)) continue;
        Diamond12 D{id, (uint8_t)u_, (uint8_t)v_, (uint8_t)p_, (uint8_t)x_, (uint8_t)t0_, (uint8_t)t1_,
                    (uint8_t)q_, (uint8_t)r_, (uint8_t)fpu_, (uint8_t)fpv_, (uint8_t)fxu_, (uint8_t)fxv_};
        tot++;
        int nc; std::vector<int> cdeg;
        TwoBallAmbient amb = build_diamond12_ambient(D, nc, cdeg);
        if (amb.nh < 0) { topo++; still_dead++; continue; }
        // Relax ONLY outer f-vertices (h >= 8) with cdeg[h] == 7 to 99!
        for (int h = 8; h < nc; ++h) if (cdeg[h] == 7) cdeg[h] = 99;"""
    ).replace("C15_REOPEN", "D12_REOPEN")

    cpp_d = EXP / "reopen_d12.cpp"; bin_d = EXP / "reopen_d12"
    cpp_d.write_text(prefix_d + main_d, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-std=c++17", str(cpp_d), "-o", str(bin_d)], check=True)
    print(f"[1] Compiled reopen_c15 & reopen_d12 ({time.time()-t0:.2f}s)", flush=True)

    bank = BASE / "phase11_complete_567_pured_bank.txt"
    c15_out = EXP / "reopened_c15_ids.txt"
    d12_out = EXP / "reopened_d12_ids.txt"
    r_c = subprocess.run([str(bin_c), str(bank), str(BASE / "dead_49k_crown15_p8.txt"), str(BASE / "all_49k_crown15.txt"), str(c15_out)], capture_output=True, text=True, check=True)
    print("  " + r_c.stdout.strip(), flush=True)
    r_d = subprocess.run([str(bin_d), str(bank), str(BASE / "dead_41k_diamond12_p11.txt"), str(BASE / "all_41k_diamond12.txt"), str(d12_out)], capture_output=True, text=True, check=True)
    print("  " + r_d.stdout.strip(), flush=True)

    # Check how many ACTUALLY reopened c15 & d12 violate phase11_om0_minseam_exact_int.npz!
    reop_c15 = {int(ln.strip()) for ln in open(c15_out) if ln.strip()}
    reop_d12 = {int(ln.strip()) for ln in open(d12_out) if ln.strip()}

    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())
    def lm(k, v): return {tuple(int(x) for x in kk): int(vv) for kk, vv in zip(cert[k].tolist(), cert[v].tolist())}
    al5, al6, al7, psi, phi = lm("a5_keys","al5"), lm("a6_keys","al6"), lm("a7_keys","al7"), lm("p_keys","psi"), lm("s_keys","phi")

    vc15 = 0; mc15 = 0
    for ln in open(BASE / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] not in reop_c15: continue
        cc = tuple(p[1:])
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        vals = []
        for cr in (r0, r1, r2):
            a = cr[0]
            c12 = (cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14])
            pk = v567.canon_p12(c12); ak = v567.canon_root_c15(cr)
            if a == 5 and ak in al5: vals.append(al5[ak])
            elif a == 6 and ak in al6: vals.append(al6[ak])
            elif a == 7 and ak in al7: vals.append(al7[ak])
            elif pk in psi: vals.append(psi[pk])
            else: vals = None; break
        if vals is not None and sum(vals) < 0:
            vc15 += 1; mc15 = min(mc15, sum(vals))

    vd12 = 0; md12 = 0
    for ln in open(BASE / "all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] not in reop_d12: continue
        u_,v_,p_,x_,t0_,t1,q,r,fpu,fpv,fxu,fxv = p[1:]
        sb1 = v567.canon_s10((u_,v_,p_,x_,t1,q,t0_,r,fpu,fxu))
        sb2 = v567.canon_s10((v_,u_,x_,p_,r,t0_,q,t1,fxv,fpv))
        if sb1 in phi and sb2 in phi and phi[sb1] + phi[sb2] < 0:
            vd12 += 1; md12 = min(md12, phi[sb1] + phi[sb2])

    print(f"[2] Against phase11_om0: violated reopened c15 = {vc15}/{len(reop_c15)} (min={mc15/S:.6f}), violated reopened d12 = {vd12}/{len(reop_d12)} (min={md12/S:.6f}) [{time.time()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
