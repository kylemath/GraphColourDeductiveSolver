#!/usr/bin/env python3
"""
Exact 10-Second C++ Audit of WHICH `phase10_dead_dag_edges_by_mid.json` (23,883) and
`phase10_dead_wedge2.txt` (189) ACTUALLY reopen at `dist == 2` when ALL distance-2 vertices
(`s[0..d-1]` AND `t2, t3`) with degree 7 are masked out (`7 -> 9+`, forbidden from interior)!

Also runs a 100% negative control (masking ALL distance-2 vertices `{5,6,7}` -> must reopen ~100%)
and evaluates how many of the 3,879 lifted tiles STILL stay `< 0` under `clamped_I_147k_zeroB7_exact_int.npz`!
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(OUT))


def main():
    t0 = time.time()
    print("=== EXACT C++ dist==2 REOPENING AUDIT: 23,883 dead_dag + 189 dead_wedge2 (dist-2 7->9+) ===", flush=True)

    src = (BASE / "dag_edge_bank_sweeper.cpp").read_text(encoding="utf-8")
    idx = src.rfind("\nint main(")
    assert idx != -1
    prefix = src[:idx]

    main_cpp = r"""
int main(int argc, char** argv) {
    // argv[1] = bank_txt, argv[2] = mode ("REOPEN7" or "NEGCTRL"), argv[3] = dag_in, argv[4] = wedge_in, argv[5] = out_reop_dag, argv[6] = out_reop_wedge
    auto bank = load_cfg_bank(argv[1]);
    std::string mode = argv[2];
    bool mask_all_d2 = (mode == "NEGCTRL");

    std::ifstream fd(argv[3]);
    std::ofstream fod(argv[5]);
    int mid, d, sp, a0, b0, a1, b1;
    std::string ws, ss;
    int dag_tot = 0, dag_still = 0, dag_reop = 0;
    std::unordered_map<int, TileCoreTopo> topo_cache;
    while (fd >> mid >> d >> ws >> ss >> sp >> a0 >> b0 >> a1 >> b1) {
        dag_tot++;
        auto it = topo_cache.find(mid);
        if (it == topo_cache.end()) {
            int w[7], s[7];
            for (int i = 0; i < d; ++i) { w[i] = ws[i] - '0'; s[i] = ss[i] - '0'; }
            it = topo_cache.emplace(mid, build_tile_core_topo(d, w, s)).first;
        }
        const TileCoreTopo& T = it->second;
        int prev = (sp + d - 1) % d;
        std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
        apply_sector_state(T, prev, a0, b0, pd, pm);
        apply_sector_state(T, sp, a1, b1, pd, pm);

        uint32_t km = (1u << (1 + d)) - 1u; // u and w[0..d-1] are dist<=1 -> ALWAYS <=7!
        for (int i = 0; i < d; ++i) {
            int u_s = 1 + d + i;
            if (!mask_all_d2 && T.base_deg[u_s] != 7) km |= (1u << u_s);
        }
        uint32_t pm_ok = 0;
        for (int k = 0; k < T.np_tot; ++k) {
            int u_p = T.nh + k;
            if (((pm >> u_p) & 1u) && !mask_all_d2 && pd[k] != 7) {
                km |= (1u << u_p);
                pm_ok |= (1u << u_p);
            }
        }
        // Notice req_mask: allow ANY config embedding in km (even without touching pm, if tile+s+p killed it,
        // wait: req_mask = km so ANY killer in km counts! For a surviving U_144k tile, no killer embeds in base_mask alone!)
        if (find_bank_killer(T, pd, km, km, bank) >= 0) {
            dag_still++;
        } else {
            dag_reop++;
            fod << mid << " " << sp << " " << a0 << " " << b0 << " " << a1 << " " << b1 << "\n";
        }
    }

    std::ifstream fw(argv[4]);
    std::ofstream fow(argv[6]);
    int km_w, w_a0, w_b0, w_a1, w_b1, w_a2, w_b2;
    int w_tot = 0, w_still = 0, w_reop = 0;
    while (fw >> mid >> d >> ws >> ss >> km_w >> w_a0 >> w_b0 >> w_a1 >> w_b1 >> w_a2 >> w_b2) {
        w_tot++;
        auto it = topo_cache.find(mid);
        if (it == topo_cache.end()) {
            int w[7], s[7];
            for (int i = 0; i < d; ++i) { w[i] = ws[i] - '0'; s[i] = ss[i] - '0'; }
            it = topo_cache.emplace(mid, build_tile_core_topo(d, w, s)).first;
        }
        const TileCoreTopo& T = it->second;
        int prev = (km_w + d - 1) % d, nxt = (km_w + 1) % d;
        std::vector<int> pd(T.np_tot, 6); uint32_t pm = 0;
        apply_sector_state(T, prev, w_a0, w_b0, pd, pm);
        apply_sector_state(T, km_w, w_a1, w_b1, pd, pm);
        apply_sector_state(T, nxt, w_a2, w_b2, pd, pm);

        uint32_t km = (1u << (1 + d)) - 1u;
        for (int i = 0; i < d; ++i) {
            int u_s = 1 + d + i;
            if (!mask_all_d2 && T.base_deg[u_s] != 7) km |= (1u << u_s);
        }
        for (int k = 0; k < T.np_tot; ++k) {
            int u_p = T.nh + k;
            if (((pm >> u_p) & 1u) && !mask_all_d2 && pd[k] != 7) km |= (1u << u_p);
        }
        if (find_bank_killer(T, pd, km, km, bank) >= 0) {
            w_still++;
        } else {
            w_reop++;
            fow << mid << " " << km_w << " " << w_a0 << " " << w_b0 << " " << w_a1 << " " << w_b1 << " " << w_a2 << " " << w_b2 << "\n";
        }
    }
    std::cout << mode << " | DAG: " << dag_reop << "/" << dag_tot << " reopened (still_dead=" << dag_still
              << ") | WEDGE2: " << w_reop << "/" << w_tot << " reopened (still_dead=" << w_still << ")\n";
    return 0;
}
"""
    cpp_p = EXP / "reopen_dag_wedge2.cpp"
    bin_p = EXP / "reopen_dag_wedge2"
    cpp_p.write_text(prefix + main_cpp, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-std=c++17", str(cpp_p), "-o", str(bin_p)], check=True)
    print(f"Compiled {bin_p.name} [{time.time()-t0:.1f}s]", flush=True)

    # Prepare input files for dead_dag and dead_wedge2
    tile_by_mid = {}
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        tile_by_mid[int(p[0])] = (int(p[1]), p[2], p[3])

    dag_in = EXP / "tmp_dead_dag_audit.txt"
    dead_dag = json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json"))
    with open(dag_in, "w") as f:
        for mid_s, edges in dead_dag.items():
            mid = int(mid_s)
            if mid not in tile_by_mid: continue
            d, ws, ss = tile_by_mid[mid]
            for sp, a0, b0, a1, b1 in edges:
                f.write(f"{mid} {d} {ws} {ss} {sp} {a0} {b0} {a1} {b1}\n")

    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
    w_in = EXP / "tmp_dead_wedge2_audit.txt"
    with open(w_in, "w") as f:
        for ln in open(BASE / "phase10_dead_wedge2.txt"):
            p = list(map(int, ln.split()))
            if not p: continue
            wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
            mid = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
            if mid not in tile_by_mid: continue
            d, ws, ss = tile_by_mid[mid]
            f.write(f"{mid} {d} {ws} {ss} {km} {a0} {b0} {a1} {b1} {a2} {b2}\n")

    reop_d_p = EXP / "reopened_dist2_dag.txt"
    reop_w_p = EXP / "reopened_dist2_wedge2.txt"
    for mode in ("REOPEN7", "NEGCTRL"):
        out_d = reop_d_p if mode == "REOPEN7" else EXP / "tmp_neg_d.txt"
        out_w = reop_w_p if mode == "REOPEN7" else EXP / "tmp_neg_w.txt"
        r = subprocess.run([str(bin_p), str(OUT / "phase11_compressed_567_pured_bank.txt"), mode,
                            str(dag_in), str(w_in), str(out_d), str(out_w)], capture_output=True, text=True, check=True)
        print(" ", r.stdout.strip(), f"[{time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
