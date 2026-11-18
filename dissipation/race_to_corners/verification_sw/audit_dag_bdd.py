#!/usr/bin/env python3
"""Independent Zero-Trust Audit for Team B4 (@valley-dag-bdd)."""

import collections
import json
import math
import os
import subprocess
import sys

REF_ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
sys.path.insert(0, REF_ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402

DAG_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/dag_bdd"
VER_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/verification_sw"
ENGINE_BIN = os.path.join(DAG_DIR, "dag_bdd_engine")


def build_spheres():
    return {
        "T_ico": v3b.make_icosahedron(),
        "T_mix": v3b.build_mixed_degree_sphere(),
        "T_deg9": v3b.build_deg9_sphere(),
    }


def eval_sphere_charges_py(T, scale_M, parts):
    succ = lambda x, y: T[x][(T[x].index(y) + 1) % len(T[x])]
    dec = lambda x: min(len(T[x]), 9)
    parts_by_nu = collections.defaultdict(list)
    for p in parts:
        parts_by_nu[p[1]].append(p)

    def match_subs_T(h, subs, anchor):
        S = T[h]
        n = len(S)
        if n != len(subs):
            return False
        for j, (sp, hat, fans) in enumerate(subs):
            x = S[(anchor + j) % n]
            xp = S[(anchor + j - 1) % n]
            xn = S[(anchor + j + 1) % n]
            if not (sp[0] <= dec(x) <= sp[1]):
                return False
            if hat != v3b.FULL and not (hat[0] <= dec(succ(x, xp)) <= hat[1]):
                return False
            if any(f != v3b.FULL for f in fans):
                hv, hn = succ(x, xp), succ(xn, x)
                rx = T[x]
                t = (rx.index(hv) + 1) % len(rx)
                fvs = []
                while rx[t] != hn:
                    fvs.append(rx[t])
                    t = (t + 1) % len(rx)
                if len(fvs) != len(fans):
                    return False
                if not all(fr[0] <= dec(fv) <= fr[1] for fv, fr in zip(fvs, fans)):
                    return False
        return True

    n = len(T)
    final = [scale_M * (6 - len(T[u])) for u in range(n)]
    for u in range(n):
        d = len(T[u])
        if not (5 <= d <= 8):
            continue
        for i, v in enumerate(T[u]):
            dv = len(T[v])
            a_u = (i - 2) % d
            a_v = T[v].index(u)
            for _, n_u, n_v, w, subs_u, subs_v in parts_by_nu[d]:
                if n_v > 0 and dv != n_v:
                    continue
                if match_subs_T(u, subs_u, a_u) and (n_v == 0 or match_subs_T(v, subs_v, a_v)):
                    final[u] -= w
                    final[v] += w
    return final


def audit_synthesized_rules():
    print("=== 1. Independent verify_3ball Sphere Conservation & Mirror-Closure Audit ===")
    spheres = build_spheres()
    for R in (1204, 2506, 5004):
        rpath = os.path.join(DAG_DIR, "rules", f"rules_c587_{R}.txt")
        scale_M, parts = v3b.load_rules_3b(rpath, allow_chiral=False)
        assert len(parts) == R, f"Expected {R} parts, got {len(parts)}"
        assert scale_M == 420, f"Expected scale_M=420, got {scale_M}"
        parts_by_nu = collections.defaultdict(list)
        for p in parts:
            parts_by_nu[p[1]].append(p)
        for sname, S in spheres.items():
            v3b.verify_sphere_discharging_and_windows_3b(S, scale_M, parts_by_nu)
            charges = eval_sphere_charges_py(S, scale_M, parts)
            assert sum(charges) == 12 * scale_M
        print(f"  [PASS] rules_c587_{R}.txt: parts={len(parts)}, scale={scale_M}, mirror_closed=True, 3/3 spheres=+5040 + Window3Ball bounds")


def audit_dag_bench_and_python_equivalence():
    print("\n=== 2. Independent dag_bdd_engine dag-bench & Pure-Python Equivalence ===")
    banks = [
        ("c633_r64_enan", 633, 64, "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"),
        ("c633_r71_rsst", 633, 71, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/rules_rsst71.txt"),
        ("c587_r306_s2", 587, 306, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"),
        ("c587_r604_base", 587, 604, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/base_rules_588_s420.txt"),
        ("c587_r1204_3b", 587, 1204, os.path.join(DAG_DIR, "rules", "rules_c587_1204.txt")),
        ("c587_r2506_3b", 587, 2506, os.path.join(DAG_DIR, "rules", "rules_c587_2506.txt")),
        ("c587_r5004_3b", 587, 5004, os.path.join(DAG_DIR, "rules", "rules_c587_5004.txt")),
    ]
    manifest_path = os.path.join(VER_DIR, "dag_bench_manifest.txt")
    out_json = os.path.join(VER_DIR, "dag_bench_audit.json")
    sphere_json = os.path.join(VER_DIR, "dag_sphere_audit.json")
    with open(manifest_path, "w") as f:
        for lbl, c, r, rpath in banks:
            f.write(f"{lbl} {c} VERIFIED_SOUND {rpath}\n")

    if not (os.path.exists(out_json) and os.path.exists(sphere_json)):
        subprocess.run([ENGINE_BIN, "dag-bench", manifest_path, out_json, sphere_json], check=True)

    bench = json.load(open(out_json))
    assert len(bench["banks"]) == len(banks), f"Expected {len(banks)} banks, got {len(bench['banks'])}"
    for row in bench["banks"]:
        eq = row["equivalence"]
        assert eq["synth_mismatches_robdd"] == 0, f"{row['label']} robdd synth mismatches"
        assert eq["synth_mismatches_d2d"] == 0, f"{row['label']} d2d synth mismatches"
        assert eq["mesh_mismatches"] == 0, f"{row['label']} mesh mismatches"
        assert eq["euler_12M_conserved"] is True, f"{row['label']} euler_12M_conserved=False"
        pmu_100k = [m for m in row["pmu_meshes"] if m["n"] == 100000][0]
        print(
            f"  [PASS] {row['label']}: R={row['R_parts']}, EV_ROBDD={row['compiler']['pure_ev_robdd_nodes']}, "
            f"FlatEV={row['compiler']['flat_ev_bytecode_insts']}, synth_mis=0/0 ({eq['synth_states_tested']} states), "
            f"mesh_mis=0 ({eq['mesh_vertices_tested']} verts), "
            f"inst/v Lin={pmu_100k['linear']['inst_v']:.0f} vs D2D={pmu_100k['d2d_bytecode']['inst_v']:.0f}"
        )

    sph_dump = json.load(open(sphere_json))
    spheres = {
        sname: {u: list(rot_u) for u, rot_u in enumerate(rot_list)}
        for sname, rot_list in sph_dump["spheres"].items()
    }
    for sname, T in spheres.items():
        v3b.verify_sphere_triangulation(T)

    checked = 0
    for lbl, entry in sph_dump["charges"].items():
        scale_M, parts = v3b.load_rules_3b(entry["path"], allow_chiral=True)
        for sname, T_sph in spheres.items():
            rec = entry[sname]
            py_charges = eval_sphere_charges_py(T_sph, scale_M, parts)
            assert py_charges == rec, f"Python vs C++ sphere mismatch on {lbl}/{sname}"
            checked += 1
    print(f"  [PASS] Pure-Python verify_3ball matches C++ naive_linear/pure_ev_robdd/d2d_bytecode bit-for-bit across {checked} sphere-bank pairs.")


def audit_json_consistency():
    print("\n=== 3. JSON Consistency & Coloring Run Audit ===")
    mp = json.load(open(os.path.join(DAG_DIR, "measured_points.json")))
    res = json.load(open(os.path.join(DAG_DIR, "dag_bdd_results.json")))
    for pt in mp["measured_points"]:
        assert pt["sep_violated"] == 0
        calc_log = round(math.log10(pt["ops_n100k_mean"]), 4)
        assert abs(calc_log - pt["logOps"]) <= 1e-4, f"logOps mismatch on {pt['label']}: {pt['logOps']} vs {calc_log}"

    runs = res["coloring_runs"]
    bad = [r for r in runs if (not r["valid_4coloring"]) or r["monochromatic_edges"] != 0]
    assert len(bad) == 0, f"Found invalid 4-coloring runs: {bad}"
    print(f"  [PASS] {len(mp['measured_points'])} measured_points consistent; {len(runs)}/{len(runs)} coloring_runs have valid_4coloring=True, mono=0.")


if __name__ == "__main__":
    audit_synthesized_rules()
    audit_dag_bench_and_python_equivalence()
    audit_json_consistency()
    print("\nALL_DAG_BDD_AUDITS_PASSED")
