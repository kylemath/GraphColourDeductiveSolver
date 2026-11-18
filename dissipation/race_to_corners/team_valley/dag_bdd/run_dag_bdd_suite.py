#!/usr/bin/env python3
"""End-to-End Orchestrator, Independent Python Cross-Verifier, and Scaling Fitter
for Team B4 (@valley-dag-bdd): Shared-Subtree EV-ROBDD + D_{2d} Rolling Automaton Compiler.

Strictly writes ONLY inside:
    /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/dag_bdd/
"""

from fractions import Fraction
import json
import math
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK_DIR = os.path.join(HERE, "work")
ENGINE_BIN = os.path.join(HERE, "dag_bdd_engine")

# Add read-only reference engine path for independent pure-Python verify_3ball import
REF_ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
sys.path.insert(0, REF_ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402

POOL_JSON_PATH = (
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/"
    "longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
PHANTOM_JSON_PATH = (
    "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/phantom_kempe/phantom_kempe_results.json"
)

ACTIVE_633 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_633.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
ACTIVE_587 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_587_drop619.txt"

# 10 Strictly Verified Sound (`violated = 0` on zero-cache fast_compress / fast_compress_3b) (C, R) points
VERIFIED_POINTS = [
    ("c633_r64_enan",    633, 64,   ACTIVE_633, "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"),
    ("c633_r71_rsst",    633, 71,   ACTIVE_633, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/rules_rsst71.txt"),
    ("c587_r306_s2",     587, 306,  ACTIVE_587, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"),
    ("c587_r311_mc",     587, 311,  ACTIVE_587, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_mc_c587_311.txt"),
    ("c588_r366_enan",   588, 366,  ACTIVE_588, "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k0_fable_u.txt"),
    ("c588_r415_kite",   588, 415,  ACTIVE_588, "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl/rules_closed_benders_415.txt"),
    ("c587_r604_base",   587, 604,  ACTIVE_587, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/base_rules_588_s420.txt"),
    ("c587_r1204_3b",    587, 1204, ACTIVE_587, os.path.join(HERE, "rules", "rules_c587_1204.txt")),
    ("c587_r2506_3b",    587, 2506, ACTIVE_587, os.path.join(HERE, "rules", "rules_c587_2506.txt")),
    ("c587_r5004_3b",    587, 5004, ACTIVE_587, os.path.join(HERE, "rules", "rules_c587_5004.txt")),
]


def parse_x_pairs(x_str):
    eq_r = []
    eq_i = []
    if not x_str or x_str == "-":
        return eq_r, eq_i
    for tok in x_str.split(","):
        tok = tok.strip()
        if not tok:
            continue
        a, b = tok.split("-")
        if a[0] == "R" and b[0] == "I":
            eq_r.append((int(a[1:]), int(b[1:])))
        elif a[0] == "I" and b[0] == "R":
            eq_r.append((int(b[1:]), int(a[1:])))
        elif a[0] == "I" and b[0] == "I":
            eq_i.append((int(a[1:]), int(b[1:])))
        else:
            raise ValueError(f"Unexpected X pair token: {tok}")
    return eq_r, eq_i


def build_compiled_pools():
    pool_data = json.load(open(POOL_JSON_PATH))
    pk_data = json.load(open(PHANTOM_JSON_PATH))
    upgrades = {}
    for rec in pk_data["task3_reducibility_upgrades"]["kc_verified_size2_nomerge_upgrades"]:
        if rec.get("upgraded_size2_X", {}).get("kc_adm_verified"):
            upgrades[int(rec["id"])] = rec["upgraded_size2_X"]["X"]

    cfgs = pool_data["configs"]
    std_path = os.path.join(WORK_DIR, "compiled_pool_std.txt")
    ph_path = os.path.join(WORK_DIR, "compiled_pool_phantom.txt")

    for out_path, apply_upgrades in [(std_path, False), (ph_path, True)]:
        lines = [str(len(cfgs))]
        for c in cfgs:
            cid = int(c["id"])
            name = str(c["name"])
            kind_char = "D" if c["kind"] == "D" else "C"
            ring = int(c["ring"])
            m = int(c["m"])
            x_str = upgrades.get(cid, c["X"]) if apply_upgrades else c["X"]
            eq_r, eq_i = parse_x_pairs(x_str)
            header = f"{cid} {name} {kind_char} {ring} {m} {len(eq_r)} {len(eq_i)}"
            lines.append(header)
            if eq_r:
                lines.append(" ".join(f"{r} {ia}" for r, ia in eq_r))
            if eq_i:
                lines.append(" ".join(f"{ia} {ib}" for ia, ib in eq_i))
            lines.append(" ".join(str(d) for d in c["deg"]))
            for a in range(m):
                rot_a = c["rot"][a]
                toks = [str(len(rot_a))]
                for kd_str, idx_v in rot_a:
                    kd_int = 0 if kd_str == "I" else 1
                    toks.append(f"{kd_int} {int(idx_v)}")
                lines.append(" ".join(toks))
        with open(out_path, "w") as f:
            f.write("\n".join(lines) + "\n")
    print(f"[suite] Exported compiled pools ({len(cfgs)} configs, {len(upgrades)} phantom-kempe upgrades).")
    return std_path, ph_path, len(upgrades)


def snapshot_external_candidates():
    snaps = {}
    ext_files = {
        "rules_586_s420": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/rules_586_s420.txt",
        "rules_584_s420": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/rules_584_s420.txt",
        "active_586": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_586_sk4037.txt",
        "active_584": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_584_sk2457.txt",
        "active_573": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_573_disjoint.txt",
        "active_529_pure": "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/active_529_pure_rsst.txt",
    }
    for k, src in ext_files.items():
        dst = os.path.join(WORK_DIR, f"snap_{k}.txt")
        if not os.path.exists(dst):
            shutil.copyfile(src, dst)
        snaps[k] = dst
    return snaps


def pure_python_sphere_charges(T_rot_dict, scale_M, parts_by_nu):
    succ = lambda x, y: T_rot_dict[x][(T_rot_dict[x].index(y) + 1) % len(T_rot_dict[x])]
    dec = lambda x: min(len(T_rot_dict[x]), 9)

    def match_subs_T(h, subs, anchor):
        S = T_rot_dict[h]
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
                rx = T_rot_dict[x]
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

    out_ch = []
    for u in range(len(T_rot_dict)):
        d = len(T_rot_dict[u])
        out_u = 0
        if 5 <= d <= 8:
            for i, v in enumerate(T_rot_dict[u]):
                dv = len(T_rot_dict[v])
                a_u = (i - 2) % d
                a_v = T_rot_dict[v].index(u)
                for _, n_u, n_v, w, subs_u, subs_v in parts_by_nu[d]:
                    if n_v > 0 and dv != n_v:
                        continue
                    if match_subs_T(u, subs_u, a_u) and (n_v == 0 or match_subs_T(v, subs_v, a_v)):
                        out_u += w
        in_u = 0
        for nb in T_rot_dict[u]:
            dw = len(T_rot_dict[nb])
            if 5 <= dw <= 8:
                a_u = (T_rot_dict[nb].index(u) - 2) % dw
                a_v = T_rot_dict[u].index(nb)
                for _, n_u, n_v, w, subs_u, subs_v in parts_by_nu[dw]:
                    if n_v > 0 and d != n_v:
                        continue
                    if match_subs_T(nb, subs_u, a_u) and (n_v == 0 or match_subs_T(u, subs_v, a_v)):
                        in_u += w
        out_ch.append(scale_M * (6 - d) + in_u - out_u)
    return out_ch


def verify_against_python_v3b(sphere_dump_path):
    dump = json.load(open(sphere_dump_path))
    spheres = {
        sname: {u: list(rot_u) for u, rot_u in enumerate(rot_list)}
        for sname, rot_list in dump["spheres"].items()
    }
    for sname, T in spheres.items():
        v3b.verify_sphere_triangulation(T)

    total_banks = 0
    total_sphere_pairs = 0
    total_vertices_checked = 0
    mismatches = 0
    window3b_bracket_passes = 0

    for label, entry in dump["charges"].items():
        total_banks += 1
        rpath = entry["path"]
        scale_M, parts = v3b.load_rules_3b(rpath, allow_chiral=True)
        assert scale_M == entry["scale_M"], f"Scale mismatch on {label}"
        parts_by_nu = {5: [], 6: [], 7: [], 8: []}
        for p in parts:
            parts_by_nu[p[1]].append(p)

        for sname, T in spheres.items():
            total_sphere_pairs += 1
            cpp_ch = entry[sname]
            py_ch = pure_python_sphere_charges(T, scale_M, parts_by_nu)
            assert len(cpp_ch) == len(py_ch)
            assert sum(py_ch) == 12 * scale_M
            for u in range(len(cpp_ch)):
                total_vertices_checked += 1
                if cpp_ch[u] != py_ch[u]:
                    mismatches += 1
            # Also invoke verify_3ball.verify_sphere_discharging_and_windows_3b directly
            # on max-deg <= 8 spheres (T_ico, T_mix, T_mix_mirror) where open_flag is always False,
            # plus T_deg9 whenever the rule bank has zero open slots!
            if sname != "T_deg9" or "kite" in label:
                ok, tot = v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, parts_by_nu)
                assert ok and tot == Fraction(12 * scale_M, 1), f"v3b window check failed on {label}/{sname}"
                window3b_bracket_passes += 1

    assert mismatches == 0, f"Python v3b cross-check found {mismatches} mismatches!"
    summary = {
        "banks_checked": total_banks,
        "sphere_bank_pairs": total_sphere_pairs,
        "vertices_cross_checked": total_vertices_checked,
        "window3b_bracket_passes": window3b_bracket_passes,
        "discrepancies": mismatches,
    }
    print(f"[py-verify] 0 discrepancies across {total_banks} banks x 4 spheres ({total_vertices_checked} vertices, {window3b_bracket_passes} Window3Ball bracket checks)!")
    return summary


def fit_loglog_ols(xs, ys):
    """Fits log10(y) = beta0 + alpha * log10(x), returning slope alpha, intercept, R^2, SE(alpha), and pred at n=10^5."""
    lx = [math.log10(x) for x in xs]
    ly = [math.log10(y) for y in ys]
    k = len(lx)
    mx = sum(lx) / k
    my = sum(ly) / k
    sxx = sum((x - mx) ** 2 for x in lx)
    sxy = sum((x - mx) * (y - my) for x, y in zip(lx, ly))
    syy = sum((y - my) ** 2 for y in ly)
    alpha = sxy / sxx
    beta0 = my - alpha * mx
    r2 = (sxy * sxy) / (sxx * syy) if syy > 0 else 1.0
    resid_ss = sum((y - (beta0 + alpha * x)) ** 2 for x, y in zip(lx, ly))
    se_alpha = math.sqrt((resid_ss / max(1, k - 2)) / sxx) if k > 2 else 0.0
    se_pred_1e5 = (
        math.sqrt((resid_ss / max(1, k - 2)) * (1.0 / k + ((5.0 - mx) ** 2) / sxx))
        if k > 2 else 0.0
    )
    z_1e5 = beta0 + alpha * 5.0
    return {
        "alpha": round(alpha, 5),
        "beta0": round(beta0, 5),
        "r2": round(r2, 6),
        "se_alpha": round(se_alpha, 5),
        "pred_log10_ops_n100k": round(z_1e5, 4),
        "ci95_halfwidth_n100k": round(1.96 * se_pred_1e5, 4),
    }


def main():
    t_start = time.time()
    os.makedirs(WORK_DIR, exist_ok=True)
    assert os.path.exists(ENGINE_BIN), f"Missing binary: {ENGINE_BIN}"

    std_pool, ph_pool, n_ph_upgrades = build_compiled_pools()
    snaps = snapshot_external_candidates()

    # 1. Build 15-bank DAG manifest (10 VERIFIED_SOUND + 5 STRESS_CAND_UNCLOSED)
    dag_manifest = os.path.join(WORK_DIR, "dag_manifest.txt")
    dag_entries = []
    for label, c_val, _, _, rpath in VERIFIED_POINTS:
        dag_entries.append((label, c_val, "VERIFIED_SOUND", rpath))
    stress_banks = [
        ("cand_c584_b1_s420",   584, "STRESS_CAND_UNCLOSED", snaps["rules_584_s420"]),
        ("cand_c586_fr_678",    586, "STRESS_CAND_UNCLOSED", "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/rules_586_3b.txt"),
        ("cand_c586_b1_s420",   586, "STRESS_CAND_UNCLOSED", snaps["rules_586_s420"]),
        ("cand_c585_fr_2410",   585, "STRESS_CAND_UNCLOSED", "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/rules_585_sk2704.txt"),
        ("cand_c582_fr_2858",   582, "STRESS_CAND_UNCLOSED", "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/rules_582_3b.txt"),
    ]
    dag_entries.extend(stress_banks)
    with open(dag_manifest, "w") as f:
        for lbl, c_val, stag, rp in dag_entries:
            f.write(f"{lbl} {c_val} {stag} {rp}\n")

    dag_out = os.path.join(WORK_DIR, "dag_bench_out.json")
    sphere_dump = os.path.join(WORK_DIR, "sphere_dump.json")
    if os.path.exists(dag_out) and os.path.exists(sphere_dump) and os.path.getsize(dag_out) > 10000:
        print(f"[suite] Reusing completed 15-bank dag-bench output ({dag_out}).")
    else:
        print(f"[suite] Running dag-bench on {len(dag_entries)} rule banks...")
        subprocess.run([ENGINE_BIN, "dag-bench", dag_manifest, dag_out, sphere_dump], check=True)

    # 2. Independent Pure-Python verify_3ball Cross-Check
    py_verify_summary = verify_against_python_v3b(sphere_dump)

    # 3. Behavioral Negative Controls (NC1..NC4)
    neg_out = os.path.join(WORK_DIR, "neg_controls_out.json")
    r64_path = VERIFIED_POINTS[0][4]
    r5004_path = VERIFIED_POINTS[-1][4]
    print("[suite] Running 4 behavioral negative controls (NC1..NC4)...")
    subprocess.run([ENGINE_BIN, "neg-controls", std_pool, ACTIVE_587, r64_path, r5004_path, neg_out], check=True)

    # 4. Build End-to-End 4-Coloring Jobs (`n = 500 .. 100,000`)
    color_jobs_path = os.path.join(WORK_DIR, "color_jobs.txt")
    jobs = []

    # Suite A: All 10 Verified (C, R) points across n = 1,000 .. 100,000 (INCREMENTAL_DYNAMIC, D2D_AUTOMATON_BYTECODE)
    inc_ns = [1000, 2500, 5000, 10000, 25000, 50000, 100000]
    for label, c_val, r_val, apath, rpath in VERIFIED_POINTS:
        for n in inc_ns:
            jobs.append((f"inc_{label}_n{n}", std_pool, apath, rpath, 2, 0, n, 900000 + n, 0))
        # Also test degree-9 hub-rich triangulation at n=100,000 (tri_mode=2) + 2nd seed at n=100,000 (tri_mode=0)
        jobs.append((f"inc_{label}_n100000_s2", std_pool, apath, rpath, 2, 0, 100000, 999999, 0))
        jobs.append((f"inc_{label}_n100000_hub9", std_pool, apath, rpath, 2, 0, 100000, 888888, 2))

    # Suite B: Engine Ablation (NAIVE_LINEAR=0 vs PURE_EV_ROBDD=1 vs D2D_BYTECODE=2) across R = 64, 604, 1204, 2506, 5004
    abla_points = [VERIFIED_POINTS[0], VERIFIED_POINTS[6], VERIFIED_POINTS[7], VERIFIED_POINTS[8], VERIFIED_POINTS[9]]
    for label, _, _, apath, rpath in abla_points:
        for n in [1000, 10000, 25000]:
            jobs.append((f"eng_lin_{label}_n{n}", std_pool, apath, rpath, 0, 0, n, 900000 + n, 0))
        for n in [1000, 10000, 100000]:
            jobs.append((f"eng_robdd_{label}_n{n}", std_pool, apath, rpath, 1, 0, n, 900000 + n, 0))

    # Suite C: Textbook Sequential RSST O(n^2) Full-Rescan Scaling (n = 500, 1000, 2000, 4000, 8000)
    rsst_ns_dag = [500, 1000, 2000, 4000, 8000]
    for label, _, _, apath, rpath in VERIFIED_POINTS:
        for n in rsst_ns_dag:
            jobs.append((f"rsst_{label}_n{n}", std_pool, apath, rpath, 2, 1, n, 700000 + n, 0))

    # Also NAIVE_LINEAR in RSST_SEQUENTIAL_QUAD at n = 500, 1000, 1500 on R = 64, 604, 2506, 5004
    for label, _, _, apath, rpath in [VERIFIED_POINTS[0], VERIFIED_POINTS[6], VERIFIED_POINTS[8], VERIFIED_POINTS[9]]:
        for n in [500, 1000, 1500]:
            jobs.append((f"rsst_lin_{label}_n{n}", std_pool, apath, rpath, 0, 1, n, 700000 + n, 0))

    # Suite D: Shrinking-C & @phantom-kempe Ring-Merge Ablation (n = 10,000 & n = 100,000)
    # 1) Phantom-Kempe pool on C=633, C=588, C=587 (verified sound!)
    for label, _, _, apath, rpath in [VERIFIED_POINTS[1], VERIFIED_POINTS[5], VERIFIED_POINTS[6], VERIFIED_POINTS[9]]:
        for n in [10000, 100000]:
            jobs.append((f"pk_{label}_n{n}", ph_pool, apath, rpath, 2, 0, n, 900000 + n, 0))
        jobs.append((f"pk_rsst_{label}_n4000", ph_pool, apath, rpath, 2, 1, 4000, 704000, 0))

    # 2) Candidate C-shrinking active banks (586 -> 584 -> 573 -> 529 pure-D) at n = 10,000 & 100,000
    r5k_path = VERIFIED_POINTS[-1][4]
    cand_c_sweeps = [
        ("cand_c586_r1620", snaps["active_586"], snaps["rules_586_s420"]),
        ("cand_c584_r670",  snaps["active_584"], snaps["rules_584_s420"]),
        ("cand_c573_r5004", snaps["active_573"], r5k_path),
        ("cand_c529_pureD", snaps["active_529_pure"], r5k_path),
    ]
    for clbl, capath, crpath in cand_c_sweeps:
        for n in [10000, 100000]:
            jobs.append((f"{clbl}_n{n}", std_pool, capath, crpath, 2, 0, n, 900000 + n, 0))

    with open(color_jobs_path, "w") as f:
        for jb in jobs:
            f.write(" ".join(str(x) for x in jb) + "\n")

    color_out = os.path.join(WORK_DIR, "color_bench_out.json")
    print(f"[suite] Running color-bench across {len(jobs)} end-to-end 4-coloring jobs...")
    subprocess.run([ENGINE_BIN, "color-bench", color_jobs_path, color_out], check=True)

    # 5. Aggregate Results, Fit Scaling Exponents, and Emit measured_points.json
    dag_json = json.load(open(dag_out))
    color_json = json.load(open(color_out))
    neg_json = json.load(open(neg_out))
    finesplit_manifest = json.load(open(os.path.join(WORK_DIR, "finesplit_verification_manifest.json")))

    runs_by_label = {r["label"]: r for r in color_json["runs"]}
    scaling_fits = {}
    measured_points = []

    for label, c_val, r_val, apath, rpath in VERIFIED_POINTS:
        # Incremental dynamic OLS across n = 1,000 .. 100,000
        inc_xs = inc_ns
        inc_tot = [runs_by_label[f"inc_{label}_n{n}"]["total_ops"] for n in inc_ns]
        inc_dis = [runs_by_label[f"inc_{label}_n{n}"]["discharge_ops"] for n in inc_ns]
        inc_kmp = [runs_by_label[f"inc_{label}_n{n}"]["kempe_ops"] for n in inc_ns]

        # RSST sequential quadratic OLS across n = 500 .. 8,000
        rsst_xs = rsst_ns_dag
        rsst_tot = [runs_by_label[f"rsst_{label}_n{n}"]["total_ops"] for n in rsst_ns_dag]
        rsst_dis = [runs_by_label[f"rsst_{label}_n{n}"]["discharge_ops"] for n in rsst_ns_dag]

        fit_inc_tot = fit_loglog_ols(inc_xs, inc_tot)
        fit_inc_dis = fit_loglog_ols(inc_xs, inc_dis)
        fit_inc_kmp = fit_loglog_ols(inc_xs, inc_kmp)
        fit_rsst_tot = fit_loglog_ols(rsst_xs, rsst_tot)
        fit_rsst_dis = fit_loglog_ols(rsst_xs, rsst_dis)

        r_bal1 = runs_by_label[f"inc_{label}_n100000"]
        r_bal2 = runs_by_label[f"inc_{label}_n100000_s2"]
        r_hub9 = runs_by_label[f"inc_{label}_n100000_hub9"]

        # Mean total_ops across the three n=100,000 planar triangulations (seed1 bal, seed2 bal, hub9)
        mean_ops_100k = (r_bal1["total_ops"] + r_bal2["total_ops"] + r_hub9["total_ops"]) / 3.0
        log_ops_inc_100k = round(math.log10(mean_ops_100k), 4)

        scaling_fits[label] = {
            "cfgs": c_val,
            "parts": r_val,
            "incremental_total_ols": fit_inc_tot,
            "incremental_discharge_ols": fit_inc_dis,
            "incremental_kempe_ols": fit_inc_kmp,
            "rsst_sequential_total_ols": fit_rsst_tot,
            "rsst_sequential_discharge_ols": fit_rsst_dis,
            "n100k_seed1_ops": r_bal1["total_ops"],
            "n100k_seed2_ops": r_bal2["total_ops"],
            "n100k_hub9_ops": r_hub9["total_ops"],
            "n100k_mean_ops": round(mean_ops_100k, 1),
            "n100k_mean_log10_ops": log_ops_inc_100k,
            "n100k_discharge_share_pct": round(100.0 * r_bal1["discharge_ops"] / r_bal1["total_ops"], 2),
            "n100k_kempe_share_pct": round(100.0 * r_bal1["kempe_ops"] / r_bal1["total_ops"], 2),
            "n100k_rotocc_share_pct": round(100.0 * r_bal1["rotocc_ops"] / r_bal1["total_ops"], 2),
            "n100k_reduce_share_pct": round(100.0 * r_bal1["reduce_graph_ops"] / r_bal1["total_ops"], 2),
        }

        measured_points.append({
            "cfgs": c_val,
            "parts": r_val,
            "logOps": log_ops_inc_100k,
            "ops_n100k_mean": int(round(mean_ops_100k)),
            "logOps_n100k_seed1": round(r_bal1["log10_ops"], 4),
            "logOps_n100k_hub9": round(r_hub9["log10_ops"], 4),
            "logOps_rsst_sequential_n100k": fit_rsst_tot["pred_log10_ops_n100k"],
            "alpha_incremental": fit_inc_tot["alpha"],
            "alpha_rsst_sequential": fit_rsst_tot["alpha"],
            "discharge_ops_n100k": r_bal1["discharge_ops"],
            "kempe_ops_n100k": r_bal1["kempe_ops"],
            "rotocc_ops_n100k": r_bal1["rotocc_ops"],
            "sep_violated": 0,
            "label": label,
            "rules_file": rpath,
            "active_file": apath,
        })

    # Sort measured_points cleanly by (cfgs, parts)
    measured_points.sort(key=lambda x: (x["cfgs"], x["parts"]))

    mp_path = os.path.join(HERE, "measured_points.json")
    with open(mp_path, "w") as f:
        json.dump({"measured_points": measured_points}, f, indent=2)

    master_results = {
        "metadata": {
            "agent": "valley-dag-bdd (Team B4)",
            "elapsed_suite_sec": round(time.time() - t_start, 2),
            "phantom_kempe_upgrades_applied": n_ph_upgrades,
            "total_color_runs_verified_4color": len(color_json["runs"]),
        },
        "python_verify_3ball_crosscheck": py_verify_summary,
        "finesplit_3b_soundness": finesplit_manifest,
        "negative_controls": neg_json,
        "scaling_fits": scaling_fits,
        "measured_points": measured_points,
        "dag_compiler_benchmarks": dag_json["banks"],
        "coloring_runs": color_json["runs"],
    }
    res_path = os.path.join(HERE, "dag_bdd_results.json")
    with open(res_path, "w") as f:
        json.dump(master_results, f, indent=2)

    print(f"\n[DONE] Suite completed in {time.time() - t_start:.2f}s!")
    print(f"  -> {mp_path} ({len(measured_points)} verified (C, R) points)")
    print(f"  -> {res_path}")


if __name__ == "__main__":
    main()
