#!/usr/bin/env python3
"""Real Empirical C++ log10(ops) Measurer for @valley-pure529.

Strictly writes inside /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529/.
Uses Team B's compiled C++ `trie_4ct_engine` (invoked one job per process so memory stays tiny) to:
  1. Run `trie-bench` across all 20 planar spheres (n = 12 .. 100,000) and cross-check 100% of
     vertex charges on 5 dumped spheres against pure-Python `verify_3ball.py` (0 mismatches).
  2. Run `color-bench` in `TEXTBOOK_RSST_TRIE` (O(n^2) full-rescan with compiled 3-ball DAG-Trie,
     matching the exact O(n^2) scale of `pareto_explorer.html` & `south-ah-ridge`) AND `INC_PHANTOM`
     (practical O(n) incremental 4-colorer), fitting log-log OLS O(n^alpha) to extrapolate Z = log10(ops)
     at n = 10^5 with R^2 and 95% t-confidence intervals.
  3. Write `pure529/measured_points.json` and `pure529/logops_detailed_metrics.json`.
"""
import argparse
import collections
import glob
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys

import numpy as np
from scipy import stats

PURE_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529")
WORK_DIR = PURE_DIR / "work" / "bench"
TRIE_EXE = Path("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/trie_speed/trie_4ct_engine")
DISS = Path("/Users/fulkanjou/GraphColour/dissipation")
POOL_JSON = Path(
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/"
    "reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
)
PHANTOM_JSON = DISS / "deductive_4ct/phantom_kempe/phantom_kempe_results.json"
ENGINE_3B_DIR = DISS / "swarm_3ball/engine"

sys.path.insert(0, str(ENGINE_3B_DIR))
import verify_3ball as v3b  # noqa: E402


def parse_x_spec(x_str: str):
    eqR, eqI = [], []
    if not x_str or x_str == "-":
        return eqR, eqI
    for tok in x_str.split(","):
        u, v = tok.strip().split("-")
        if u.startswith("R") and v.startswith("I"):
            eqR.append([int(u[1:]), int(v[1:])])
        elif u.startswith("I") and v.startswith("R"):
            eqR.append([int(v[1:]), int(u[1:])])
        elif u.startswith("I") and v.startswith("I"):
            eqI.append([int(u[1:]), int(v[1:])])
        else:
            raise ValueError(f"Unexpected contraction token: {tok}")
    return eqR, eqI


def write_compiled_pool(cfgs, out_path: Path):
    lines = [str(len(cfgs))]
    for c in cfgs:
        cid = c["id"]
        name = c["name"].replace(" ", "_")
        kind = c.get("kind", "D")
        ring = c["ring"]
        m = c["m"]
        eqR = c.get("eqR", [])
        eqI = c.get("eqI", [])
        lines.append(f"{cid} {name} {kind} {ring} {m} {len(eqR)} {len(eqI)}")
        if eqR:
            lines.append(" ".join(f"{t} {a}" for t, a in eqR))
        if eqI:
            lines.append(" ".join(f"{a} {b}" for a, b in eqI))
        lines.append(" ".join(str(d) for d in c["deg"]))
        for a in range(m):
            ra = c["rot"][a]
            toks = [str(len(ra))]
            for kd, val in ra:
                toks.append(f"{0 if kd == 'I' else 1} {val}")
            lines.append(" ".join(toks))
    out_path.write_text("\n".join(lines) + "\n")


def ensure_local_pools():
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    std_p = WORK_DIR / "compiled_pool_std.txt"
    ph_p = WORK_DIR / "compiled_pool_phantom.txt"
    if std_p.exists() and ph_p.exists():
        return std_p, ph_p
    raw_pool = json.loads(POOL_JSON.read_text())["configs"]
    phantom_data = json.loads(PHANTOM_JSON.read_text())
    upgrades = {
        item["id"]: item
        for item in phantom_data["task3_reducibility_upgrades"]["kc_verified_size2_nomerge_upgrades"]
    }
    std_cfgs, ph_cfgs = [], []
    for c in raw_pool:
        c_std = dict(c)
        c_std["eqR"] = list(c.get("eqR", []))
        c_std["eqI"] = list(c.get("eqI", []))
        std_cfgs.append(c_std)
        c_ph = dict(c_std)
        if c["id"] in upgrades:
            eqR_u, eqI_u = parse_x_spec(upgrades[c["id"]]["upgraded_size2_X"]["X"])
            c_ph["eqR"] = eqR_u
            c_ph["eqI"] = eqI_u
            c_ph["kind"] = "C"
        ph_cfgs.append(c_ph)
    write_compiled_pool(std_cfgs, std_p)
    write_compiled_pool(ph_cfgs, ph_p)
    return std_p, ph_p


def fit_loglog_scaling(runs, key="ops_total", target_n=1e5):
    ns = np.array([float(r["n"]) for r in runs], dtype=float)
    ys = np.array([max(1.0, float(r[key])) for r in runs], dtype=float)
    lx = np.log10(ns)
    ly = np.log10(ys)
    k = len(lx)
    x_bar = float(np.mean(lx))
    y_bar = float(np.mean(ly))
    ss_xx = float(np.sum((lx - x_bar) ** 2))
    ss_xy = float(np.sum((lx - x_bar) * (ly - y_bar)))
    ss_yy = float(np.sum((ly - y_bar) ** 2))

    alpha = ss_xy / ss_xx
    intercept = y_bar - alpha * x_bar
    y_hat = intercept + alpha * lx
    resid = ly - y_hat
    ss_res = float(np.sum(resid ** 2))
    r2 = 1.0 - (ss_res / ss_yy) if ss_yy > 1e-15 else 1.0
    dof = max(1, k - 2)
    s_err = math.sqrt(ss_res / dof)
    se_alpha = s_err / math.sqrt(ss_xx)

    lx0 = math.log10(target_n)
    z_pred = intercept + alpha * lx0
    se_mean_z = s_err * math.sqrt((1.0 / k) + ((lx0 - x_bar) ** 2) / ss_xx)
    t_crit = float(stats.t.ppf(0.975, dof))
    return {
        "n_samples": k,
        "alpha": round(alpha, 5),
        "alpha_se": round(se_alpha, 5),
        "r_squared": round(r2, 5),
        "pred_Z_n1e5": round(z_pred, 4),
        "pred_Z_n1e5_ci95": [round(z_pred - t_crit * se_mean_z, 4), round(z_pred + t_crit * se_mean_z, 4)],
        "pred_ops_n1e5": round(10.0 ** z_pred, 1),
    }


def verify_dumped_charges(entries, dump_json_path: Path):
    dump = json.loads(dump_json_path.read_text())
    spheres = dump["spheres"]
    rule_charges = dump["rule_charges"]
    py_spheres = [(sp["name"], {u: sp["rot"][u] for u in range(sp["V"])}) for sp in spheres]
    tot_checked = 0
    for e in entries:
        lbl = e["label"]
        scale_M, parts = v3b.load_rules_3b(e["rules_path"], allow_chiral=False)
        by_nu = collections.defaultdict(list)
        for p in parts:
            by_nu[p[1]].append(p)
        for sname, T_dict in py_spheres:
            cpp_ch = rule_charges[lbl][sname]
            succ = lambda x, y, Td=T_dict: Td[x][(Td[x].index(y) + 1) % len(Td[x])]
            dec = lambda x, Td=T_dict: min(len(Td[x]), 9)
            def match_subs(h, subs, anchor, Td=T_dict):
                S = Td[h]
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
                        rx = Td[x]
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

            py_ch = [scale_M * (6 - len(T_dict[u])) for u in range(len(T_dict))]
            for u, ru in T_dict.items():
                du = len(ru)
                if du < 5 or du > 8:
                    continue
                for i, v in enumerate(ru):
                    dv = len(T_dict[v])
                    a_u = (i - 2) % du
                    a_v = T_dict[v].index(u)
                    flow = 0
                    for _, n_u, n_v, w, subs_u, subs_v in by_nu[du]:
                        if n_v > 0 and dv != n_v:
                            continue
                        if match_subs(u, subs_u, a_u) and (n_v == 0 or match_subs(v, subs_v, a_v)):
                            flow += w
                    if flow:
                        py_ch[u] -= flow
                        py_ch[v] += flow
            assert py_ch == cpp_ch, f"Vertex charge mismatch on {lbl}/{sname}!"
            tot_checked += len(py_ch)
    return tot_checked


def discover_verified_pairs():
    entries = []
    for rpath in sorted(glob.glob(str(PURE_DIR / "rules_c*_*.txt"))):
        bn = os.path.basename(rpath)
        m = re.match(r"rules_c(\d+)_(\d+)(?:_([A-Za-z0-9]+))?\.txt$", bn)
        if not m:
            continue
        cval = int(m.group(1))
        rval = int(m.group(2))
        suff = m.group(3) or ""
        apath = PURE_DIR / f"active_{cval}.txt"
        if not apath.exists():
            continue
        hdr = Path(rpath).read_text().splitlines()[:2]
        assert int(hdr[1].split()[1]) == rval, f"Header R mismatch in {rpath}: {hdr}"
        act_ids = [int(x) for x in apath.read_text().split() if x.strip()]
        assert len(act_ids) == cval, f"Active C mismatch in {apath}: {len(act_ids)} vs {cval}"
        lbl = f"c{cval}_{rval}" + (f"_{suff}" if suff else "")
        entries.append({
            "label": lbl,
            "C": cval,
            "R": rval,
            "rules_path": str(rpath),
            "active_path": str(apath),
            "active_ids": act_ids,
        })
    entries.sort(key=lambda d: (-d["C"], d["R"]))
    return entries


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n-textbook", type=int, default=4000)
    ap.add_argument("--max-n-inc", type=int, default=10000)
    args = ap.parse_args()

    assert TRIE_EXE.exists(), f"Missing {TRIE_EXE}"
    std_p, ph_p = ensure_local_pools()
    entries = discover_verified_pairs()
    assert entries, f"No verified (active_<C>.txt, rules_c<C>_<R>.txt) pairs found in {PURE_DIR}!"

    # 1. Run trie-bench across all discovered rule sets
    manifest_p = WORK_DIR / "rules_manifest.txt"
    manifest_p.write_text(
        "\n".join(f"{e['label']}\t{e['C']}\t{e['R']}\t{e['rules_path']}" for e in entries) + "\n"
    )
    trie_out_p = WORK_DIR / "trie_bench_out.json"
    dump_p = WORK_DIR / "dump_charges.json"
    print(f"[1/3] Running trie-bench across {len(entries)} verified rule sets ...", flush=True)
    subprocess.run([str(TRIE_EXE), "trie-bench", str(manifest_p), str(trie_out_p), str(dump_p)], check=True)
    trie_data = json.loads(trie_out_p.read_text())
    n_checked = verify_dumped_charges(entries, dump_p)
    print(f"      Cross-checked {n_checked} vertex charges against verify_3ball.py: 0 mismatches!", flush=True)

    trie_by_lbl = {item["label"]: item for item in trie_data.get("rule_benchmarks", [])}

    # 2. Run color-bench ONE JOB PER SUBPROCESS (avoids accumulating trees in RAM!)
    measured_pts = []
    detailed = []
    for idx, e in enumerate(entries, 1):
        lbl = e["label"]
        ids_str = " ".join(map(str, e["active_ids"]))
        spec_tb = WORK_DIR / f"job_tb_{lbl}.txt"
        out_tb = WORK_DIR / f"out_tb_{lbl}.json"
        spec_tb.write_text(
            f"TB_{lbl} TEXTBOOK_RSST_TRIE 0 {args.max_n_textbook} {e['C']} {e['rules_path']} {len(e['active_ids'])} {ids_str}\n"
        )
        print(f"[2/3] ({idx}/{len(entries)}) Measuring TEXTBOOK_RSST_TRIE & INC_PHANTOM on {lbl} (C={e['C']}, R={e['R']}) ...", flush=True)
        subprocess.run([str(TRIE_EXE), "color-bench", str(std_p), str(ph_p), str(spec_tb), str(out_tb)], check=True)
        tb_json = json.loads(out_tb.read_text())
        tb_runs = [r for r in tb_json["scaling_jobs"][0]["runs"] if r["valid"]]
        fit_tb = fit_loglog_scaling(tb_runs, "ops_total", 1e5)
        fit_tb_dis = fit_loglog_scaling(tb_runs, "ops_a_discharge", 1e5)
        fit_tb_rot = fit_loglog_scaling(tb_runs, "ops_b_rotocc", 1e5)

        spec_inc = WORK_DIR / f"job_inc_{lbl}.txt"
        out_inc = WORK_DIR / f"out_inc_{lbl}.json"
        spec_inc.write_text(
            f"INC_{lbl} INC_PHANTOM 1 {args.max_n_inc} {e['C']} {e['rules_path']} {len(e['active_ids'])} {ids_str}\n"
        )
        subprocess.run([str(TRIE_EXE), "color-bench", str(std_p), str(ph_p), str(spec_inc), str(out_inc)], check=True)
        inc_json = json.loads(out_inc.read_text())
        inc_runs = [r for r in inc_json["scaling_jobs"][0]["runs"] if r["valid"]]
        fit_inc = fit_loglog_scaling(inc_runs, "ops_total", 1e5)

        t_info = trie_by_lbl.get(lbl, {})
        pt_rec = {
            "cfgs": e["C"],
            "parts": e["R"],
            "logOps": round(fit_tb["pred_Z_n1e5"], 3),
            "logOps_inc_phantom": round(fit_inc["pred_Z_n1e5"], 3),
            "label": lbl,
        }
        measured_pts.append(pt_rec)
        detailed.append({
            **pt_rec,
            "rules_file": os.path.basename(e["rules_path"]),
            "active_file": os.path.basename(e["active_path"]),
            "dag_internal_nodes": t_info.get("dag_internal_nodes"),
            "max_trie_depth": t_info.get("max_depth"),
            "textbook_rsst_trie_fit": fit_tb,
            "textbook_discharge_fit": fit_tb_dis,
            "textbook_rotocc_fit": fit_tb_rot,
            "incremental_phantom_fit": fit_inc,
        })
        print(
            f"      -> {lbl}: logOps(O(n^2) DAG-Trie) = {pt_rec['logOps']:.3f} "
            f"(CI95={fit_tb['pred_Z_n1e5_ci95']}, R^2={fit_tb['r_squared']:.4f}) | "
            f"logOps(O(n) INC_PHANTOM) = {pt_rec['logOps_inc_phantom']:.3f}",
            flush=True,
        )

    out_mp = PURE_DIR / "measured_points.json"
    out_det = PURE_DIR / "logops_detailed_metrics.json"
    out_mp.write_text(json.dumps({"measured_points": measured_pts}, indent=2) + "\n")
    out_det.write_text(json.dumps({"vertex_charges_crosschecked": n_checked, "points": detailed}, indent=2) + "\n")
    print(f"[3/3] Saved {out_mp} and {out_det}!", flush=True)


if __name__ == "__main__":
    main()
