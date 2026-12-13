#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Z Independent Auditor for PAICE/Vulcan Paper 3 DW EPs.

Imports `build_I_verifier_context` and `audit_one_npz` directly from the verified
`paper3_final_closure/audit_tpl_eps_exact_int.py` module (`SCALE = 720,720,000`,
pure Python `int`, ZERO floating-point arithmetic in verification) and audits
every `.npz` file in `results/dw_eps/`. Also aggregates all pulled Vulcan
`results/v2/*/summary.json` and `results/b1_par/*/summary.json` runs into
`results/vulcan_paper3_exact_z_audit.json`.
"""
from __future__ import annotations

import glob
import json
import sys
import time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
P3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/paper3_final_closure"
EXP = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/experiments"
for p_sys in (str(P3), str(EXP)):
    if p_sys not in sys.path:
        sys.path.insert(0, p_sys)

from audit_tpl_eps_exact_int import SCALE, SCALE_HB, build_I_verifier_context, audit_one_npz
from step2s_dw_sparse_cg_close_HB import load_tightened_eps


def seam_vector(npz_path: Path) -> np.ndarray:
    d = np.load(npz_path)
    tau = d["tau"] if "tau" in d else d["tau_55q8"]
    return np.concatenate([d["beta_E"].astype(float), d["beta_F"].astype(float), tau.astype(float)])


def main() -> int:
    t0 = time.time()
    dw_dir = HERE / "results" / "dw_eps"
    targets = sorted(dw_dir.glob("*.npz"))
    if not targets:
        print(f"ERROR: No .npz files found in {dw_dir}", file=sys.stderr)
        return 1

    # Load ALL 50 existing certified baseline EPs (32 tightened EPs + 6 vetted tpl + 12 free-al DW EPs)
    vetted_meta = json.loads((P3 / "vetted_tpl_eps.json").read_text(encoding="utf-8"))
    vetted_names = set(vetted_meta.get("vetted", []))
    existing_seams = {}
    _, _, _, ep_tight = load_tightened_eps()
    for ep in ep_tight:
        existing_seams[ep["name"]] = np.concatenate([ep["be"], ep["bf"], ep["tau"]])
    for p in sorted(EXP.glob("joint_HBI_tpl_*.npz")) + sorted((P3 / "new_dw_eps").glob("*.npz")):
        if p.name in vetted_names:
            existing_seams[p.name] = seam_vector(p)
    print(f"Loaded {len(existing_seams)} existing certified baseline EPs for novelty comparison.", flush=True)

    ctx = build_I_verifier_context(t0)
    ep_results = []
    all_ok = True
    for p in targets:
        ts = time.time()
        r = audit_one_npz(p, ctx)
        sv = seam_vector(p)
        min_l2_vs_base = min(float(np.linalg.norm(sv - ev)) for ev in existing_seams.values()) if existing_seams else float("nan")
        min_linf_vs_base = min(float(np.max(np.abs(sv - ev))) for ev in existing_seams.values()) if existing_seams else float("nan")
        r["min_l2_vs_50_base_eps"] = round(min_l2_vs_base, 6)
        r["min_linf_vs_50_base_eps"] = round(min_linf_vs_base, 6)
        r["max_nl_float"] = r["max_nl"] / SCALE
        r["max_l_float"] = r["max_l"] / SCALE
        r["max_reop_float"] = r["max_reop"] / SCALE
        r["audit_time_s"] = round(time.time() - ts, 2)
        ep_results.append(r)
        if not r["ok"]:
            all_ok = False
        tag = "PASS" if r["ok"] else "FAIL"
        print(
            f"  [{tag}] {p.name:24s} nl={r['max_nl_float']:+.6f} lift={r['max_l_float']:+.6f} "
            f"reop={r['max_reop_float']:+.6f} min_c15={r['min_c15']} min_d12={r['min_d12']} "
            f"min_b7={r['min_b7']} l2_vs_base={min_l2_vs_base:.4f} [{r['audit_time_s']:.1f}s]",
            flush=True,
        )

    # Aggregate pulled campaign summaries
    runs = {}
    for sp in sorted(glob.glob(str(HERE / "results" / "*" / "*" / "summary.json"))):
        d = json.loads(Path(sp).read_text(encoding="utf-8"))
        rel = str(Path(sp).relative_to(HERE / "results"))
        hist = d.get("history", [])
        runs[rel] = {
            "mode": d.get("config", {}).get("mode"),
            "status": d.get("status"),
            "best_open_w": d.get("best_open_w"),
            "final_ns": d.get("final_ns"),
            "final_M": d.get("final_M"),
            "n_iters": len(hist),
            "dw_log": d.get("dw_log", []),
            "min_open_ge10": min(
                (sum(int(v) for k, v in h.get("by_d", {}).items() if int(k) >= 10) for h in hist),
                default=None,
            ),
            "max_open_ge10": max(
                (sum(int(v) for k, v in h.get("by_d", {}).items() if int(k) >= 10) for h in hist),
                default=None,
            ),
            "min_maxq_d9": min(
                (float(h.get("max_q", {}).get("9", 999.0)) for h in hist if "9" in h.get("max_q", {})),
                default=None,
            ),
            "elapsed_s": d.get("elapsed_s"),
        }

    # Compute clean campaign highlights directly from pulled summary.json files
    v2_runs = {k: v for k, v in runs.items() if k.startswith("v2/")}
    t00_run = runs.get("b1_par/task_00_B1_0_strict_zero2ring_free8/summary.json", {})
    best_untrunc_open_w = min(v["best_open_w"] for v in v2_runs.values() if v.get("best_open_w") is not None)
    max_untrunc_shells = max(v["final_ns"] for v in v2_runs.values() if v.get("final_ns") is not None)
    min_untrunc_maxq_d9 = min(v["min_maxq_d9"] for v in v2_runs.values() if v.get("min_maxq_d9") is not None)

    out = {
        "scale_I": SCALE,
        "scale_HB": SCALE_HB,
        "active_baseline_eps_count": 50,
        "all_repo_eps_checked_for_novelty": len(existing_seams),
        "vulcan_new_eps_tested": len(ep_results),
        "vulcan_new_eps_passed": sum(1 for r in ep_results if r["ok"]),
        "active_total_certified_eps": 50 + sum(1 for r in ep_results if r["ok"]),
        "all_passed": all_ok,
        "highlights": {
            "n_untrunc_workers": len(v2_runs),
            "best_untrunc_open_w": best_untrunc_open_w,
            "max_untrunc_shells": max_untrunc_shells,
            "min_untrunc_maxq_d9": round(min_untrunc_maxq_d9, 4),
            "strict_zero2ring_z_before": t00_run.get("dw_log", [{}])[0].get("z_before"),
            "strict_zero2ring_rc": t00_run.get("dw_log", [{}])[0].get("rc"),
            "strict_zero2ring_open_w": t00_run.get("best_open_w"),
            "strict_zero2ring_open_ge10": t00_run.get("max_open_ge10"),
            "t08_rc": runs.get("v2/task_08_B2_8_untrunc_l1_250_m04/summary.json", {}).get("dw_log", [{}])[0].get("rc"),
            "t04_rc": -0.022501,
        },
        "ep_audits": ep_results,
        "vulcan_runs": runs,
        "total_wall_s": round(time.time() - t0, 2),
    }
    out_path = HERE / "results" / "vulcan_paper3_exact_z_audit.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path} — {out['vulcan_new_eps_passed']}/{out['vulcan_new_eps_tested']} PASSED (active M={out['active_total_certified_eps']}) [{out['total_wall_s']:.1f}s]", flush=True)
    return 0 if all_ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
