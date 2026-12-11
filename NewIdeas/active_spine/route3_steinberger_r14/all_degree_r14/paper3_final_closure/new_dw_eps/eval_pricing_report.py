#!/usr/bin/env python3
"""
Evaluate headroom & generate `trackA_pricing_report.json` + `trackA_pricing_report.md`.

For all existing M=39 EPs and all newly certified `new_dw_eps/trackA_dw_*.npz` EPs:
  - Computes exact seam dot products `g^T theta` and reduced costs `RC` against
    `v5_dual_barrier.npz`, `v4_dual_barrier.npz`, `v8_snap_dual_barrier.npz` (if present),
    and `EXP/barrier_{42,56,57}k_exact_dual.npz`.
  - Records `tau`, `max(beta_F)`, `max(beta_E)`, `min(beta_E)`, distinctness vs existing 39 EPs,
    and exact-Z `audit_one_npz` certification outcome.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"
NEW_EPS = P3 / "new_dw_eps"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3), str(NEW_EPS)):
    if p not in sys.path:
        sys.path.insert(0, p)

from audit_tpl_eps_exact_int import build_I_verifier_context, audit_one_npz, SCALE as SCALE_I
from run_free_al_pricing import build_seam_keys, load_baseline_39_eps, extract_gradient


def main() -> None:
    t0 = time.time()
    ap = argparse.ArgumentParser()
    ap.add_argument("--audit-baseline", action="store_true", help="Also run audit_one_npz on all baseline 39 EPs (slow).")
    args = ap.parse_args()

    eks, edge5_id, fks, face12_id = build_seam_keys()
    baseline_eps = load_baseline_39_eps(eks, fks)

    # Load Track A EPs
    trackA_paths = sorted(NEW_EPS.glob("trackA_dw_*.npz"))
    trackA_eps = []
    for p in trackA_paths:
        z = np.load(p)
        tau = z["tau"].astype(np.float64) if "tau" in z else z["tau_55q8"].astype(np.float64)
        trackA_eps.append({
            "name": p.name,
            "path": str(p),
            "be": z["beta_E"].astype(np.float64),
            "bf": z["beta_F"].astype(np.float64),
            "tau": tau,
            "dw_rc_saved": float(z["dw_rc"]) if "dw_rc" in z.files else None,
        })

    # Load any extra live v8 p3_dw_ep_*.npz beyond p3_dw_ep_01.npz
    extra_live_eps = []
    for p_live in sorted(NEW_EPS.glob("p3_dw_ep_*.npz")):
        if p_live.name == "p3_dw_ep_01.npz":
            continue
        z_l = np.load(p_live)
        tau_l = z_l["tau"].astype(np.float64) if "tau" in z_l else z_l["tau_55q8"].astype(np.float64)
        extra_live_eps.append({
            "name": p_live.name,
            "path": str(p_live),
            "be": z_l["beta_E"].astype(np.float64),
            "bf": z_l["beta_F"].astype(np.float64),
            "tau": tau_l,
            "dw_rc_saved": float(z_l["dw_rc"]) if "dw_rc" in z_l.files else None,
        })

    # Audit Track A EPs (and optionally baseline)
    ctx = build_I_verifier_context(t0)
    audits = {}
    for e in trackA_eps:
        audits[e["name"]] = audit_one_npz(Path(e["path"]), ctx)
    if args.audit_baseline:
        for e in baseline_eps:
            audits[e["name"]] = audit_one_npz(Path(e["path"]), ctx)

    # Extract dual gradients
    barrier_specs = [
        ("v5", P3 / "v5_dual_barrier.npz", P3 / "paper3_v5_nonneg_cg_state.pkl"),
        ("v4", P3 / "v4_dual_barrier.npz", P3 / "paper3_v4_locked8_state.pkl"),
        ("v8_live", P3 / "v8_dual_barrier.npz", P3 / "paper3_v8_state.pkl"),
        ("v8_snap", P3 / "diag_alt_solvers/v8_snap_dual_barrier.npz", P3 / "paper3_v8_state.pkl"),
        ("42k", EXP / "barrier_42k_exact_dual.npz", None),
        ("56k", EXP / "barrier_56k_exact_dual.npz", None),
        ("57k", EXP / "barrier_57k_exact_dual.npz", None),
    ]
    barriers = {}
    for bname, dp, sp in barrier_specs:
        if not dp.exists():
            continue
        g_E, g_F, g_tau, ginfo = extract_gradient(dp, sp, eks, edge5_id, fks, face12_id)
        base_dots = [float(g_E @ e["be"] + g_F @ e["bf"] + g_tau @ e["tau"]) for e in baseline_eps]
        best_base_idx = int(np.argmin(base_dots))
        all_pre_eps = baseline_eps + extra_live_eps
        all_pre_dots = [float(g_E @ e["be"] + g_F @ e["bf"] + g_tau @ e["tau"]) for e in all_pre_eps]
        best_all_pre_idx = int(np.argmin(all_pre_dots))
        barriers[bname] = {
            "dual_path": str(dp),
            "z_pure": None if np.isnan(ginfo["z_pure"]) else float(ginfo["z_pure"]),
            "n_supp": ginfo["n_supp"],
            "grad_err": ginfo["grad_err"],
            "g_E": g_E,
            "g_F": g_F,
            "g_tau": g_tau,
            "best_baseline_dot": float(base_dots[best_base_idx]),
            "best_baseline_ep": baseline_eps[best_base_idx]["name"],
            "best_with_ep02_dot": float(all_pre_dots[best_all_pre_idx]),
            "best_with_ep02_ep": all_pre_eps[best_all_pre_idx]["name"],
        }

    def summarize_ep(e: dict, is_new: bool) -> dict:
        be, bf, tau = e["be"], e["bf"], e["tau"]
        theta = np.concatenate([be, bf, tau])
        min_l1_dist_base = None
        min_linf_dist_base = None
        closest_base = None
        if is_new:
            for b in baseline_eps:
                btheta = np.concatenate([b["be"], b["bf"], b["tau"]])
                l1 = float(np.sum(np.abs(theta - btheta)))
                linf = float(np.max(np.abs(theta - btheta)))
                if min_linf_dist_base is None or linf < min_linf_dist_base:
                    min_linf_dist_base = linf
                    min_l1_dist_base = l1
                    closest_base = b["name"]
        rc_by_barrier = {}
        rc_with_ep02 = {}
        dot_by_barrier = {}
        for bname, binfo in barriers.items():
            dot = float(binfo["g_E"] @ be + binfo["g_F"] @ bf + binfo["g_tau"] @ tau)
            dot_by_barrier[bname] = dot
            rc_by_barrier[bname] = dot - binfo["best_baseline_dot"]
            rc_with_ep02[bname] = dot - binfo["best_with_ep02_dot"]
        rec = {
            "name": e["name"],
            "path": e["path"],
            "is_trackA_new": is_new,
            "tau": [float(v) for v in tau],
            "max_beta_F": float(bf.max()),
            "beta_F": [float(v) for v in bf],
            "max_beta_E": float(be.max()),
            "min_beta_E": float(be.min()),
            "dots": dot_by_barrier,
            "rc_vs_baseline39": rc_by_barrier,
            "rc_vs_all40_with_ep02": rc_with_ep02,
        }
        if is_new:
            rec["distinct_vs_baseline39"] = {
                "closest_ep": closest_base,
                "min_linf_diff": min_linf_dist_base,
                "min_l1_diff": min_l1_dist_base,
            }
            rec["audit"] = audits[e["name"]]
        elif e["name"] in audits:
            rec["audit"] = audits[e["name"]]
        return rec

    new_records = [summarize_ep(e, True) for e in trackA_eps]
    live_ep02_records = [summarize_ep(e, False) for e in extra_live_eps]
    base_records = [summarize_ep(e, False) for e in baseline_eps]

    headroom_summary = {}
    for bname, binfo in barriers.items():
        best_new_rc = min((r["rc_vs_baseline39"][bname] for r in new_records), default=None)
        best_new_rc_vs40 = min((r["rc_vs_all40_with_ep02"][bname] for r in new_records), default=None)
        best_new_name = None
        if new_records:
            best_rec = min(new_records, key=lambda r: r["rc_vs_baseline39"][bname])
            best_new_name = best_rec["name"]
        headroom_summary[bname] = {
            "z_pure": binfo["z_pure"],
            "best_baseline39_ep": binfo["best_baseline_ep"],
            "best_baseline39_dot": binfo["best_baseline_dot"],
            "best_with_ep02_ep": binfo["best_with_ep02_ep"],
            "best_with_ep02_dot": binfo["best_with_ep02_dot"],
            "best_trackA_ep": best_new_name,
            "best_trackA_rc": best_new_rc,
            "best_trackA_rc_vs_all40": best_new_rc_vs40,
            "has_headroom_lt_neg1e4": (best_new_rc is not None and best_new_rc < -1e-4),
            "has_headroom_vs_all40_lt_neg1e4": (best_new_rc_vs40 is not None and best_new_rc_vs40 < -1e-4),
            "saturates_ge_neg1e4": (best_new_rc is not None and best_new_rc >= -1e-4),
        }

    report = {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "baseline_ep_count": len(baseline_eps),
        "live_v8_ep02_present": bool(extra_live_eps),
        "trackA_new_ep_count": len(trackA_eps),
        "all_trackA_certified": all(r["audit"]["ok"] for r in new_records) if new_records else False,
        "headroom_summary": headroom_summary,
        "trackA_new_eps": new_records,
        "live_v8_extra_eps": live_ep02_records,
        "baseline_39_eps": base_records,
    }
    json_path = NEW_EPS / "trackA_pricing_report.json"
    json_path.write_text(json.dumps(report, indent=2), encoding="utf-8")

    # Write concise Markdown summary
    lines = [
        "# Track A DW `I`-EP Pricing & Headroom Report",
        "",
        f"- **Baseline EPs evaluated:** `{len(baseline_eps)}`",
        f"- **New Track A certified EPs:** `{len(trackA_eps)}` (all `audit_one_npz` passed: `{report['all_trackA_certified']}`)",
        "",
        "## Headroom Summary Across Dual Barriers",
        "",
        "| Barrier | `z_pure` | Best Existing (M=39) | Best Baseline `g^T theta` | Best Track A EP | Best Track A `RC` | Headroom (`RC < -1e-4`) |",
        "| :--- | ---: | :--- | ---: | :--- | ---: | :--- |",
    ]
    for bname, hs in headroom_summary.items():
        zp_s = f"{hs['z_pure']:+.6f}" if hs["z_pure"] is not None else "n/a"
        rc_s = f"{hs['best_trackA_rc']:+.6f}" if hs["best_trackA_rc"] is not None else "n/a"
        hr_s = "YES" if hs["has_headroom_lt_neg1e4"] else ("NO (saturates)" if hs["saturates_ge_neg1e4"] else "n/a")
        lines.append(
            f"| `{bname}` | `{zp_s}` | `{hs['best_baseline39_ep']}` | `{hs['best_baseline39_dot']:+.6f}` | "
            f"`{hs['best_trackA_ep'] or 'n/a'}` | `{rc_s}` | **{hr_s}** |"
        )
    lines.extend([
        "",
        "## New Track A Certified EPs (`audit_one_npz` at `SCALE = 720,720,000`)",
        "",
        "| EP Filename | `ok` | `max_nl` | `max_l` | `max_reop` | `tau` | `max(beta_F)` | `max(beta_E)` | `RC(v5)` | `RC(v4)` | `RC(v8_live)` | `RC(v8_snap)` |",
        "| :--- | :---: | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for r in new_records:
        a = r["audit"]
        tau_s = "[" + ", ".join(f"{v:.5f}" for v in r["tau"]) + "]"
        rc_v5 = f"{r['rc_vs_baseline39']['v5']:+.6f}" if "v5" in r["rc_vs_baseline39"] else "n/a"
        rc_v4 = f"{r['rc_vs_baseline39']['v4']:+.6f}" if "v4" in r["rc_vs_baseline39"] else "n/a"
        rc_v8l = f"{r['rc_vs_baseline39']['v8_live']:+.6f}" if "v8_live" in r["rc_vs_baseline39"] else "n/a"
        rc_v8s = f"{r['rc_vs_baseline39']['v8_snap']:+.6f}" if "v8_snap" in r["rc_vs_baseline39"] else "n/a"
        lines.append(
            f"| `{r['name']}` | `{a['ok']}` | `{a['max_nl']/SCALE_I:+.6f}` | `{a['max_l']/SCALE_I:+.6f}` | "
            f"`{a['max_reop']/SCALE_I:+.6f}` | `{tau_s}` | `{r['max_beta_F']:.4f}` | `{r['max_beta_E']:.4f}` | "
            f"`{rc_v5}` | `{rc_v4}` | `{rc_v8l}` | `{rc_v8s}` |"
        )
    md_path = NEW_EPS / "trackA_pricing_report.md"
    md_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {json_path} and {md_path} [{time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
