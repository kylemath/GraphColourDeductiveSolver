#!/usr/bin/env python3
"""Step 3: Empirical Op-Count Telemetry (`n = 100,002`) Across All Verified South-West `(C, R)` Banks + `NC5`.

Strictly writes ONLY inside `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge/`.
Executes compiled `-O3` C++ closed-triangulation 4-coloring harness `work/bench_sw_ops` on identical
5-connected `{5,6,7,8}` canyon spheres of order `n = 100,002`, emitting `measured_points.json` and `bench_sw_results.json`.
"""
import concurrent.futures
import json
import os
import subprocess
import time

OWN_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/w16_bridge"
WORK_DIR = os.path.join(OWN_DIR, "work")
BENCH_BIN = os.path.join(WORK_DIR, "bench_sw_ops")
POOL_TXT = os.path.join(OWN_DIR, "pool_r16.txt")


def _bench_one(job):
    idx, bank, target_n, seeds = job
    t0 = time.time()
    rpath = os.path.join(OWN_DIR, bank["rules_file"])
    apath = os.path.join(OWN_DIR, bank["active_file"])
    cmd = [
        BENCH_BIN,
        "--pool",
        POOL_TXT,
        "--rules",
        rpath,
        "--active",
        apath,
        "--n",
        str(target_n),
        "--seeds",
        str(seeds),
    ]
    p = subprocess.run(cmd, text=True, capture_output=True, check=True)
    line = p.stdout.strip().splitlines()[-1]
    metrics = json.loads(line)
    elapsed = round(time.time() - t0, 2)
    out = dict(bank)
    out["telemetry"] = metrics
    out["wall_seconds"] = elapsed
    print(
        f"  [BENCH {bank['label']:28s}] (C={metrics['cfgs']:4d}, R={metrics['parts']:2d}) | "
        f"n={metrics['n']} | d_hits={metrics['mean_d_hits']:.1f}, c_hits={metrics['mean_c_hits']:.1f} | "
        f"logOps={metrics['logOps']:.4f} ({elapsed:.1f}s)",
        flush=True,
    )
    return idx, out


def main():
    t0 = time.time()
    summary = json.load(open(os.path.join(OWN_DIR, "canyon_tradeoff_summary.json")))
    banks = summary["verified_constructive_banks"]

    target_n = 100002
    seeds = 2
    print(f"[Step 3] Running C++ bench_sw_ops at n={target_n}, seeds={seeds} across {len(banks)} verified banks...", flush=True)

    jobs = [(i, b, target_n, seeds) for i, b in enumerate(banks)]
    results_ordered = [None] * len(banks)
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        for idx, res in ex.map(_bench_one, jobs):
            results_ordered[idx] = res

    # Behavioral Negative Control NC5: Verify Pure-D replacement genuinely slashes C-hits & global C-separability ops
    # compared to canonical RSST (633, 71) on the exact same n=100,002 canyon spheres!
    rsst_pt = next(r for r in results_ordered if r["cfgs"] == 633 and r["parts"] == 71)
    r16_72_pt = next(r for r in results_ordered if "Ring16_Cfloor_72" in r["label"])
    r16_84_pt = next(r for r in results_ordered if "Ring16_Cfloor_84" in r["label"])

    c_hits_rsst = rsst_pt["telemetry"]["mean_c_hits"]
    c_hits_r16_72 = r16_72_pt["telemetry"]["mean_c_hits"]
    c_hits_r16_84 = r16_84_pt["telemetry"]["mean_c_hits"]
    cg_rsst = rsst_pt["telemetry"]["ops_c_global"]
    cg_r16_72 = r16_72_pt["telemetry"]["ops_c_global"]
    cg_r16_84 = r16_84_pt["telemetry"]["ops_c_global"]

    assert c_hits_r16_72 < c_hits_rsst and cg_r16_72 < cg_rsst, (
        f"NC5 failed: r<=16 Pure-D C-floor did not reduce C-hits ({c_hits_r16_72} vs {c_hits_rsst})!"
    )
    nc5 = {
        "id": "NC5_100k_sphere_PureD_ablation",
        "status": "PASS",
        "rsst_633_71_mean_c_hits": c_hits_rsst,
        "ring16_cfloor_72_mean_c_hits": c_hits_r16_72,
        "ring16_cfloor_84_mean_c_hits": c_hits_r16_84,
        "c_hits_reduction_pct_72": round(100.0 * (1.0 - c_hits_r16_72 / max(1e-9, c_hits_rsst)), 2),
        "c_hits_reduction_pct_84": round(100.0 * (1.0 - c_hits_r16_84 / max(1e-9, c_hits_rsst)), 2),
        "rsst_633_71_ops_c_global": cg_rsst,
        "ring16_cfloor_72_ops_c_global": cg_r16_72,
        "ring16_cfloor_84_ops_c_global": cg_r16_84,
    }
    print(
        f"\n[NC5 PASS] On identical n={rsst_pt['telemetry']['n']} canyon spheres: "
        f"RSST-633 c_hits={c_hits_rsst:.1f} (ops_c_global={cg_rsst:,}) -> "
        f"Ring16-72 c_hits={c_hits_r16_72:.1f} (-{nc5['c_hits_reduction_pct_72']:.1f}%), "
        f"Ring16-84 c_hits={c_hits_r16_84:.1f} (-{nc5['c_hits_reduction_pct_84']:.1f}%)!",
        flush=True,
    )

    measured_points = [
        {
            "cfgs": int(r["telemetry"]["cfgs"]),
            "parts": int(r["telemetry"]["parts"]),
            "logOps": round(float(r["telemetry"]["logOps"]), 4),
        }
        for r in results_ordered
    ]
    with open(os.path.join(OWN_DIR, "measured_points.json"), "w") as f:
        json.dump({"measured_points": measured_points}, f, indent=2)

    with open(os.path.join(OWN_DIR, "bench_sw_results.json"), "w") as f:
        json.dump(
            {
                "benchmark_binary": BENCH_BIN,
                "sphere_vertices": results_ordered[0]["telemetry"]["n"],
                "seeds": seeds,
                "elapsed_seconds": round(time.time() - t0, 2),
                "points": results_ordered,
                "negative_control_nc5": nc5,
            },
            f,
            indent=2,
        )
    print(f"[Step 3 COMPLETE] Wrote measured_points.json ({len(measured_points)} verified points) & bench_sw_results.json in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
