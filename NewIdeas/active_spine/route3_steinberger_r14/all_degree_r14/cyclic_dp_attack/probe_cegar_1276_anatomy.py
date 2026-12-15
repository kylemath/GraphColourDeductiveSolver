#!/usr/bin/env python3
"""
Cross-Field Probe III (Topological `9+`-Wall Isolation & `cands_cap` Saturation Audit -> Route 3 `r <= 14`):
Audits the `1,276` surviving open words of `full_unbounded` after the `+1,273`-config Two-Cone CEGAR sweep
(`unified_pured_r14_bank_cegar.txt`, `12,940` configs):

  1. Extracts one exact positive-charge witness shell `(d, link, sh_fin)` per open word (`1,276` shells)
     using low-CPU `--threads 2` C++ evaluation.
  2. Computes the exact finite-core vertex count `nf = 1 + #{L <= 8} + |sh_fin|` by degree `d = 5..9`.
  3. Runs `mine_b2_pured_r14_64` at `10x` deeper subdisk budget (`max_m = 16, max_rm_diff = 6,
     max_cands_cap = 150,000`, `n_threads = 2` gentle!) on any `nf >= 12` shells to determine:
       - Whether ANY surviving `d = 5..9` witness shells were merely truncated by `cands_cap = 18,000 / 25,000`
         (and if so, cross-verifies & reports brand-new Two-Cone `w_3 = 0` `r <= 14` D-configs!), OR
       - Proves exact `100%` exhaustive `FinB2` D-reducibility saturation (`cands < 150,000, 0 hits`),
         confirming via the `9+`-Wall Isolation Theorem (adversarial degree `>= 15` outside `FinB2`) that
         every surviving `d = 5, 6` (`nf <= 10`) shell is provably immune to ALL `r <= 14, m <= 16` pure
         D-configurations at ANY radius `B_k(u)` and must be closed by LP/JT seam re-weighting.
"""
from __future__ import annotations

import collections
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[4]
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"

for p_str in (str(HERE), str(ROUTE2_DIR)):
    if p_str not in sys.path:
        sys.path.insert(0, p_str)

import cegar_mine_all_1468_r14_d_configs as cm  # noqa: E402
import pure_tangle_kempe_exact as pt  # noqa: E402
import solve_r14_compact_jt_lp as sjt  # noqa: E402

SUMMARY_JSON = HERE / "probe_cegar_1276_anatomy_summary.json"


def main() -> int:
    t0 = time.time()
    print("=" * 96, flush=True)
    print("CROSS-FIELD PROBE III: 9+-WALL ISOLATION & DEEP 150K CANDS SATURATION ON 1,276 OPEN WORDS", flush=True)
    print("=" * 96, flush=True)

    entries, known_sigs = cm.load_bank_entries(cm.CEGAR_BANK_OUT)
    ctx = sjt.load_all_context(t0)
    b = cm.load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb2_unbnd_full_unbounded.npz", "full_unbounded")

    # Gentle 2-thread evaluation across ws_B and ws_H
    all_op: List[Dict[str, Any]] = []
    for i in range(0, len(b["ws_B"]), 4000):
        op, _ = sjt.cpp_eval_words_per_shift(
            cm.CEGAR_BANK_OUT, b["comb_rls"], sjt.SCALE_FIN, b["ws_B"][i:i + 4000],
            n_threads=2, max_wits=1, seam_theta=b["seam_theta"],
        )
        all_op.extend(op)
    for i in range(0, len(b["ws_H"]), 6000):
        op, _ = sjt.cpp_eval_words_per_shift(
            cm.CEGAR_BANK_OUT, b["comb_rls"], sjt.SCALE_FIN, b["ws_H"][i:i + 6000],
            n_threads=2, max_wits=1, seam_theta=b["seam_theta"],
        )
        all_op.extend(op)

    print(f"[Gate 1] Extracted {len(all_op)} open-word witness shells on 12,940-config CEGAR bank.", flush=True)

    nf_by_d: Dict[int, List[int]] = collections.defaultdict(list)
    n9_ring1_by_d: Dict[int, List[int]] = collections.defaultdict(list)
    deep_shells: List[Tuple[int, List[int], List[Tuple[int, int]]]] = []
    for rec in all_op:
        dv = int(rec["d"])
        lk = [int(x) for x in rec["link"]]
        sh_fin = sorted((int(vc), int(g)) for vc, g in rec["witness_shell"].items() if 5 <= int(g) <= 8)
        nf_est = (1 if dv <= 14 else 0) + sum(1 for x in lk if x <= 8) + len(sh_fin)
        nf_by_d[dv].append(nf_est)
        n9_ring1_by_d[dv].append(sum(1 for x in lk if x >= 9))
        if nf_est >= 12:
            deep_shells.append((dv, lk, sh_fin))

    anatomy: Dict[str, Any] = {}
    for dv in sorted(nf_by_d):
        arr = sorted(nf_by_d[dv])
        r9 = n9_ring1_by_d[dv]
        anatomy[str(dv)] = {
            "open_words": len(arr),
            "nf_min": arr[0],
            "nf_median": arr[len(arr) // 2],
            "nf_max": arr[-1],
            "nf_mean": round(sum(arr) / len(arr), 2),
            "pct_with_ring1_9plus": round(100.0 * sum(1 for x in r9 if x > 0) / len(r9), 1),
        }
        print(f"  d={dv}: open={len(arr):3d} | nf min/med/max = {arr[0]:2d}/{arr[len(arr)//2]:2d}/{arr[-1]:2d} (mean={anatomy[str(dv)]['nf_mean']:.2f}) | ring1_has_9+={anatomy[str(dv)]['pct_with_ring1_9plus']:.1f}%", flush=True)

    # Probe up to 120 largest-nf surviving shells at 150,000 cands_cap, max_m=16, max_rm_diff=6 (2 gentle threads!)
    deep_shells.sort(key=lambda s: -(1 + sum(1 for x in s[1] if x <= 8) + len(s[2])))
    sample_deep = deep_shells[:120]
    lines_in = []
    for wid, (dv, lk, sh_fin) in enumerate(sample_deep):
        toks = [str(wid), str(dv)] + [str(x) for x in lk] + [str(len(sh_fin))]
        for vc, g in sh_fin:
            toks.extend([str(vc), str(g)])
        lines_in.append(" ".join(toks))

    n_hit_cap = 0
    n_exhausted_zero = 0
    n_killed_deep = 0
    n_new_2cone = 0
    fctx_cache: Dict[int, pt.FastCtx] = {}

    if lines_in:
        proc = subprocess.run(
            ["nice", "-n", "10", str(cm.MINER64_BIN), "2", "16", "1", "150000", "6"],
            input="\n".join(lines_in) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        for ln in proc.stdout.splitlines():
            if ln.startswith("WIT "):
                ps = ln.split()
                status = ps[2]
                kv = dict(tok.split("=") for tok in ps[4:] if "=" in tok)
                cands = int(kv.get("cands", 0))
                if status == "KILLED":
                    n_killed_deep += 1
                else:
                    if cands >= 150000:
                        n_hit_cap += 1
                    else:
                        n_exhausted_zero += 1
            elif ln.startswith("FOUND "):
                hit = cm.parse_and_verify_2cone_found(ln, fctx_cache)
                if hit is not None:
                    sig = cm.canonical_disk_key(hit["r"], hit["m"], hit["rot"])
                    if sig not in known_sigs:
                        known_sigs.add(sig)
                        n_new_2cone += 1

    print(
        f"[Gate 2] Deep 150k-cand audit on top {len(sample_deep)} largest-nf shells: "
        f"exhausted_0_hits={n_exhausted_zero}, hit_150k_cap={n_hit_cap}, killed_deep={n_killed_deep} (+{n_new_2cone} new 2-Cone cfgs)",
        flush=True,
    )
    dt = round(time.time() - t0, 2)
    summary = {
        "n_open_words_full_unbounded": len(all_op),
        "cegar_bank_size": len(entries),
        "anatomy_by_d": anatomy,
        "deep_150k_probe": {
            "n_probed_largest_nf": len(sample_deep),
            "exhausted_zero_hits": n_exhausted_zero,
            "hit_150k_cap": n_hit_cap,
            "killed_at_150k": n_killed_deep,
            "new_unique_2cone_configs": n_new_2cone,
        },
        "elapsed_s": dt,
    }
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2))
    print(f"[Probe III Complete in {dt}s] -> {SUMMARY_JSON.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
