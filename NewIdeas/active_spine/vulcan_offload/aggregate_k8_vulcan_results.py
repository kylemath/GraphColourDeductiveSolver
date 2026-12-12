#!/usr/bin/env python3
"""
Aggregate and Cross-Verify All 16 Orthogonal Z_2^4 Exact GMP Bareiss Blocks
of the Full Uncompressed 6,202 x 6,202 Matrix H_8^{sp}(u) Computed on Vulcan
(`NewIdeas/active_spine/vulcan_offload/aggregate_k8_vulcan_results.py`).
"""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RESULTS_DIR = HERE / "vulcan_results"
OUT_JSON = HERE / "k8_full_6202_exact_inertia_summary.json"

EVAL_PTS = ["0", "1/2", "1", "3/2", "2", "5/2", "3", "7/2", "4", "9/2", "5"]


def main() -> None:
    blocks = []
    for chi in range(16):
        p = RESULTS_DIR / f"k8_chi_{chi}.json"
        assert p.exists(), f"Missing Vulcan block certificate: {p}"
        rec = json.loads(p.read_text(encoding="utf-8"))
        assert rec["k"] == 8 and rec["chi_mask"] == chi
        assert rec["total_orbits_verified"] == 6202
        assert rec["valid_matchings_verified"] == 1190672
        assert rec["exact_symmetry_verified"] is True
        assert rec["exact_gmp_bareiss_zero_remainder"] is True
        blocks.append(rec)

    total_dim = sum(b["block_dim"] for b in blocks)
    assert total_dim == 6202, f"Direct sum dim mismatch: {total_dim} != 6202"

    # Cross-check S_4 conjugacy: all blocks with the same Hamming weight must have identical dim & inertia!
    by_wt: dict[int, list[dict]] = defaultdict(list)
    for b in blocks:
        by_wt[b["hamming_weight"]].append(b)
    for wt, grp in sorted(by_wt.items()):
        ref = grp[0]
        for other in grp[1:]:
            assert other["block_dim"] == ref["block_dim"], f"Weight {wt} dim mismatch"
            assert other["inertias"] == ref["inertias"], f"Weight {wt} inertia mismatch"

    full_inertia: dict[str, dict[str, int]] = {}
    for pt in EVAL_PTS:
        pos = sum(b["inertias"][pt]["pos"] for b in blocks)
        neg = sum(b["inertias"][pt]["neg"] for b in blocks)
        zero = sum(b["inertias"][pt]["zero"] for b in blocks)
        assert pos + neg + zero == 6202
        full_inertia[pt] = {"pos": pos, "neg": neg, "zero": zero}

    # Verify Riordan R_8 = 91 at u = 0, compact USp(4) PSD at u = 2, compact USp(6) PSD at u = 4,
    # and full Hilbert restoration (+6202, 0, 0) for u > 4!
    assert full_inertia["0"] == {"pos": 91, "neg": 0, "zero": 6111}, f"Bad u=0 inertia: {full_inertia['0']}"
    assert full_inertia["2"]["neg"] == 0, f"Expected USp(4) PSD at u=2, got {full_inertia['2']}"
    assert full_inertia["4"]["neg"] == 0, f"Expected USp(6) PSD at u=4, got {full_inertia['4']}"
    assert full_inertia["9/2"] == {"pos": 6202, "neg": 0, "zero": 0}
    assert full_inertia["5"] == {"pos": 6202, "neg": 0, "zero": 0}

    summary = {
        "k": 8,
        "total_orbits_D": 6202,
        "valid_brauer_matchings": 1190672,
        "z2_4_block_dims": [b["block_dim"] for b in blocks],
        "s4_hamming_weight_conjugacy_verified": True,
        "exact_gmp_bareiss_zero_remainder_all_16_blocks": True,
        "full_6202x6202_exact_inertia": full_inertia,
        "max_block_elapsed_seconds": max(b["elapsed_seconds"] for b in blocks),
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("=" * 84)
    print("FULL UNCOMPRESSED k = 8 (6,202 x 6,202) EXACT GMP BAREISS INERTIA TABLE (VULCAN)")
    print("=" * 84)
    print(f"  Z_2^4 block dims (sum={total_dim}): {summary['z2_4_block_dims']}")
    for pt in EVAL_PTS:
        x = full_inertia[pt]
        print(f"  u = {pt:3s} : (+{x['pos']:4d}, -{x['neg']:4d}, {x['zero']:4d})")
    print(f"\nPASS_K8_FULL_6202_VULCAN_EXACT_INERTIA (EXIT 0) -> {OUT_JSON}")


if __name__ == "__main__":
    main()
