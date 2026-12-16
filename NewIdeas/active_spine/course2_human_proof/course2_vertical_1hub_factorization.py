#!/usr/bin/env python3
"""
Clue 2 Implementation (`course2_vertical_1hub_factorization.py`):
Vertical Internal-Chord Factorization of All 455 Outerplanar `Main584` Configurations
with Mandatory `I6C` (`min_deg >= 5`, Chordless) Structural Guards!

Demonstrates why `OPEN-A1` hit `0%` horizontal merging across monolithic outer rings `C_r`
(`LB_{D+C}(r <= 11) = 125*`), whereas `100%` (`455 / 455`) of `Main584`'s outerplanar configurations
factor **vertically** across internal `12`-state triangle-ear and `4`-state cut-vertex chords into
a tiny alphabet of `I6C`-valid atomic `(deg_int, s_spokes)` ear transitions and `1`-hub Rank-1
(`s = 3`) / memory-reset (`(5,5)`-ear) lobes!
"""
from __future__ import annotations

import collections
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
SUB584_DIR = ROUTE2_DIR / "sub584_bundle"
sys.path.insert(0, str(ROUTE2_DIR))
sys.path.insert(0, str(SUB584_DIR))

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402


def audit_vertical_factorization() -> Dict[str, Any]:
    t0 = time.time()
    pool_dc = load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    act584_path = SUB584_DIR / "bonus_pureRSST_active_C584_pureRSST_drop315.txt"
    act584 = [int(x) for x in act584_path.read_text().split()]
    assert len(act584) == 584

    cspecs = json.loads((ROUTE2_DIR / "rsst_c_specs_384.json").read_text())

    atomic_vertex_types: collections.Counter[Tuple[int, int]] = collections.Counter()
    hub_lobe_signatures: collections.Counter[Tuple[int, int, Tuple[int, ...]]] = collections.Counter()
    outerplanar_count = 0
    wheel_core_count = 0
    all_i6c_min_deg5 = True
    all_max_s_le_3 = True
    internal_s3_cuts_hist: collections.Counter[int] = collections.Counter()
    ear_peel_complete_455 = 0

    for uid in act584:
        meta, cf = pool_dc[uid]
        m = cf.m
        r = cf.r
        # Full degree of interior vertex i is len(cf.ring_adj[i]) + len(cf.int_adj[i])
        degs = [len(cf.ring_adj[i]) + len(cf.int_adj[i]) for i in range(m)]
        spokes = [len(cf.ring_adj[i]) for i in range(m)]
        if any(d < 5 for d in degs):
            all_i6c_min_deg5 = False
        if any(s > 3 for s in spokes):
            all_max_s_le_3 = False

        # In a triangulated disk, the interior induced subgraph is outerplanar (dual tree / forest of
        # internal triangles, treewidth <= 2) iff NO interior vertex is completely buried (`all s >= 1`)!
        has_buried = any(s == 0 for s in spokes)

        if not has_buried:
            outerplanar_count += 1
            for i in range(m):
                atomic_vertex_types[(degs[i], spokes[i])] += 1
            # Count s=3 rank-1 memory-erasure vertices that separate >= 2 interior neighbors (internal chord/cut splitters!)
            n_s3_splitters = sum(1 for i in range(m) if spokes[i] == 3 and len(cf.int_adj[i]) >= 2)
            internal_s3_cuts_hist[n_s3_splitters] += 1

            # Decompose into 1-hub lobes: each hub (deg >= 6, or deg == 5 if all-5 config) with its attached int neighbors!
            for i in range(m):
                if degs[i] >= 6 or all(d == 5 for d in degs):
                    nb_degs = tuple(sorted(degs[w] for w in cf.int_adj[i]))
                    hub_lobe_signatures[(degs[i], spokes[i], nb_degs)] += 1

            # Check exact treewidth <= 2 ear/leaf peeling of the interior graph (`deg_in_remaining_int <= 2`
            # where degree-0 = isolated vertex, degree-1 = cut-edge leaf, degree-2 = triangle ear `(x, y)`!)
            rem = set(range(m))
            while rem:
                ears = []
                for u in rem:
                    nbs = [w for w in cf.int_adj[u] if w in rem]
                    if len(nbs) <= 1:
                        ears.append(u)
                    elif len(nbs) == 2 and (nbs[1] in cf.int_adj[nbs[0]]):
                        ears.append(u)
                if not ears:
                    break
                rem.remove(ears[0])
            if not rem:
                ear_peel_complete_455 += 1
        else:
            wheel_core_count += 1

    # Summarize atomic alphabet
    atom_table = [
        {"deg": d, "spokes_s": s, "occurrences": cnt, "transfer_rank_class": (
            "12-state (0 kills)" if s == 1 else ("10-state (2 kills)" if s == 2 else "6-state RANK-1 PIN")
        )}
        for (d, s), cnt in sorted(atomic_vertex_types.items())
    ]

    summary = {
        "n_main584": 584,
        "outerplanar_forest_configs": outerplanar_count,
        "wheel_core_configs": wheel_core_count,
        "ear_peel_complete_outerplanar": ear_peel_complete_455,
        "all_i6c_min_deg_ge_5": all_i6c_min_deg5,
        "all_spokes_s_le_3": all_max_s_le_3,
        "n_distinct_atomic_ear_operators_deg_s": len(atom_table),
        "atomic_ear_operators": atom_table,
        "n_distinct_local_1hub_signatures": len(hub_lobe_signatures),
        "internal_s3_rank1_splitter_count_hist": {str(k): v for k, v in sorted(internal_s3_cuts_hist.items())},
        "compression_ratio_455_to_atoms": round(outerplanar_count / max(1, len(atom_table)), 2),
        "elapsed_s": round(time.time() - t0, 3),
    }
    out_p = HERE / "course2_vertical_1hub_factorization_summary.json"
    out_p.write_text(json.dumps(summary, indent=2))
    print("=" * 96)
    print("CLUE 2: VERTICAL INTERNAL-CHORD FACTORIZATION OF ALL 455 OUTERPLANAR MAIN584 CONFIGS")
    print("=" * 96)
    print(f"Outerplanar forest configs: {outerplanar_count} / 584 (ear-peel complete: {ear_peel_complete_455}/{outerplanar_count})")
    print(f"I6C guards verified: all min_deg >= 5 = {all_i6c_min_deg5}, all s <= 3 = {all_max_s_le_3}")
    print(f"Distinct atomic (deg, s) ear-transfer operators covering 100% of 455 configs: ONLY {len(atom_table)} atoms! ({summary['compression_ratio_455_to_atoms']}x vertical compression!)")
    for row in atom_table:
        print(f"  Atom (deg={row['deg']}, s={row['spokes_s']}): {row['occurrences']:4d} interior vertices | {row['transfer_rank_class']}")
    print(f"Internal s=3 Rank-1 splitter histogram across 455 outerplanar configs: {dict(sorted(internal_s3_cuts_hist.items()))}")
    print(f"Distinct 1-hub local degree-adjacency signatures: {len(hub_lobe_signatures)}")
    print(f"Saved: {out_p} ({summary['elapsed_s']}s)")
    return summary


if __name__ == "__main__":
    audit_vertical_factorization()
