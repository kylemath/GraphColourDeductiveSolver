#!/usr/bin/env python3
"""Track 3 — Gate 3H: Fullerene & Hexagonal-Sea Stress Test of Law `3C-L1`
(`Innermost 1-Cycle Tait-Polytope Fusion [R5a]: k -> k - 1`)!

Tests via exact `C1 + C2` CaDiCaL (`zero` depth truncation!) across `k >= 2` multi-cycle pairs
`(M, br, M*)` (`e_0 not in M*`) on flat `6`-regular fullerene / Goldberg spheres (`0` deg->=7 vertices,
`12` isolated degree-5 pentagons embedded in hexagonal sea):
  1. `C60_Dual = Goldberg(1, 1)` (V=32, F*=60)
  2. `Goldberg(2, 0)` (V=42, F*=80)
  3. `Goldberg(2, 1)` (V=72, F*=140, chiral)
  4. `Goldberg(3, 0)` (V=92, F*=180)
"""
from __future__ import annotations
import os
import sys
import time

REPO_ROOT = "/Users/kylemathewson/GraphColourDeductiveSolver"
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/moonshot1_heawood_f3"))
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/ueno_jordan_tether"))
sys.path.insert(0, "/Users/kylemathewson/.gemini/antigravity/brain/e9223762-c2b1-4ef7-ab6b-431eca7b9669/scratch")
sys.path.insert(0, os.path.join(REPO_ROOT, "NewIdeas/track3_jordan_moonshot"))

import ueno_core as uc
import gate3c_nonham_m5c4_polytope_fusion as g3c


def main():
    t_all = time.perf_counter()
    print("==========================================================================================", flush=True)
    print("TRACK 3 — GATE 3H: FULLERENE & GOLDBERG HEXAGONAL-SEA STRESS TEST OF LAW `3C-L1` (`[R5a]`)", flush=True)
    print("==========================================================================================", flush=True)

    targets = [
        ("C60_Dual_G11", uc.build_goldberg(1, 1), 61, 1000),
        ("Goldberg_2_0", uc.build_goldberg(2, 0), 62, 1000),
        ("Goldberg_2_1", uc.build_goldberg(2, 1), 63, 1000),
        ("Goldberg_3_0", uc.build_goldberg(3, 0), 64, 1000),
        ("Goldberg_3_1", uc.build_goldberg(3, 1), 65, 600),
        ("Goldberg_4_0", uc.build_goldberg(4, 0), 66, 400),
    ]

    for name, T, sd, mp in targets:
        T["name"] = name
        g3c.run_large_i6c_sat_audit(T, seed=sd, max_pairs=mp)

    print(f"\n[Gate 3H completed cleanly in {time.perf_counter()-t_all:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
