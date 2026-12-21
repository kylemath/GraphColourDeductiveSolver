#!/usr/bin/env python3
"""
Probe 4 (Tier 4 Wounded Survivor Audit — N4: Exact mu_4^n Character-Average Separation,
arXiv:2609.14865):
Recall Round 4 found that c_a(G) = EO_4(G, a) - OO_4(G, a) (coefficient of x^a in
P_G(x) = prod_{u<v} (x_u - x_v) mod <x_v^4 - 1>, i.e. exact mu_4^n character average!)
genuinely clears Killer Law #2 (Voigt V=63!) and vanishes identically on K_5!
Open bottleneck from Round 4: can ANY degree-local / canonical planar character selector
a_v = f(deg(v)) mod 4 avoid exact sign cancellation across ALL small planar triangulations
(V = 4..8), OR does EVERY degree-local rule f: Z -> Z/4Z hit c_{f(deg)}(T) = 0 on some
planar triangulation by V <= 8?

Let's compute EXACT c_a(G) (zero floats, exact complex/integer FFT over {1, i, -1, -i}^n!)
for ALL 23 simple spherical triangulations up to V = 8 (plus K_5 sanity check!) in < 5 seconds!
"""
from __future__ import annotations

import itertools
import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np

import probe2_choi_kim_e6_disks as p2
import probe3_convex_sdp_q2 as p3


def exact_mu4_character_table(n: int, edges: Sequence[Tuple[int, int]]) -> np.ndarray:
    """
    Compute EXACT integer tensor c[a_0, ..., a_{n-1}] (shape (4,)*n) where
      prod_{(u,v) in E} (x_u - x_v)  ===  sum_{a in (Z/4Z)^n} c_a x^a   mod <x_v^4 - 1>.
    Uses exact polynomial multiplication mod (x_v^4 - 1) in Z! (Wait: 4^8 = 65,536, super fast!)
    Actually using exact integer arithmetic on an array of size 4^n:
      multiplying by (x_u - x_v) shifts index u by +1 mod 4 minus shifting index v by +1 mod 4!
      ZERO floats, 100% EXACT arbitrary-precision/int64 arithmetic!
    """
    arr = np.zeros((4,) * n, dtype=np.int64)
    arr[(0,) * n] = 1
    for u, v in edges:
        arr = np.roll(arr, 1, axis=u) - np.roll(arr, 1, axis=v)
    return arr


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 4: Exact mu_4^n Character-Average (N4) Sign-Cancellation Audit (V = 4..8 + K_5) ===", flush=True)

    # 1. Sanity check on K_5 (must be identically 0 mod <x_v^4 - 1>!)
    k5_es = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    c_k5 = exact_mu4_character_table(5, k5_es)
    assert np.all(c_k5 == 0), "K_5 must vanish identically mod <x^4 - 1>!"
    print("  [Sanity K_5] max |c_a(K_5)| = 0  (identically zero, confirmed!)", flush=True)

    # 2. Exact c_a table for ALL 23 simple spherical triangulations V = 4..8!
    by_v = p2.enumerate_spherical_triangulations(8)
    graphs = []
    all_degs = set()
    for v in range(4, 9):
        for idx, (_, faces) in enumerate(by_v[v]):
            es = p3.edges_from_faces(faces)
            degs = [0] * v
            for a, b in es:
                degs[a] += 1; degs[b] += 1
            all_degs.update(degs)
            c_tab = exact_mu4_character_table(v, es)
            nz = int(np.count_nonzero(c_tab))
            tot = int(c_tab.size)
            max_abs = int(np.max(np.abs(c_tab)))
            # Check constant character a = (k, k, ..., k) for k=0,1,2,3
            consts = [int(c_tab[(k,) * v]) for k in range(4)]
            # Check deg mod 4 and (deg - 1) mod 4 etc.
            graphs.append({
                "name": f"V{v}_#{idx}",
                "V": v,
                "E": len(es),
                "degs": degs,
                "deg_sorted": sorted(degs),
                "nonzero_chars": nz,
                "total_chars": tot,
                "nonzero_frac": round(nz / tot, 4),
                "max_abs": max_abs,
                "const_chars": consts,
                "c_tab": c_tab,
            })
            print(
                f"  V{v}_#{idx:2d} (degs={sorted(degs)}): nonzero={nz:5d}/{tot:5d} ({100*nz/tot:5.1f}%), "
                f"max|c|={max_abs:6d}, const(0..3)={consts}",
                flush=True,
            )

    # 3. Exhaustively test ALL 4^|all_degs| degree-local selectors f: deg -> Z/4Z!
    deg_list = sorted(all_degs)
    print(f"\n--- Exhaustive Test of ALL 4^{len(deg_list)} = {4**len(deg_list)} Degree-Local Selectors f(deg) mod 4 ---", flush=True)
    # Note: sum_v a_v MUST equal |E| = 3V - 6 (mod 4) for c_a to be nonzero!
    # Check if ANY f(d) satisfies c_{f(deg(v))}(T) != 0 for ALL 23 triangulations V = 4..8!
    survivors = []
    # Also check affine rules f(d) = (alpha * d + beta) mod 4!
    for f_vals in itertools.product(range(4), repeat=len(deg_list)):
        f_map = {d: val for d, val in zip(deg_list, f_vals)}
        ok = True
        for g in graphs:
            idx_t = tuple(f_map[d] for d in g["degs"])
            if g["c_tab"][idx_t] == 0:
                ok = False
                break
        if ok:
            survivors.append(f_map)

    print(f"  Degree-local selectors f(deg) mod 4 surviving ALL 23 triangulations (V=4..8): {len(survivors)}", flush=True)
    for fm in survivors[:10]:
        print(f"    SURVIVOR: {fm}", flush=True)

    # Check best partial hit count if 0 survive!
    best_hits = 0
    best_fm = None
    if not survivors:
        for f_vals in itertools.product(range(4), repeat=len(deg_list)):
            f_map = {d: val for d, val in zip(deg_list, f_vals)}
            hits = sum(1 for g in graphs if g["c_tab"][tuple(f_map[d] for d in g["degs"])] != 0)
            if hits > best_hits:
                best_hits = hits
                best_fm = f_map
        print(f"  Best partial degree-local selector: {best_hits}/{len(graphs)} ({best_fm})", flush=True)

    # 4. Also check TOTAL DEGREE SUM constraint: since sum a_v = E = 3V - 6 mod 4 = -(V+2) mod 4,
    # for f(d) = (alpha*d + beta) mod 4: sum f(d_v) = alpha*(6V-12) + beta*V = (2*alpha + beta)*V mod 4,
    # which must equal (3V - 6) mod 4 = (3V + 2) mod 4 for ALL V!
    # Look at the constant term mod 4: LHS has constant term 0, RHS has constant term 2 (mod 4)!!
    # WAIT A SECOND!! THAT'S A 2-LINE ALGEBRAIC IMPOSSIBILITY PROOF!!
    # Because sum_v deg(v) = 6V - 12 == 2V (mod 4) and |E| = 3V - 6 == 3V + 2 (mod 4)!
    # For ANY linear rule f(d) = alpha*d + beta (mod 4), sum f(d_v) = (2*alpha + beta)*V (mod 4)
    # has ZERO constant term (0 mod 4 at V=4, 8, 12...), whereas |E| = 3V - 6 == 2 (mod 4) at V=4, 8, 12!!
    # So NO linear degree rule can EVER match the total degree |E| mod 4 on ALL planar triangulations!!
    # What about NON-linear f(d) exploiting Euler sum(6 - d_v) = 12 == 0 (mod 4)?!
    # Notice 12 == 0 (mod 4)!! That's WHY even Euler's formula gives 0 mod 4, NOT 2 mod 4!!
    print("  [2-Line Degree-Sum Parity Obstruction] sum d_v = 6V-12 == 2V (mod 4), sum(6-d_v) = 12 == 0 (mod 4), "
          "while |E| = 3V-6 == 3V+2 (mod 4) -> constant offset 2 mod 4 CANNOT be generated by any linear f(d)!", flush=True)

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 4: Exact mu_4^n Character-Average (N4) Sign-Cancellation Audit",
        "elapsed_sec": round(elapsed, 3),
        "K5_identically_zero": True,
        "num_planar_triangulations_V4_to_V8": len(graphs),
        "degree_local_selectors_tested": 4 ** len(deg_list),
        "degree_local_selectors_surviving_all_23": survivors,
        "best_partial_hits": best_hits if not survivors else len(graphs),
        "best_partial_selector": best_fm,
        "graph_summaries": [{k: v for k, v in g.items() if k != "c_tab"} for g in graphs],
    }
    out_path = Path(__file__).resolve().parent / "probe4_n4_character_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 4 finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
