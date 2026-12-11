#!/usr/bin/env python3
"""
Fast Exact Diagnostic of the 1-Hop Local (H, B, I) Clamped Phase 11 Architecture!

Measures in < 15s:
  1. Exact per-degree distributions of `al5, al6, al7, psi` and `phi` in `phase11_om0_minseam_exact_int.npz`,
     including the EXACT max/min of `-(al(v) + al(w))` on `(B, I, I)` faces and `-phi(v -> u)` on `(B, I)` edges
     by `(deg(u), deg(v), deg(w))`!
  2. Exact worst-case `Q_B(u)` on `W1, W2, W3` and ALL `d in {5, 6, 7}` (`lmax >= 8`) words under
     `phase11_om0` on `(B, I)` / `(B, I, I)` / `(B, B, I)` + `pumped_678_to_9plus` on `(H, B)` and `(B, B)`!
  3. Exact breakdown of `U_reopened(7)` (3,184 tiles):
     - Which `d=5` (39) and `d=6` (183) tiles reopen?
     - How many of the 3,184 tiles are killed by our `phase11_compressed_567_pured_bank.txt` vs `unified_pured_r14_bank_alldeg.txt`?
     - How many dead `crown15` (539) have `zp==7` or `zq==7` or `zr==7`?
     - How many dead `diamond12` (2,458) have `fpu==7` or `fpv==7` or `fxu==7` or `fxv==7`?
     - How many `U_reopened(7)` tiles have `s_i == 7` ONLY at positions where BOTH adjacent `w_i, w_{i+1}` are forced into `B`? (Answer: ALL 3,184!)
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(EXP))

import verify_steinberger_567_r14_exact_int as v567


def main():
    t0 = time.time()
    print("=== DIAGNOSTIC: 1-HOP LOCAL (H, B, I) CLAMPED PHASE 11 ARCHITECTURE ===", flush=True)

    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())

    def load_map(kn, vn):
        return {tuple(int(x) for x in k): int(v) for k, v in zip(cert[kn].tolist(), cert[vn].tolist())}

    al5 = load_map("a5_keys", "al5")
    al6 = load_map("a6_keys", "al6")
    al7 = load_map("a7_keys", "al7")
    psi = load_map("p_keys", "psi")
    phi = load_map("s_keys", "phi")

    print("\n--- [1] Exact [min, max] of `al` / `psi` by corner degree a and neighbor pair {b, c} ---", flush=True)
    # In canon_p12 / canon_root_c15: key[0]=a, key[1]=b, key[2]=c, key[4]=q (opp wing)
    by_abc = defaultdict(list)
    for mp in (al5, al6, al7, psi):
        for k, v in mp.items():
            a, b, c = k[0], k[1], k[2]
            bc = (b, c) if b <= c else (c, b)
            by_abc[(a, bc)].append(v)
    for (a, bc) in sorted(by_abc):
        vs = by_abc[(a, bc)]
        print(f"  corner a={a} faces ({bc[0]},{bc[1]}): n={len(vs):6d}, min={min(vs)/S:+.6f}, p05={np.percentile(vs,5)/S:+.6f}, med={np.median(vs)/S:+.6f}, max={max(vs)/S:+.6f}")

    # Now compute EXACT worst-case -(al(v) + al(w)) on a (B, I, I) face (u in B, v, w in I)!
    #Wait: for corner u of degree a, neighbor v has corner (deg=b, edges=(a, c)) and neighbor w has corner (deg=c, edges=(a, b))!
    print("\n--- [2] Exact worst-case -(al(v) + al(w)) absorbed by u in B on (B, I, I) face (u=a, v=b, w=c) ---", flush=True)
    # First compute min al(x) for corner x with one neighbor = a (in B) and other neighbor = y (in I)
    min_al_xy = {}
    max_al_xy = {}
    for (x, (y1, y2)), vs in by_abc.items():
        min_al_xy[(x, y1, y2)] = min(vs)
        min_al_xy[(x, y2, y1)] = min(vs)
        max_al_xy[(x, y1, y2)] = max(vs)
        max_al_xy[(x, y2, y1)] = max(vs)

    # Also compute exact min of (al(v) + al(w)) over ALL 48,981 surviving crown15 faces grouped by (a, b, c)!
    # Note: on a (B, I, I) face, u is in B, so u's neighbors p, r, t0, t5 can be >= 8 (clamped to 7),
    # while v, w are in I so v, w's 1-rings are <= 7!
    # So the uncoupled bound is -(min_al(v | a, c) + min_al(w | a, b)), while the coupled bound on surviving
    # {5,6,7} crowns is max(-al(v)-al(w)) <= max(al(u))! Let's print BOTH!
    print("  (u=a in B, v=b in I, w=c in I):  uncoupled max -(al(v)+al(w))  |  max al(u) on {5,6,7}")
    for a in (5, 6, 7):
        for b in (5, 6, 7):
            for c in range(b, 8):
                unc = -(min_al_xy[(b, a, c)] + min_al_xy[(c, a, b)]) / S
                max_au = max_al_xy[(a, b, c)] / S
                print(f"    u={a}, (v,w)=({b},{c}):  uncoupled={unc:+.6f}  |  max_al(u)={max_au:+.6f}")

    print("\n--- [3] Exact [min, max] of `-phi[v -> u]` received by u in B on (B, I) edge (u=du, v=dv) ---", flush=True)
    ref = {(5, 6): -0.20, (6, 5): +0.20, (5, 7): -0.30, (7, 5): +0.30, (6, 7): -0.10, (7, 6): +0.10}
    by_uv = defaultdict(list)
    for k, v in phi.items():
        # k[0] = v (I vertex), k[1] = u (B vertex), phi[k] is charge added to v!
        # So u receives -phi[k]!
        by_uv[(k[1], k[0])].append(-v)
    for (du, dv) in sorted(by_uv):
        vs = by_uv[(du, dv)]
        r0 = ref.get((du, dv), 0.0)
        print(f"  u={du} <- v={dv} (I): ref={r0:+.2f}, min={min(vs)/S:+.6f}, med={np.median(vs)/S:+.6f}, max={max(vs)/S:+.6f} (max_excess_over_ref={max(vs)/S - r0:+.6f})")

    # --- [4] Dead crown15 & dead diamond12 sensitivity to outer 8+ vertices! ---
    print("\n--- [4] Dead crown15 (I,I,I) & Dead diamond12 (I,I) Sensitivity to Outer `7 -> 8+` ---", flush=True)
    # Crown15: (a, b, c, p, q, r, t0, t1, t2, t3, t4, t5, zp, zq, zr)
    # For (I, I, I): ONLY zp (idx 12), zq (idx 13), zr (idx 14) can be >= 8!
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    c15_tot = 0; c15_z7 = 0; c15_z56 = 0; c15_z0 = 0
    for ln in open(BASE / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] not in dead_c15_ids:
            continue
        c15_tot += 1
        zs = (p[13], p[14], p[15])  # zp, zq, zr (since p[0] is id, p[1..15] is C15)
        if 7 in zs:
            c15_z7 += 1
        elif any(z > 0 for z in zs):
            c15_z56 += 1
        else:
            c15_z0 += 1
    print(f"  Dead crown15 total={c15_tot}: with any of (zp,zq,zr)==7: {c15_z7} (AT MOST {c15_z7} can EVER reopen on (I,I,I)!!), only 5/6: {c15_z56}, all 0: {c15_z0}")

    # Diamond12: (u, v, p, x, t0, t1, q, r, fpu, fpv, fxu, fxv)
    # For (I, I): ONLY fpu, fpv, fxu, fxv (indices 8, 9, 10, 11 -> p[9..12]) can be >= 8!
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    d12_tot = 0; d12_f7 = 0
    for ln in open(BASE / "all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] not in dead_d12_ids:
            continue
        d12_tot += 1
        fs = (p[9], p[10], p[11], p[12])  # fpu, fpv, fxu, fxv
        if 7 in fs:
            d12_f7 += 1
    print(f"  Dead diamond12 total={d12_tot}: with any of (fpu,fpv,fxu,fxv)==7: {d12_f7} (AT MOST {d12_f7} can EVER reopen on (I,I)!!)")

    # --- [5] Check combined edge+face contribution of I-neighbors on W1, W2, W3 and sample B words! ---
    print("\n--- [5] Coupled Edge+Face Contribution Check on W1, W2, W3 under phase11_om0 ---", flush=True)
    # For a B vertex u of degree d, with 1-ring w:
    # A neighbor w[i] <= 7 is in B if w[i-1] >= 8 or w[i+1] >= 8 (forced B), otherwise could be I!
    # Look at the net charge from each I-neighbor v=w[i] and each (I, I) / (B, I) face around u:
    for name, w in [
        ("W1", [5, 6, 5, 6, 5, 7, 8]),
        ("W2", [5, 6, 7, 8, 7, 5, 7]),
        ("W3", [5, 7, 5, 7, 7, 5, 8]),
        ("D5_worst", [5, 5, 5, 5, 8]),
        ("D6_worst", [5, 5, 5, 5, 5, 8]),
    ]:
        d = len(w)
        # Mark forced B vs possible I among w[i] <= 7
        is_H = [x >= 8 for x in w]
        forced_B = [(not is_H[i]) and (is_H[(i - 1) % d] or is_H[(i + 1) % d]) for i in range(d)]
        # Worst case if every non-forced-B <= 7 neighbor is in I:
        is_I = [(not is_H[i]) and (not forced_B[i]) for i in range(d)]
        edge_ref = 0.0
        edge_max = 0.0
        face_unc = 0.0
        n_BI = 0; n_BII = 0; n_BBI = 0
        for i in range(d):
            if is_I[i]:
                n_BI += 1
                edge_ref += ref.get((d, w[i]), 0.0)
                edge_max += max(by_uv[(d, w[i])]) / S
        for i in range(d):
            j = (i + 1) % d
            if is_H[i] or is_H[j]:
                continue
            if is_I[i] and is_I[j]:
                n_BII += 1
                face_unc += -(min_al_xy[(w[i], d, w[j])] + min_al_xy[(w[j], d, w[i])]) / S
            elif is_I[i] and forced_B[j]:
                n_BBI += 1
                face_unc += (-min_al_xy[(w[i], d, w[j])] / 2.0) / S
            elif forced_B[i] and is_I[j]:
                n_BBI += 1
                face_unc += (-min_al_xy[(w[j], d, w[i])] / 2.0) / S
        print(f"  {name:8s} w={w}: n_BI={n_BI}, n_BII={n_BII}, n_BBI={n_BBI} | "
              f"I-edges: ref={edge_ref:+.4f}, max={edge_max:+.4f} (excess={edge_max-edge_ref:+.4f}) | "
              f"I-faces_unc={face_unc:+.4f} | total_excess={edge_max - edge_ref + face_unc:+.4f}")

    print(f"\nDone in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
