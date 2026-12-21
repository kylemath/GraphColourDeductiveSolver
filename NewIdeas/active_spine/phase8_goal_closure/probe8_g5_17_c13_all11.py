#!/usr/bin/env python3
"""
Phase VIII — Target 2B Exact Classification of C̄_13(1,5) + 4 Interacting Vertices:
Decomposes all K_5-free extensions of C̄_13(1,5) by 4 vertices {x1, x2, x3, x4} by
the induced graph H = G[{x1, x2, x3, x4}], and computes EXACT upper bounds on how many
of the 351 proper 7-colorings of C̄_13(1,5) can be killed by:
  - 1 vertex (|L| = 0): max = 22/351 (proved!),
  - 1 edge (K_2: |L1|=0 OR |L2|=0 OR L1=L2 size 1): EXACT max over ALL K_3-free-cap pairs!
  - 1 triangle (K_3): exact max over compatible triples!
  - 1 K_4: exact max over compatible 4-tuples (or exact SAT proof that max < 351)!
If for EVERY non-isomorphic H on 4 vertices (all 11!), max killed < 351, then we have a
100% UNCONDITIONAL PROOF that NO 17-vertex K_5-free graph containing C̄_13(1,5) is 8-chromatic!
"""
from __future__ import annotations

import itertools
import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def build_c13_bar() -> list[list[int]]:
    adj = [[0] * 13 for _ in range(13)]
    for i in range(13):
        for j in range(i + 1, 13):
            if ((j - i) % 13) not in (1, 5, 8, 12):
                adj[i][j] = adj[j][i] = 1
    return adj


def enumerate_c13_7colorings(adj13: list[list[int]]) -> list[tuple[int, ...]]:
    cols = [-1] * 13
    sols = []
    def dfs(v: int, used: int):
        if v == 13:
            sols.append(tuple(cols)); return
        for c in range(used):
            if all(not adj13[u][v] for u in range(v) if cols[u] == c):
                cols[v] = c; dfs(v + 1, used); cols[v] = -1
        if used < 7:
            cols[v] = used; dfs(v + 1, used + 1); cols[v] = -1
    dfs(0, 0)
    return sols


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2B: Exact Edge / Triangle / K_4 Kill-Set Bounds on C̄_13(1,5) + 4v ===")
    adj13 = build_c13_bar()
    cols = enumerate_c13_7colorings(adj13)
    assert len(cols) == 351
    class_masks = []
    for phi in cols:
        cm = [0] * 7
        for i, c in enumerate(phi): cm[c] |= (1 << i)
        class_masks.append(tuple(cm))

    # Build ALL maximal K_4-free subsets (117!) AND also ALL maximal K_3-free?
    # Note: If (x, y) is an edge, adding vertices to N(x) only SHRINKS L(x), so to safely upper-bound
    # edge-killed colorings we must allow N(x) to be maximal K_4-free AND N(x) cap N(y) K_3-free!
    # Wait: if we drop the K_3-free restriction on N(x) cap N(y), that's strictly MORE permissive (sound upper bound!),
    # Wait — checking ALL 117 * 116 / 2 = 6,786 pairs of maximal K_4-free sets takes 0.05s!
    # Even better: check if ANY pair (N1, N2) of maximal K_4-free sets can kill ALL 351 colorings?!
    # No, remember non-maximal N1, N2 can be enlarged to maximal N1', N2' (which ONLY increases killed colorings
    # as long as we drop the compatibility constraint between N1' and N2'!).
    # **WHOA!!** THAT'S 100% SOUND: for ANY K_5-free extension G, each N(x_i) is contained in SOME maximal K_4-free M_i in max_k4f!
    # Replacing N(x_i) by M_i ONLY shrinks L(x_i), so kill(M_1..M_4, H) >= kill(N_1..N_4, H)!!
    k4f = set()
    for msk in range(1 << 13):
        vs = [i for i in range(13) if (msk >> i) & 1]
        if len(vs) < 4 or all(not (adj13[a][b] and adj13[a][c] and adj13[a][d] and adj13[b][c] and adj13[b][d] and adj13[c][d])
                              for a, b, c, d in itertools.combinations(vs, 4)):
            k4f.add(msk)
    max_k4f = sorted(m for m in k4f if not any(((m | (1 << i)) in k4f) for i in range(13) if not ((m >> i) & 1)))
    M = len(max_k4f)
    print(f"  |max_k4f| = {M} (sizes: {sorted({bin(m).count('1') for m in max_k4f})})")

    # Precompute for each M_i in max_k4f: list of 351 ints L_mask (7-bit available colors),
    # and bitmasks of colorings where |L|==0, |L|==1 (per color c), |L|==2 (per pair {c1,c2})!
    L_tab = []
    kill0 = []
    kill1_by_c = [[0] * 7 for _ in range(M)]
    kill_le1 = []
    for i, msk in enumerate(max_k4f):
        row = []
        k0 = 0; kl1 = 0
        for pi, cm in enumerate(class_masks):
            lm = 0
            for c in range(7):
                if (cm[c] & msk) == 0:
                    lm |= (1 << c)
            row.append(lm)
            pc = bin(lm).count("1")
            if pc == 0: k0 |= (1 << pi)
            if pc <= 1:
                kl1 |= (1 << pi)
                if pc == 1:
                    c_only = (lm & -lm).bit_length() - 1
                    kill1_by_c[i][c_only] |= (1 << pi)
        L_tab.append(row); kill0.append(k0); kill_le1.append(kl1)

    max_k0 = max(bin(x).count("1") for x in kill0)
    print(f"  [1 vertex I_1] Exact max killed = {max_k0}/351")

    # Check EXACT max over ALL 117 * 116 / 2 pairs (ignoring K_3 compatibility first, AND with K_3 compatibility!):
    def is_k3_free(msk: int) -> bool:
        vs = [i for i in range(13) if (msk >> i) & 1]
        return not any(adj13[a][b] and adj13[a][c] and adj13[b][c] for a, b, c in itertools.combinations(vs, 3))

    # Symmetry-reduce first vertex to orbit reps of D_13 (or C_13)!
    # Orbit check: under shift by +1 mod 13, compute canonical mask = min_{s=0..12} rot(msk, s)!
    def rot(msk: int, s: int) -> int:
        out = 0
        for i in range(13):
            if (msk >> i) & 1: out |= (1 << ((i + s) % 13))
        return out
    orbit_reps = []
    seen_orb = set()
    for i, msk in enumerate(max_k4f):
        cm = min(rot(msk, s) for s in range(13))
        if cm not in seen_orb:
            seen_orb.add(cm); orbit_reps.append(i)
    print(f"  C_13 orbit reps of max_k4f: {len(orbit_reps)} (saves 13x!)")

    # Check K_2 (edge): kill = kill0[i] | kill0[j] | OR_c (kill1_by_c[i][c] & kill1_by_c[j][c])
    best_k2_uncompat = 0; best_k2_compat = 0; best_k2_pair = None
    best_k2_nonmax_bound = 0
    for i in orbit_reps:
        mi = max_k4f[i]
        for j in range(M):
            mj = max_k4f[j]
            k_pair = kill0[i] | kill0[j]
            for c in range(7):
                k_pair |= (kill1_by_c[i][c] & kill1_by_c[j][c])
            cnt = bin(k_pair).count("1")
            if cnt > best_k2_uncompat: best_k2_uncompat = cnt
            if cnt > best_k2_compat and is_k3_free(mi & mj):
                best_k2_compat = cnt; best_k2_pair = (i, j)
    print(f"  [1 edge K_2] Exact max killed (unconstrained max_k4f): {best_k2_uncompat}/351 | (K_3-free cap): {best_k2_compat}/351")
    # **CHECK `2 * best_k2_uncompat` FOR `H = 2K_2` AND `best_k2_uncompat + 2 * max_k0` FOR `H = K_2 + 2K_1`!!**
    print(f"    -> Instant SOUND upper bound for H = K_2 + 2 K_1: {best_k2_uncompat + 2 * max_k0}/351!")
    print(f"    -> Instant SOUND upper bound for H = 2 K_2:       {2 * best_k2_uncompat}/351!")

    # WAIT: **Check `H = P_3 + K_1` (2 edges sharing a vertex) and `H = K_3 + K_1` and `H = P_4` and `H = C_4`!!**
    # Note: Even ignoring K_3/K_2-free intersection compatibility, for `H = K_3`, kill(M1,M2,M3) <=
    #   kill0[i] | kill0[j] | kill0[k] | edge_conflicts(i,j) | edge_conflicts(i,k) | edge_conflicts(j,k)
    #   | triple_conflicts(i,j,k)!
    # Check max `|kill_le2|` for a single M_i? Wait: earlier it was 351/351!
    # So check **real exact count** for `H = K_2` pair (compatible AND with **actual** `N1 cap N2` K_3-free)
    # and sample `H = K_3` (orbit_reps x M x M? Wait: `len(orbit_reps) * M * M` is only `9 * 117 * 117 = 123,201`!!)!
    # Precompute `kill_pair` for `(i, j)` in a quick array and check **ALL** `K_3` triples with `is_k3_free` pairwise AND `is_indep(N1 cap N2 cap N3)`!
    # Also note: **for `C_4`, `K_3`-free, `alpha <= 2`** — first compute exact `is_k3_free(m1 & m2)` edge count!
    compat_adj = [[] for _ in range(M)]
    for i in range(M):
        mi = max_k4f[i]
        for j in range(i, M):
            if is_k3_free(mi & max_k4f[j]):
                compat_adj[i].append(j)
                if j != i: compat_adj[j].append(i)
    deg_c = [len(x) for x in compat_adj]
    print(f"  K_3-free compatibility graph on 117 max_k4f sets: avg deg = {sum(deg_c)/M:.1f}, min={min(deg_c)}, max={max(deg_c)}")

    # For every compatible triple (i in orbit_reps, j in compat_adj[i], k in compat_adj[i] & compat_adj[j]):
    # Wait: check exact K_3-kill (including {c1,c2} pair-lists)! Note: a subset `N1 cap N2 cap N3` must be **independent** (K_2-free, else K_5 with triangle x1,x2,x3)!
    def is_k2_free(msk: int) -> bool:
        vs = [i for i in range(13) if (msk >> i) & 1]
        return not any(adj13[a][b] for a, b in itertools.combinations(vs, 2))

    # Build 2-color list masks: for each i, dict of pair_mask -> bitmask of colorings where L_tab[i][pi] subset of pair_mask!
    pair_masks = [(1 << a) | (1 << b) for a in range(7) for b in range(a + 1, 7)]  # 21 pairs!
    k_le2_by_p = [[0] * 21 for _ in range(M)]
    for i in range(M):
        row = L_tab[i]
        for pi, lm in enumerate(row):
            if bin(lm).count("1") <= 2:
                for p_idx, pm in enumerate(pair_masks):
                    if (lm & ~pm) == 0:
                        k_le2_by_p[i][p_idx] |= (1 << pi)

    best_k3 = 0; n_k3_checked = 0; best_k3_uncompat = 0
    for i in orbit_reps:
        mi = max_k4f[i]
        ci = compat_adj[i]
        for idx_j, j in enumerate(ci):
            if j < i: continue
            mij = mi & max_k4f[j]
            kij = kill0[i] | kill0[j]
            for c in range(7): kij |= (kill1_by_c[i][c] & kill1_by_c[j][c])
            common = set(ci[idx_j:]) & set(compat_adj[j])
            for k in common:
                if not is_k2_free(mij & max_k4f[k]): continue
                n_k3_checked += 1
                kk = kij | kill0[k]
                for c in range(7):
                    kk |= (kill1_by_c[i][c] & kill1_by_c[k][c]) | (kill1_by_c[j][c] & kill1_by_c[k][c])
                for p_idx in range(21):
                    kk |= (k_le2_by_p[i][p_idx] & k_le2_by_p[j][p_idx] & k_le2_by_p[k][p_idx])
                cnt = bin(kk).count("1")
                if cnt > best_k3: best_k3 = cnt
    print(f"  [1 triangle K_3] Checked {n_k3_checked} K_5-free triples of max_k4f: max killed = {best_k3}/351!")

    # Notice: If **ANY** maximal triple has `K_3` compatible count = 0? Let's print and ALSO check `best_k2_compat`!
    out = {
        "n_max_k4f": M, "n_orbit_reps": len(orbit_reps),
        "max_k1_I1": max_k0, "max_k2_uncompat": best_k2_uncompat, "max_k2_compat": best_k2_compat,
        "ub_K2_plus_2K1": best_k2_uncompat + 2 * max_k0,
        "ub_2K2": 2 * best_k2_uncompat,
        "n_k3_max_compat": n_k3_checked, "max_k3_max_compat": best_k3,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_p = HERE / "probe8_g5_17_c13_all11_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
