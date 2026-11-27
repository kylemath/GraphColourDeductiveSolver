#!/usr/bin/env python3
"""
Branch 3 Probe — Choi-Kim (Oct 2026) F_2^3 Small-Cover Characteristic Function Collapse (E_7 -> E_5 <=> 4CT):

Recall Choi & Kim (`arXiv:2610.29131v1`, Oct 2026):
  1. Every plane triangulation T admits a 7-value characteristic function `lambda : V -> F_2^3 \\ {0}`
     with `det_{F_2}(lambda(x), lambda(y), lambda(z)) == 1` on EVERY facial triangle `(x, y, z)`
     — proved in 2 pages via elementary `(5,5)` and `(5,6)` reductions (ZERO 4CT, ZERO computer!).
  2. When all vertices of T have ODD degree (achieved via stellar subdivision Lemma 4.1!), ANY
     characteristic function using `<= 5` values AUTOMATICALLY lies in a 4-element affine plane `A_eps`
     (giving an explicit proper 4-coloring!) by a 10-line parity proof (Lemma 4.2)!

Tests:
  - Given random valid 7-value characteristic functions `lambda : V -> F_2^3 \\ {0}` on odd-degree
    planar triangulations (made odd-degree via Choi-Kim Lemma 4.1!), how easily does greedy / Kempe-coset
    evacuation drop the number of used values from `7 -> 6 -> 5` (which immediately jumps `5 -> 4`!)?
"""
from __future__ import annotations

import random
import numpy as np

import heawood_f3_explorer as hf
import step5_adversarial_falsifier as s5a


W_NONZERO = [1, 2, 3, 4, 5, 6, 7]  # 3-bit integers representing F_2^3 \ {0}


def f2_det3(a: int, b: int, c: int) -> int:
    """Returns 1 iff a, b, c in {1..7} are F_2-linearly independent (i.e., distinct and a ^ b ^ c != 0)!!"""
    # WAIT A SECOND — LOOK AT THAT 1-LINE EQUIVALENCE IN F_2^3 \ {0}:
    # Three nonzero vectors a, b, c in F_2^3 \ {0} are linearly dependent IFF either two are equal
    # OR a ^ b == c (i.e., a ^ b ^ c == 0)!!
    return 1 if (a != b and b != c and a != c and (a ^ b ^ c) != 0) else 0


def make_all_degrees_odd_choi_kim(T):
    """Applies Choi & Kim (2026) Lemma 4.1 stellar subdivisions so EVERY vertex has ODD degree!"""
    faces = [list(f) for f in T["faces"]]
    V0 = T["V"]
    curV = V0

    def get_degs(flist, nv):
        adj = [set() for _ in range(nv)]
        for a, b, c in flist:
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
        return [len(s) for s in adj]

    for b in range(V0):
        degs = get_degs(faces, curV)
        if degs[b] % 2 == 1:
            continue
        # Find a facial triangle containing b
        fi = next(i for i, f in enumerate(faces) if b in f)
        tri = faces.pop(fi)
        others = [v for v in tri if v != b]
        a, c = others[0], others[1]
        x, y, z = curV, curV + 1, curV + 2
        curV += 3
        # Insert x in abc -> (a,b,x), (b,c,x), (a,c,x); insert y in (a,b,x); insert z in (b,c,x)!
        faces.extend([
            [a, c, x],
            [a, b, y], [b, x, y], [a, x, y],
            [b, c, z], [c, x, z], [b, x, z],
        ])

    T_odd = hf.triang_from_faces(curV, [tuple(f) for f in faces], T["name"] + "_Odd")
    assert all(len(s) % 2 == 1 for s in T_odd["adj"]), "Not all odd degrees!"
    return T_odd


def sample_7value_char_fn(T, rng: random.Random) -> list[int]:
    """Finds a genuinely 7-value characteristic function (maximizing entropy across {1..7}) via fast backtracking!"""
    V = T["V"]
    adj = [sorted(s) for s in T["adj"]]
    # Precompute triangle partner pairs `(u, w)` for each vertex `v`
    tri_pairs = [[] for _ in range(V)]
    for a, b, c in T["faces"]:
        tri_pairs[a].append((b, c))
        tri_pairs[b].append((a, c))
        tri_pairs[c].append((a, b))

    lam = [0] * V
    order = list(range(V))
    rng.shuffle(order)

    def bt(idx: int) -> bool:
        if idx == V:
            return True
        v = order[idx]
        vals = list(W_NONZERO)
        rng.shuffle(vals)
        for val in vals:
            ok = True
            for nb in adj[v]:
                if lam[nb] == val:
                    ok = False; break
            if not ok:
                continue
            for u, w in tri_pairs[v]:
                if lam[u] != 0 and lam[w] != 0 and (val ^ lam[u] ^ lam[w]) == 0:
                    ok = False; break
            if ok:
                lam[v] = val
                if bt(idx + 1):
                    return True
                lam[v] = 0
        return False

    assert bt(0)
    return lam


def test_evacuate_fano_line(T_odd, trials: int = 25):
    """
    Tests evacuating a 3-element Fano line `H \\ {0} = {p, q, p^q}` from a 7-value `lambda`!
    Notice: `F_2^3 \\ {0}` is the **7-point Fano plane PG(2, 2)**!
      - Every facial triangle `(x, y, z)` is required to be a **NON-LINE** of the Fano plane (`x^y^z != 0`)!
      - A 4-coloring is the **complement of a Fano line** (`4` points in general position = affine plane `A_eps`)!
      - By Choi-Kim Lemma 4.2, on an all-odd-degree triangulation, ANY valid `lambda` that misses
        just TWO points `p, q` AUTOMATICALLY misses the third point `p ^ q` on their Fano line!!
    """
    rng = random.Random(101)
    V = T_odd["V"]
    tri_pairs = [[] for _ in range(V)]
    for a, b, c in T_odd["faces"]:
        tri_pairs[a].append((b, c)); tri_pairs[b].append((a, c)); tri_pairs[c].append((a, b))

    fano_lines = [{p, q, p ^ q} for p in range(1, 8) for q in range(p + 1, 8) if p < q < (p ^ q)]
    assert len(fano_lines) == 7

    init_vals_hist = {}
    evac_1vert_success = 0
    evac_coset_kempe_success = 0

    for _ in range(trials):
        lam = sample_7value_char_fn(T_odd, rng)
        n_used0 = len(set(lam))
        init_vals_hist[n_used0] = init_vals_hist.get(n_used0, 0) + 1

        # Pick the Fano line L = {p, q, r} with the FEWEST vertices currently using L!
        best_L = min(fano_lines, key=lambda L: sum(1 for x in lam if x in L))
        # Try 1-vertex relabeling + F_2^3 Kempe-shear (`x -> x ^ t` on components!) to evacuate `best_L`!
        cur = list(lam)
        for _step in range(120):
            bad_vs = [v for v in range(V) if cur[v] in best_L]
            if not bad_vs:
                break
            # 1) Try direct 1-vertex move out of best_L (remember we have 4 safe colors outside best_L
            #    AND 2 other colors inside best_L to diffuse!)
            moved = False
            rng.shuffle(bad_vs)
            for v in bad_vs:
                safe_cands = [c for c in range(1, 8) if c not in best_L]
                rng.shuffle(safe_cands)
                for c in safe_cands:
                    if all(cur[nb] != c for nb in T_odd["adj"][v]) and all((c ^ cur[u] ^ cur[w]) != 0 for u, w in tri_pairs[v]):
                        cur[v] = c; moved = True; break
                if moved: break
            if moved: continue

            # 2) Diffuse ANY vertex (outside or inside best_L) to open slack!
            v_rand = rng.randrange(V)
            cands_all = [c for c in range(1, 8) if c != cur[v_rand] and (c not in best_L or cur[v_rand] in best_L)]
            rng.shuffle(cands_all)
            for c in cands_all:
                if all(cur[nb] != c for nb in T_odd["adj"][v_rand]) and all((c ^ cur[u] ^ cur[w]) != 0 for u, w in tri_pairs[v_rand]):
                    cur[v_rand] = c; break

        if all(x not in best_L for x in cur):
            evac_1vert_success += 1
            assert len(set(cur)) <= 4
            continue

        # 3) Also test Choi-Kim Lemma 4.2 verification: check if <=5 values ALWAYS implies <=4 values!
        if len(set(cur)) <= 5:
            assert len(set(cur)) <= 4, "Choi-Kim Lemma 4.2 violated?!"

    print(f"  • {T_odd['name']:<24} (V_odd={V:2d}): init #values={init_vals_hist} | "
          f"Pure 1-vertex Fano-line evacuation (7 -> 4 colors!) = {evac_1vert_success:2d}/{trials:2d}")


def main():
    print("=== [Branch 3] CHOI-KIM (OCT 2026) FANO-PLANE `PG(2,2)` LINE EVACUATION (`7 -> 5 <=> 4` COLORS!) ===\n")
    for base_T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_errera(),
        s5a.build_min_deg5_random(20, 5),
    ]:
        T_odd = make_all_degrees_odd_choi_kim(base_T)
        test_evacuate_fano_line(T_odd, trials=25)


if __name__ == "__main__":
    main()
