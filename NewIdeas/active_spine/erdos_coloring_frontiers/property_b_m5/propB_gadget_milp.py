#!/usr/bin/env python3
"""
Exact Core-Coupling Gadget MILP for Property B!
Given a non-2-colorable r-uniform core hypergraph H_c with m_c edges,
and a disjoint gadget vertex set W of size w:
We choose:
  - E_coup: (n - r)-subsets of W (each costs m_c edges in H = (H_c x E_coup) U E_int)
  - E_int:  n-subsets of W (each costs 1 edge)
Necessary & sufficient condition for H to be non-2-colorable:
  Every subset R <= W (representing the Red vertices in W when H_c has a mono-Red edge)
  must either contain some f in E_coup (blocking mono-Red with H_c),
  OR contain some g in E_int (mono-Red in W),
  OR its complement W \ R must contain some g in E_int (mono-Blue in W)!
This is an EXACT Set-Cover MILP on 2^w rows!
"""
import itertools
import json
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import milp, LinearConstraint, Bounds


def solve_gadget(n, r, m_c, w, target_beat, time_limit=30.0):
    t0 = time.time()
    k = n - r
    coup_sets = list(itertools.combinations(range(w), k))
    int_sets = list(itertools.combinations(range(w), n))
    coup_masks = np.array([sum(1 << b for b in s) for s in coup_sets], dtype=np.uint32)
    int_masks = np.array([sum(1 << b for b in s) for s in int_sets], dtype=np.uint32)

    n_coup = len(coup_masks)
    n_int = len(int_masks)
    n_vars = n_coup + n_int
    N_R = 1 << w
    full = N_R - 1
    R = np.arange(N_R, dtype=np.uint32)

    # Note: R=0 (empty) has W\R = full (size w >= n), covered by ANY int edge!
    # R=full covered by ANY coup or int edge!
    # Let's include ALL 2^w subsets R for 100% rigor!
    rows = []
    cols = []
    for j, f in enumerate(coup_masks):
        idx = np.flatnonzero((R & f) == f)
        rows.append(idx)
        cols.append(np.full(len(idx), j, dtype=np.int32))
    for j, g in enumerate(int_masks):
        idx = np.flatnonzero(((R & g) == g) | (((full ^ R) & g) == g))
        rows.append(idx)
        cols.append(np.full(len(idx), n_coup + j, dtype=np.int32))

    rows = np.concatenate(rows)
    cols = np.concatenate(cols)
    data = np.ones(len(rows), dtype=np.float64)
    A = csr_matrix((data, (rows, cols)), shape=(N_R, n_vars))
    c = np.concatenate([np.full(n_coup, float(m_c)), np.ones(n_int)])

    t1 = time.time()
    res = milp(
        c=c,
        integrality=np.ones(n_vars),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, lb=1.0, ub=np.inf),
        options={"time_limit": time_limit, "disp": False}
    )
    t2 = time.time()
    if res.x is not None:
        chosen_c = [coup_sets[j] for j in range(n_coup) if res.x[j] > 0.5]
        chosen_i = [int_sets[j] for j in range(n_int) if res.x[n_coup + j] > 0.5]
        total = m_c * len(chosen_c) + len(chosen_i)
        # Independently verify ALL 2^w subsets R!
        covered = np.zeros(N_R, dtype=bool)
        for s in chosen_c:
            f = sum(1 << b for b in s)
            covered |= ((R & f) == f)
        for s in chosen_i:
            g = sum(1 << b for b in s)
            covered |= ((R & g) == g) | (((full ^ R) & g) == g)
        uncov = int(np.sum(~covered))
        tag = "OPT" if res.success else f"INC(s={res.status})"
        beat = " *** NEW WORLD RECORD! ***" if (uncov == 0 and total <= target_beat) else ""
        print(f"[n={n} r={r}(m_c={m_c}) w={w}] {tag}: total={total} ({len(chosen_c)}*{m_c} + {len(chosen_i)}), "
              f"uncov={uncov}, vars={n_vars}, prep={t1-t0:.2f}s, milp={t2-t1:.2f}s{beat}", flush=True)
        if uncov == 0 and total <= target_beat:
            out = f"NewIdeas/active_spine/erdos_coloring_frontiers/property_b_m5/GADGET_RECORD_n{n}_r{r}_w{w}_m{total}.json"
            with open(out, "w") as fp:
                json.dump({
                    "n": n, "r": r, "m_c": m_c, "w": w, "total": total,
                    "uncov": uncov, "E_coup": chosen_c, "E_int": chosen_i
                }, fp, indent=2)
            print(f"  SAVED -> {out}", flush=True)
        return total, uncov
    else:
        print(f"[n={n} r={r}(m_c={m_c}) w={w}] NO SOL ({res.message})", flush=True)
        return None, None


if __name__ == "__main__":
    print("=== CONTROL: n=4, r=2 (K3, m_c=3), known m(4)=23 ===")
    for w in [7, 8, 9]:
        solve_gadget(4, 2, 3, w, 23, time_limit=15.0)

    print("\n=== TARGET n=5 (BEAT 51!): Split 5 = 3 + 2 (F7, m_c=7) ===")
    for w in [8, 9, 10, 11]:
        solve_gadget(5, 3, 7, w, 50, time_limit=25.0)

    print("\n=== TARGET n=5 (BEAT 51!): Split 5 = 2 + 3 (K3, m_c=3) ===")
    for w in [8, 9, 10, 11]:
        solve_gadget(5, 2, 3, w, 50, time_limit=25.0)

    print("\n=== TARGET n=6 (BEAT 147!): Split 6 = 3 + 3 (F7, m_c=7) ===")
    for w in [10, 11, 12]:
        solve_gadget(6, 3, 7, w, 146, time_limit=30.0)

    print("\n=== TARGET n=6 (BEAT 147!): Split 6 = 2 + 4 (K3, m_c=3) ===")
    for w in [10, 11, 12]:
        solve_gadget(6, 2, 3, w, 146, time_limit=30.0)
