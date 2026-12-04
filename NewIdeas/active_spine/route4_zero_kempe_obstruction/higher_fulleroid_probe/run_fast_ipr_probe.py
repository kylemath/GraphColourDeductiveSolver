#!/usr/bin/env python3
"""
Fast C++ + SciPy HiGHS Driver for r <= 15 Hexagonal & IPR Fullerene Cones,
PLUS Exact Ghost-Support Inspector!
"""

import os
import subprocess
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack

import probe_ipr_fullerene_dichotomy as p

HERE = os.path.dirname(os.path.abspath(__file__))
CPP_SRC = os.path.join(HERE, "fast_zk_cone_probe.cpp")
CPP_BIN = os.path.join(HERE, "fast_zk_cone_probe_bin")


def ensure_compiled():
    if not os.path.exists(CPP_BIN) or os.path.getmtime(CPP_SRC) > os.path.getmtime(CPP_BIN):
        subprocess.run(["clang++", "-O3", "-std=c++17", CPP_SRC, "-o", CPP_BIN], check=True)


def solve_fast(patch, inspect_ghost=True):
    t0 = time.perf_counter()
    gamma = patch.ring_automorphisms()
    with tempfile.TemporaryDirectory() as td:
        spec_f = os.path.join(td, "spec.txt")
        dat_f = os.path.join(td, "out.dat")
        with open(spec_f, "w") as f:
            f.write(f"{patch.r} {patch.m} {len(gamma)}\n")
            for u in range(patch.m):
                ia = patch.int_adj[u]
                ra = patch.int_ring_adj[u]
                f.write(f"{len(ia)} " + " ".join(map(str, ia)) + f" {len(ra)} " + " ".join(map(str, ra)) + "\n")
            for perm in gamma:
                f.write(" ".join(map(str, perm)) + "\n")
        subprocess.run([CPP_BIN, spec_f, dat_f], check=True)
        t_cpp = time.perf_counter() - t0

        with open(dat_f, "rb") as f:
            hdr = np.frombuffer(f.read(12), dtype=np.int32)
            n_orbs, n_nc, n_nc_orbs = map(int, hdr)
            is_ext = np.frombuffer(f.read(n_orbs), dtype=np.uint8).astype(bool)
            labeled_sizes = np.frombuffer(f.read(n_orbs * 8), dtype=np.int64)
            reps = np.frombuffer(f.read(n_orbs * patch.r), dtype=np.uint8).reshape(n_orbs, patch.r)
            nnz = int(np.frombuffer(f.read(8), dtype=np.int64)[0])
            indptr = np.frombuffer(f.read((n_nc_orbs + 1) * 8), dtype=np.int64)
            indices = np.frombuffer(f.read(nnz * 4), dtype=np.int32)
            data = np.frombuffer(f.read(nnz * 4), dtype=np.int32)

    M = csc_matrix((data.astype(np.float64), indices, indptr), shape=(n_orbs, n_nc_orbs))
    ext_idx = np.flatnonzero(is_ext)
    bad_idx = np.flatnonzero(~is_ext)

    # Dual Ghost LP
    M_ext = M[ext_idx, :]
    M_bad = M[bad_idx, :]
    norm_row = csc_matrix(np.asarray(M_bad.sum(axis=0)).reshape(1, -1))
    A_eq_dual = vstack([M_ext, norm_row], format="csc")
    b_eq_dual = np.zeros(len(ext_idx) + 1, dtype=np.float64)
    b_eq_dual[-1] = 1.0
    res_dual = linprog(
        c=np.zeros(n_nc_orbs, dtype=np.float64),
        A_ub=-M_bad,
        b_ub=np.zeros(len(bad_idx), dtype=np.float64),
        A_eq=A_eq_dual,
        b_eq=b_eq_dual,
        bounds=(None, None),
        method="highs-ipm",
    )
    has_ghost = bool(res_dual.success)

    # Primal Farkas cross-check (if small or ghost failed)
    if not has_ghost or n_orbs <= 5000:
        bounds_primal = [(None, None) if is_ext[i] else (1.0, None) for i in range(n_orbs)]
        c_primal = np.where(is_ext, 0.0, 1.0)
        res_primal = linprog(
            c=c_primal,
            A_eq=M.T.tocsc(),
            b_eq=np.zeros(n_nc_orbs, dtype=np.float64),
            bounds=bounds_primal,
            method="highs-ipm",
        )
        assert has_ghost != bool(res_primal.success), "Strong duality mismatch!"

    dt = time.perf_counter() - t0
    s4_total = (3**patch.r + 15) // 24 if patch.r % 2 == 0 else (3**patch.r - 3) // 24
    has_2col_ext = any(int(reps[i].max()) == 1 and is_ext[i] for i in range(n_orbs))
    ext_labeled = int(labeled_sizes[is_ext].sum())
    s4_ext = (ext_labeled + (12 if has_2col_ext else 0)) // 24
    verdict = "GHOST-OBSTRUCTED" if has_ghost else "ZERO-KEMPE D-REDUCIBLE!!"
    print(
        f"{patch.name:<18} | r={patch.r:>2} m={patch.m:>2} |Aut|={len(gamma):>2} | "
        f"S0/S4={s4_ext:>6}/{s4_total:<6} ({100.0*s4_ext/s4_total:5.1f}%) | "
        f"LP=({n_orbs:>5}x{n_nc_orbs:<5} nnz={nnz}) | {verdict} (cpp={t_cpp:.2f}s tot={dt:.2f}s)",
        flush=True,
    )

    if has_ghost and inspect_ghost:
        g_vals = M @ res_dual.x
        top_bad = sorted([(g_vals[i], i) for i in bad_idx if g_vals[i] > 1e-7], reverse=True)
        print(f"    -> Ghost active on {len(top_bad)}/{len(bad_idx)} bad Gamma-orbits; top 3 witnesses:", flush=True)
        for gv, idx in top_bad[:3]:
            rep_str = "".join(map(str, reps[idx]))
            n_col = int(reps[idx].max()) + 1
            print(f"       g={gv:.5f} ({n_col}-col, size={labeled_sizes[idx]}): {rep_str}", flush=True)
    return has_ghost


def main():
    ensure_compiled()
    patches = [
        p.build_hex_patch("[6^1] W_6", [(0, 0)]),
        p.build_hex_patch("[6^4] rhomb", [(0, 0), (1, 0), (0, 1), (1, 1)]),
        p.build_hex_patch("[6;6^6] 2-ball", [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]),
        p.build_ipr_cone_patch("[5;6^5] cone1", [(0, 0, 0)] + [(s, 1, 0) for s in range(5)]),
        p.build_ipr_cone_patch("[5;6^5+6^2]", [(0, 0, 0)] + [(s, 1, 0) for s in range(5)] + [(0, 1, 1), (1, 1, 1)]),
        p.build_ipr_cone_patch("[5;6^5+6^3]", [(0, 0, 0)] + [(s, 1, 0) for s in range(5)] + [(0, 1, 1), (1, 1, 1), (2, 1, 1)]),
        p.build_ipr_cone_patch("[5;6^5+6^4]", [(0, 0, 0)] + [(s, 1, 0) for s in range(5)] + [(s, 1, 1) for s in range(4)]),
        p.build_ipr_cone_patch("[5;6^5;6^5]", [(0, 0, 0)] + [(s, 1, 0) for s in range(5)] + [(s, 1, 1) for s in range(5)]),
        p.build_ipr_cone_patch("[5;6^5;6^10] cone2", [(s, a, b) for s in range(5) for a in range(3) for b in range(3) if a + b <= 2]),
        p.build_hex_patch("[6^9] 3x3", [(x, y) for x in range(3) for y in range(3)]),
    ]
    for pt in patches:
        solve_fast(pt, inspect_ghost=True)


if __name__ == "__main__":
    main()
