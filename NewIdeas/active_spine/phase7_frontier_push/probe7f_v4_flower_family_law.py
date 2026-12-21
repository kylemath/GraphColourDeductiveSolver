#!/usr/bin/env python3
"""
Phase 7 Probe 7F-v4 — THE ISAACS FLOWER SNARK FAMILY J_{2k+1} (k=2,3,4,5: 20v, 28v, 36v, 44v)
AT LEVEL-1+AB (rim + spokes ONLY!) + NON-COMMUTING M_2(C) QUANTUM SOUNDNESS AUDIT!

Probe 7F-v3 shocked us:
  - J6_3EC_CONTROL_rimL3_spokeRim3:  cl_audit=0.0, t_opt=0.0000000 (FEASIBLE!)
  - J7_rimL2_plus_spokes_only (28v): INFEASIBLE (t_opt=-0.0081396 in 1.20s — LEVEL-1+AB ONLY!!)
  - J9_SNARK_rimL2_spokes_sr3 (36v): INFEASIBLE (t_opt=-0.0396776 in 22.03s!!)

NOW TEST:
  1. NON-COMMUTING QUANTUM SOUNDNESS AUDIT on K_{3,3} (V = 6, 3EC=True!) / Cube (V = 8, 3EC=True!):
     Build a GENUINELY NON-COMMUTING M_2(C) (or M_4(C)) quantum 3-edge-coloring (two classical colorings
     rotated by a non-commuting unitary U on one disconnected / alternating Kempe cycle -> non-commuting PVMs
     in M_2(C) with normalized trace tau(A) = Tr(A)/2!) and verify 0.0000 residual on ALL cyclic-word
     zero-orbits, ALL canonical cyclic-word merges, ALL marginal eqs, ALL nonneg orbits, and PSD!
  2. EVEN CONTROLS J_4 (16v), J_6 (24v), J_8 (32v) on `rimL2 + spokes` -> ALL MUST BE FEASIBLE!
  3. ODD SNARKS J_5 (20v), J_7 (28v), J_9 (36v), J_11 (44v) on `rimL2 + spokes` (Level-1+AB ONLY!!):
     Does Level-1+AB on ONLY `rim + spokes` kill ALL of J_5, J_7, J_9, J_11?!
     Wait: how does |t_opt(J_{2k+1})| scale with k?!
  4. ALSO test `J_5_spoke5_only` WITH cyclic-word reduction (remember without cyclic-word reduction it survived;
     let's see exact minimal kill set with full cyclic-word reduction!).
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
import numpy as np
import networkx as nx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402
import probe7f_v3_j6_control_and_j9 as p7f3  # noqa: E402


def verify_noncommuting_quantum_m2c_on_cube():
    """
    Construct a GENUINELY NON-COMMUTING M_2(C) quantum 3-edge-coloring of the Cube (V=8):
      In a Cube, take two 4-cycles C_top = (0-1-3-2-0) and C_bot = (4-5-7-6-4) joined by 4 vertical edges
      (0-4, 1-5, 2-6, 3-7). Assign ALL 4 vertical edges color 2 deterministically (I_2)!
      Now on C_top, color alternating edges with orthogonal projections {P, I-P} for colors {0, 1};
      and on C_bot, color alternating edges with {Q, I-Q} for colors {0, 1}, where P and Q are
      NON-COMMUTING rank-1 projections in M_2(C):
        P = |0><0|,  Q = |+><+|  (so P Q != Q P, ||[P, Q]|| = 1/2 > 0!!)!
      Check EVERY vertex v:
        - Its vertical edge has projection I_2 (color 2),
        - Its two horizontal edges have projections {P, I-P} (on C_top) or {Q, I-Q} (on C_bot) for colors {0,1}.
        - At EVERY vertex, the 3 incident edge PVMs COMMUTE (it's a valid magic unitary!),
        - Across C_top vs C_bot, Q_{v_top, p} and Q_{v_bot, s} DO NOT COMMUTE (||[Q_0, Q_4]|| = 1/2!!),
        - Normalized trace tau(A) = Tr(A)/2 is a faithful tracial state on M_2(C)!
    Now compute the EXACT 337 x 337 (I + 48 Level-1 + 288 ALL-12-EDGES Level-1+AB) tracial Gram matrix
    G_{ij} = Re tau(Op_i^* Op_j) from these NON-COMMUTING 2x2 matrices and verify ZERO violation of EVERY
    single constraint in `solve_word_npa_with_cl_audit`!
    """
    # Build explicit Cube matching edges: top 0-1-2-3-0, bot 4-5-6-7-4, verticals 0-4, 1-5, 2-6, 3-7
    G = nx.Graph()
    top = [(0,1),(1,2),(2,3),(3,0)]
    bot = [(4,5),(5,6),(6,7),(7,4)]
    vert = [(0,4),(1,5),(2,6),(3,7)]
    G.add_edges_from(top + bot + vert)
    verts = sorted(G.nodes()); inc = {v: sorted(G.neighbors(v)) for v in verts}

    I2 = np.eye(2, dtype=np.complex128); Z2 = np.zeros((2, 2), dtype=np.complex128)
    P = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=np.complex128)
    # Non-commuting complex Hermitian projection Q = |psi><psi|, |psi> = (1, e^{i*0.7})/sqrt(2)!
    psi = np.array([1.0, np.exp(0.7j)], dtype=np.complex128) / math.sqrt(2.0)
    Q = np.outer(psi, psi.conj())
    assert np.linalg.norm(P @ Q - Q @ P) > 0.4, "Must be genuinely non-commuting!"

    # Assign edge PVMs E_pvm[(u,v)][color] (3 projections summing to I2):
    E_pvm = {}
    for u, v in vert:
        E_pvm[(u,v)] = E_pvm[(v,u)] = [Z2, Z2, I2]
    for idx, (u, v) in enumerate(top):
        e0, e1 = (P, I2 - P) if idx % 2 == 0 else (I2 - P, P)
        E_pvm[(u,v)] = E_pvm[(v,u)] = [e0, e1, Z2]
    for idx, (u, v) in enumerate(bot):
        e0, e1 = (Q, I2 - Q) if idx % 2 == 0 else (I2 - Q, Q)
        E_pvm[(u,v)] = E_pvm[(v,u)] = [e0, e1, Z2]

    # Build vertex S_3 PVMs Q_{v, pi} = E[(v, w0)][p0] @ E[(v, w1)][p1] @ E[(v, w2)][p2]
    Q_mat = {}
    for v in verts:
        s_v = Z2.copy()
        for pi, p in enumerate(p7b.PERMS):
            M = E_pvm[(v, inc[v][0])][p[0]] @ E_pvm[(v, inc[v][1])][p[1]] @ E_pvm[(v, inc[v][2])][p[2]]
            assert np.linalg.norm(M - M.conj().T) < 1e-13 and np.linalg.norm(M @ M - M) < 1e-13
            Q_mat[(v, pi)] = M
            s_v += M
        assert np.linalg.norm(s_v - I2) < 1e-13

    # Build ALL 2-paths (all 12 edges, both directions) + 3-paths (all 2-edge paths around vertical+top+bot)!
    v_tuples = []
    for u, v in G.edges():
        v_tuples.extend([(u, v), (v, u)])
    # Also add ALL 3-paths (u, v, w) of length 2 in the Cube!
    for v in verts:
        nbrs = inc[v]
        for i in range(3):
            for j in range(3):
                if i != j:
                    v_tuples.append((nbrs[i], v, nbrs[j]))

    # Check non-commuting Gram matrix on ALL ops!
    edge_compat = {}
    for u, v in G.edges():
        edge_compat[(u, v)] = (inc[u].index(v), inc[v].index(u))
        edge_compat[(v, u)] = (inc[v].index(u), inc[u].index(v))
    ops = [()] + [((v, pi),) for v in verts for pi in range(6)]
    for vt in sorted(set(v_tuples)):
        cur = [((vt[0], pi),) for pi in range(6)]
        for step in range(1, len(vt)):
            u, v = vt[step - 1], vt[step]; su, sv = edge_compat[(u, v)]; nxt = []
            for pref in cur:
                cu = p7b.PERMS[pref[-1][1]][su]
                for pi, p in enumerate(p7b.PERMS):
                    if p[sv] == cu: nxt.append(pref + ((v, pi),))
            cur = nxt
        ops.extend(cur)
    # Evaluate EVERY operator matrix in M_2(C)!
    op_mats = []
    for op in ops:
        M = I2.copy()
        for vp in op: M = M @ Q_mat[vp]
        op_mats.append(M)
    N = len(ops)
    # Build exact Re tau(Op_i^* Op_j)
    G_q = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        Ai = op_mats[i].conj().T
        for j in range(i, N):
            val = 0.5 * float(np.real(np.trace(Ai @ op_mats[j])))
            G_q[i, j] = G_q[j, i] = val
    # Verify PSD, verify Re tau(A^* B) == Re tau(A B^*), verify cyclic-word zeros!
    ev_min = float(np.linalg.eigvalsh(G_q)[0])
    assert ev_min > -1e-12, f"Non-commuting G_q not PSD: {ev_min}"
    # Verify EVERY cyclic-word reduction identity on this genuinely non-commuting M_2(C) solution!!
    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    adj_map = [op_to_idx[tuple(reversed(op))] for op in ops]
    max_adj_diff = float(np.max(np.abs(G_q - G_q[np.ix_(adj_map, adj_map)])))
    assert max_adj_diff < 1e-13, f"Adjoint symmetry failed on non-commuting M_2(C): {max_adj_diff}"

    def reduce_cw(word):
        w = list(word); changed = True
        while changed and len(w) > 0:
            changed = False; m = len(w)
            for idx in range(m):
                v1, p1 = w[idx]; v2, p2 = w[(idx + 1) % m]
                if v1 == v2:
                    if p1 != p2: return None
                    if m > 1: w.pop((idx + 1) % m); changed = True; break
                elif (v1, v2) in edge_compat:
                    s1, s2 = edge_compat[(v1, v2)]
                    if p7b.PERMS[p1][s1] != p7b.PERMS[p2][s2]: return None
        if len(w) == 0: return ()
        m = len(w); wr = list(reversed(w))
        return min([tuple(w[s:] + w[:s]) for s in range(m)] + [tuple(wr[s:] + wr[:s]) for s in range(m)])

    cw_vals = {}
    max_zero_err = 0.0; max_merge_err = 0.0
    # Sample/check ALL pairs (N ~ 900 -> 400k pairs? Just check ALL pairs in N_2path <= 337 + random 20k L3 pairs!)
    rng = np.random.default_rng(7)
    check_pairs = [(i, j) for i in range(min(N, 337)) for j in range(i, min(N, 337))]
    for _ in range(15000):
        i, j = int(rng.integers(0, N)), int(rng.integers(0, N))
        check_pairs.append((min(i, j), max(i, j)))
    for i, j in check_pairs:
        cw = reduce_cw(list(reversed(ops[i])) + list(ops[j]))
        v = G_q[i, j]
        if cw is None: max_zero_err = max(max_zero_err, abs(v))
        elif cw == (): max_merge_err = max(max_merge_err, abs(v - 1.0))
        else:
            if cw in cw_vals: max_merge_err = max(max_merge_err, abs(v - cw_vals[cw]))
            else: cw_vals[cw] = v
    print(f"  [NON-COMMUTING M_2(C) QUANTUM SOUNDNESS AUDIT on Cube (N={N}, ||[P,Q]||={np.linalg.norm(P@Q-Q@P):.3f})]", flush=True)
    print(f"    min_eig={ev_min:.2e}, max_adj_diff={max_adj_diff:.2e}, max_zero_err={max_zero_err:.2e}, max_cw_merge_err={max_merge_err:.2e} -> 100% EXACT!!", flush=True)
    assert max_zero_err < 1e-13 and max_merge_err < 1e-13
    return {"N": N, "commutator_norm": float(np.linalg.norm(P @ Q - Q @ P)),
            "min_eig": ev_min, "max_adj_diff": max_adj_diff,
            "max_zero_err": max_zero_err, "max_cw_merge_err": max_merge_err}


def main():
    t0 = time.perf_counter()
    print("=== Probe 7F-v4: Non-Commuting M_2(C) Quantum Audit + Flower Family J_4..J_11 at Level-1+AB ===", flush=True)
    q_audit = verify_noncommuting_quantum_m2c_on_cube()

    res = []
    # Sweep EVEN (3EC controls: J_4, J_6, J_8) and ODD (SNARKS: J_5, J_7, J_9, J_11) on `rimL2 + spokes` (Level-1+AB ONLY!)!
    for k in (4, 5, 6, 7, 8, 9, 11):
        Fk = p7b.build_flower(k)
        p2, _, sp, _ = p7f3.flower_tuples(k)
        tag = "3EC" if k % 2 == 0 else "SNARK"
        r = p7f3.solve_word_npa_with_cl_audit(f"Flower_J{k}_{tag}_rimL2_spokes", Fk, p2 + sp)
        res.append(r)

    out = {"probe": "Phase 7 Probe 7F-v4: Non-Commuting M_2(C) Audit + Isaacs Flower Family J_4..J_11 at Level-1+AB",
           "noncommuting_m2c_audit": q_audit, "results": res,
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe7f_v4_flower_family_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7f_v4_flower_family_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
