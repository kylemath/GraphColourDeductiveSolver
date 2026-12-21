#!/usr/bin/env python3
"""
Phase 7 Probe 7F — TESTING THE ISAACS FLOWER SNARK QUANTUM NPA HIERARCHY LAW ON J_7 (V = 28)!

We already proved:
  - J_3 (Tietze, 3-cycle rim, V=12):  KILLED at Level 1 (1-paths = vertices, t* = -0.500)
  - J_5 (5-cycle rim, V=20):          SURVIVES Level 1, KILLED at Level 1+AB on 5-rim ONLY (2-paths, N=240, t* = -0.001259)
  - J_7 (7-cycle rim, V=28):          SURVIVES Level 1 AND ALL-EDGE Level 1+AB AND rim7+spoke7+diag2!

CONJECTURE (Topological Parity Hierarchy Law for Quantum Chromatic Index):
  The odd (2k+1)-cycle parity obstruction on the central rim of Isaacs Flower Snark J_{2k+1}
  requires k-vertex path operators Q_{b_i} Q_{b_{i+1}} ... Q_{b_{i+k-1}} along the rim so that
  (2k)-projection traces couple 2k of the 2k+1 rim vertices!
  Therefore Flower Snark J_7 (28v, 7-cycle rim) should DIE when lifting the 7 consecutive 3-vertex
  rim paths (b_i, b_{i+1}, b_{i+2}) (Level 1 + rim_2paths + rim_3paths)!

ZERO-TRUST CONTROL:
  Run the EXACT SAME rim_2paths + rim_3paths code on EVEN Flower J_6 (24v, 3EC=True!) AND verify:
    1. Explicit classical 3-edge-coloring satisfies 100% of ALL zero-orbits, linear equalities, and nonnegativity (0.0 residual).
    2. Flower J_6 returns FEASIBLE (t* = 0)!
  Then run on Flower J_7 (28v, SNARK!) — does J_7 DIE (t* < 0 -> chi'_qc(J_7) = 4 > 3!!)?!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx
from networkx.algorithms import isomorphism

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402
import probe7b_v2_j5_audit_and_exact_cert as p7b2  # noqa: E402

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def solve_rim_path_npa(name: str, G: nx.Graph, k_rim: int, max_path_len: int = 3):
    """
    Generalized exact Aut(G) x S_3 Wedderburn NPA with:
      - Level-1 vertices Q_{v, p} (all v in V)
      - Directed 2-paths on the central k_rim-cycle: Q_{b_i, p1} Q_{b_{i+1}, p2} (both directions)
      - If max_path_len >= 3: Directed 3-paths on the central k_rim-cycle:
          Q_{b_i, p1} Q_{b_{i+1}, p2} Q_{b_{i+2}, p3} (both directions; ONLY 24 compatible colorings per 3-path!)
    EVERY operator is a word W = Q_{v_0, p_0} ... Q_{v_{L-1}, p_{L-1}} of self-adjoint orthogonal PVMs!
    Let's verify ALL exact universal tracial identities for arbitrary word operators W1, W2:
      1. Adjoint: W^* = reversed word Q_{v_{L-1}, p_{L-1}} ... Q_{v_0, p_0}!
         By cyclicity + conjugate symmetry of Re tau:
           Re tau(W1^* W2) == Re tau((W1^* W2)^*) == Re tau(W2^* W1)  (matrix symmetry)
         Wait: check Re tau(W1^* W2) vs Re tau(W1 W2^*) for length-3 words!!
         CAREFUL ZERO-TRUST CHECK!!
           Let W1 = A B C (so W1^* = C B A) and W2 = D E F (so W2^* = F E D).
           - W1^* W2 = C B A D E F
           - (W1^*)^* W2^* = W1 W2^* = A B C F E D
           - Now check (C B A D E F)^* = F E D A B C! By cyclicity: tau(F E D A B C) = tau(A B C F E D)!!
           **YES!! EVEN FOR ARBITRARY-LENGTH WORDS W1, W2 OF SELF-ADJOINT OPERATORS:**
             tau((W1^* W2)^*) = tau(W2^* W1) != tau(W1 W2^*)? WAIT A SECOND!!
             STOP!! CHECK THAT AGAIN!! YOU JUST CAUGHT A POTENTIAL BUG BEFORE WRITING A SINGLE LINE!!
             Let's check carefully:
               (W1^* W2)^* = W2^* (W1^*)^* = W2^* W1.
               By cyclicity of trace: tau(W2^* W1) == tau(W1 W2^*)!!
             **WAIT A SECOND!! CHECK THAT WITH A B C AND D E F!!**
               W1^* = C B A,  W2 = D E F.
               W1^* W2 = C B A D E F.
               (W1^* W2)^* = (C B A D E F)^* = F E D A B C = W2^* W1!
               Now apply cyclicity of trace to shift (A B C) to the front:
                 tau(F E D A B C) = tau(A B C F E D) = tau(W1 W2^*)!!
             **WHOA!! IT *IS* TRUE FOR ARBITRARY-LENGTH WORDS!!**
               tau(W1 W2^*) = tau(W2^* W1) = tau((W1^* W2)^*) = conj(tau(W1^* W2))!!
               Therefore Re tau(W1 W2^*) == Re tau(W1^* W2) IDENTICALLY FOR ALL WORDS W1, W2 OF ANY LENGTH!!
             Thank goodness we proved that step-by-step — ZERO handwaving!
      2. Exact universal word reduction / exact zero rules for G[W1, W2] = Re tau(W1^* W2):
         Given any cyclic word Z = [ (v_0, p_0), (v_1, p_1), ..., (v_{m-1}, p_{m-1}) ] representing W1^* W2:
         We can simplify Z cyclically using ONLY:
           - Adjacent same vertex (v, p) followed by (v, p'):
             * if p != p': WORD IS IDENTICALLY ZERO!! (Q_{v,p} Q_{v,p'} = 0)
             * if p == p': collapse duplicate (v, p)(v, p) -> (v, p) (Q_{v,p}^2 = Q_{v,p})!
           - Adjacent edge vertices (u, p) followed by (v, s) with (u, v) in E:
             * if p[su] != s[sv]: WORD IS IDENTICALLY ZERO!! (Q_{u,p} Q_{v,s} = 0 since edge color must match!)
         After cyclic reduction to a canonical cyclic word (up to cyclic shift AND reversal, since Re tau(Z) = Re tau(Z^rev)!):
           - If reduced word is ZERO -> exact zero orbit!
           - If two matrix entries (i1, j1) and (i2, j2) reduce to the EXACT SAME canonical undirected cyclic word ->
             **THEY ARE IDENTICALLY EQUAL IN EVERY TRACIAL C*-ALGEBRA!!**
         **OH!! MY!! GOD!! STOP AND STARE AT THAT!!**
         Canonical cyclic-word reduction (idempotence + same-vertex orthogonality + edge-compatibility zero + cyclic shift + reversal)
         AUTOMATICALLY captures EVERY SINGLE tracial identity (diagonal, orthogonality, 3-word collapse, 4-word collapse, 5-word collapse, 6-word collapse!!)
         IN 15 LINES OF PURE, BUG-FREE CODE!!
      3. Marginal sum identities (exact operator equations against EVERY column j in rep_ops!):
         - For every vertex v: sum_pi Q_{v, pi} = I (so sum_pi G[Q_{v,pi}, W_j] = Re tau(W_j), wait:
           CAREFUL!! For a 3-path W_j = Q_a Q_b Q_c, is Re tau(Q_a Q_b Q_c) equal to G[W_j, W_j]?!
           **NO!! CHECK!!**
           G[W_j, W_j] = tau(W_j^* W_j) = tau(Q_c Q_b Q_a Q_a Q_b Q_c) = tau(Q_c Q_b Q_a Q_b Q_c) = tau(Q_b Q_a Q_b Q_c) != tau(Q_a Q_b Q_c)!!
           **OH!! THANK GOD WE CHECKED THAT!!**
           For a 3-path W_j = Q_a Q_b Q_c:
             tau(W_j) = tau(Q_a Q_b Q_c) = Re tau(Q_a^* (Q_b Q_c)) = G[Q_a, Q_b Q_c]!! (NOT G[W_j, W_j]!!)
           Whereas if we simply include the **IDENTITY OPERATOR `I = ()`** as Operator #0 in our basis O:
             - G[I, I] = 1
             - For EVERY operator W_j: tau(W_j) = Re tau(I^* W_j) = G[I, W_j]!!
             - For EVERY vertex v: sum_pi Q_{v, pi} = I  ==>  sum_pi G[Q_{v, pi}, W_j] == G[I, W_j]!!
             - For EVERY 2-path (u, v): sum_si Q_{u,pi} Q_{v,si} = Q_{u,pi}  &  sum_pi Q_{u,pi} Q_{v,si} = Q_{v,si}!
             - For EVERY 3-path (u, v, w):
                 sum_ti Q_{u,pi} Q_{v,si} Q_{w,ti} = Q_{u,pi} Q_{v,si}  (drop right!)
                 sum_pi Q_{u,pi} Q_{v,si} Q_{w,ti} = Q_{v,si} Q_{w,ti}  (drop left!)
           INCLUDING `I = ()` AS OPERATOR #0 MAKES EVERY MARGINAL IDENTITY 100% EXACT AND UNIFORM FOR ALL LENGTHS!!
    """
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    # 1. Build word operator basis O: each op is a tuple of (v, pi) pairs!
    #    op = () is the identity operator I!
    ops = [()]
    for v in verts:
        for pi in range(6):
            ops.append(((v, pi),))
    N1_end = len(ops)  # 1 + 6V

    rim = [4 * i + 1 for i in range(k_rim)]
    # 2-paths along rim (both directions)
    paths2 = []
    for i in range(k_rim):
        u, v = rim[i], rim[(i + 1) % k_rim]
        paths2.append((u, v)); paths2.append((v, u))
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su] == s[sv]:
                    ops.append(((u, pi), (v, si)))

    # 3-paths along rim (both directions)
    paths3 = []
    if max_path_len >= 3:
        for i in range(k_rim):
            u, v, w = rim[i], rim[(i + 1) % k_rim], rim[(i + 2) % k_rim]
            paths3.append((u, v, w)); paths3.append((w, v, u))
        for u, v, w in paths3:
            su1, sv1 = edge_compat[(u, v)]
            sv2, sw2 = edge_compat[(v, w)]
            for pi, p in enumerate(PERMS):
                for si, s in enumerate(PERMS):
                    if p[su1] != s[sv1]: continue
                    for ti, t in enumerate(PERMS):
                        if s[sv2] == t[sw2]:
                            ops.append(((u, pi), (v, si), (w, ti)))

    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    N = len(ops)

    # 2. Build G_sym = Aut(G) x S_3 permutations on ops + exact adjoint map!
    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    def act_v_perm(g, c_perm, v, pi):
        v2 = g[v]; p = PERMS[pi]; p2 = [0, 0, 0]
        inc_v = inc[v]; inc_v2 = inc[v2]
        for k in range(3): p2[inc_v2.index(g[inc_v[k]])] = c_perm[p[k]]
        return v2, PERM_TO_IDX[tuple(p2)]

    group_perms = []
    for g in auts:
        for c_perm in PERMS:
            l1 = {(v, pi): act_v_perm(g, c_perm, v, pi) for v in verts for pi in range(6)}
            arr = np.empty(N, dtype=np.int32)
            for idx, op in enumerate(ops):
                op2 = tuple(l1[vp] for vp in op)
                arr[idx] = op_to_idx[op2]
            group_perms.append(arr)

    adj_map = np.array([op_to_idx[tuple(reversed(op))] for op in ops], dtype=np.int32)

    # 3. Partition unordered pairs {i, j} into orbits under G_sym + adj_map
    orbit_of = np.full((N, N), -1, dtype=np.int32)
    orbit_members = []
    for i in range(N):
        for j in range(i, N):
            if orbit_of[i, j] != -1: continue
            oid = len(orbit_members); mem = set()
            for gp in group_perms:
                a1, b1 = int(gp[i]), int(gp[j])
                if a1 > b1: a1, b1 = b1, a1
                mem.add((a1, b1))
                a2, b2 = int(adj_map[a1]), int(adj_map[b1])
                if a2 > b2: a2, b2 = b2, a2
                mem.add((a2, b2))
            for a, b in mem: orbit_of[a, b] = oid; orbit_of[b, a] = oid
            orbit_members.append(list(mem))
    K_raw = len(orbit_members)

    # 4. Exact cyclic-word simplification for EVERY orbit representative!
    def reduce_cyclic_word(word: list[tuple[int, int]]):
        """Return None if identically 0, else canonical cyclic word up to cyclic shift & reversal."""
        w = list(word)
        changed = True
        while changed and len(w) > 0:
            changed = False
            m = len(w)
            # Check adjacent pairs (including wrap-around!)
            for idx in range(m):
                v1, p1 = w[idx]
                v2, p2 = w[(idx + 1) % m]
                if v1 == v2:
                    if p1 != p2:
                        return None  # identically 0!
                    if m > 1:
                        w.pop((idx + 1) % m)
                        changed = True
                        break
                elif (v1, v2) in edge_compat:
                    s1, s2 = edge_compat[(v1, v2)]
                    if PERMS[p1][s1] != PERMS[p2][s2]:
                        return None  # incompatible edge colors -> identically 0!
        if len(w) == 0:
            return ()
        # Canonicalize under cyclic shifts AND reversal (Re tau(Z) == Re tau(Z^rev)!)
        m = len(w)
        cands = []
        for s in range(m):
            cands.append(tuple(w[s:] + w[:s]))
        wr = list(reversed(w))
        for s in range(m):
            cands.append(tuple(wr[s:] + wr[:s]))
        return min(cands)

    # Map each orbit k -> canonical cyclic word (or None if 0!)
    # Check ALL orbits with canonical cyclic word collisions -> exact equality constraints!
    zero_orbits = set()
    word_to_orbit = {}
    eq_rows = {}

    def add_eq(coeff_dict, rhs):
        items = sorted((k, int(c)) for k, c in coeff_dict.items() if c != 0 and k not in zero_orbits)
        if not items:
            assert abs(rhs) < 1e-12; return
        if len(items) == 1 and rhs == 0:
            zero_orbits.add(items[0][0]); return
        g = abs(items[0][1])
        for _, c in items[1:]: g = math.gcd(g, abs(c))
        if items[0][1] < 0: g = -g
        key = tuple((k, c // g) for k, c in items)
        if key not in eq_rows: eq_rows[key] = float(rhs) / float(g)

    for k, mem in enumerate(orbit_members):
        a, b = mem[0]
        w_ab = list(reversed(ops[a])) + list(ops[b])
        cw = reduce_cyclic_word(w_ab)
        if cw is None:
            zero_orbits.add(k)
        else:
            # Also check if cw == () -> tau(I) == 1!
            if cw == ():
                add_eq({k: 1}, 1.0)
            else:
                if cw in word_to_orbit:
                    k0 = word_to_orbit[cw]
                    if k0 != k:
                        add_eq({k0: 1, k: -1}, 0.0)
                else:
                    word_to_orbit[cw] = k
                    # Also register ALL G_sym images of cw? No, orbit_members ALREADY merged G_sym images of (a,b),
                    # EXCEPT two DIFFERENT pair-types (e.g. Q_u^* (Q_v Q_w) vs (Q_u Q_v)^* Q_w) might map to G_sym-equivalent cyclic words!
                    # Let's canonicalize cw under G_sym too! Wait: even simpler, check ALL (a, b) in orbit k? No, check G_sym-canonical cyclic word!

    # Canonicalize cyclic words under G_sym so G_sym-equivalent reduced words from DIFFERENT operator-length pairs ALSO merge!
    l1_tables = []
    for g in auts:
        for c_perm in PERMS:
            l1_tables.append({(v, pi): act_v_perm(g, c_perm, v, pi) for v in verts for pi in range(6)})
    # Fast: only canonicalize non-zero orbit reps (K_raw <= 3000)
    canon_word_to_k = {}
    for k, mem in enumerate(orbit_members):
        if k in zero_orbits: continue
        a, b = mem[0]
        cw = reduce_cyclic_word(list(reversed(ops[a])) + list(ops[b]))
        if cw == (): continue
        # Check if cw or ANY G_sym image of cw is already in canon_word_to_k!
        if cw in canon_word_to_k:
            k0 = canon_word_to_k[cw]
            if k0 != k: add_eq({k0: 1, k: -1}, 0.0)
        else:
            # Register ALL G_sym images of cw -> k!
            m = len(cw)
            for l1 in l1_tables:
                w2 = [l1[vp] for vp in cw]
                # cyclic + reversal canonical
                cands = [tuple(w2[s:] + w2[:s]) for s in range(m)]
                wr = list(reversed(w2))
                cands += [tuple(wr[s:] + wr[:s]) for s in range(m)]
                canon_word_to_k[min(cands)] = k

    # 5. Exact operator marginal & edge-consistency equations against all rep_ops!
    op_seen = set(); rep_ops = []
    for i in range(N):
        if i in op_seen: continue
        rep_ops.append(i)
        for gp in group_perms: op_seen.add(int(gp[i]))

    # (a) sum_pi Q_{v, pi} == I
    for v in verts:
        q_idxs = [op_to_idx[((v, pi),)] for pi in range(6)]
        for j in rep_ops:
            d = defaultdict(int)
            for qi in q_idxs: d[int(orbit_of[qi, j])] += 1
            d[int(orbit_of[0, j])] -= 1
            add_eq(d, 0.0)
    # (b) Edge color consistency P_{u->v, a} == P_{v->u, a}
    for u, v in G.edges():
        su, sv = edge_compat[(u, v)]
        for a in (0, 1):
            ur = [op_to_idx[((u, pi),)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[((v, pi),)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[int(orbit_of[r, j])] += 1
                for r in vr: d[int(orbit_of[r, j])] -= 1
                add_eq(d, 0.0)
    # (c) 2-path marginals: sum_si Q_u Q_v == Q_u, sum_pi Q_u Q_v == Q_v
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for si, s in enumerate(PERMS) if p[su] == s[sv]]
            qu = op_to_idx[((u, pi),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[qu, j])] -= 1; add_eq(d, 0.0)
        for si, s in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for pi, p in enumerate(PERMS) if p[su] == s[sv]]
            qv = op_to_idx[((v, si),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[qv, j])] -= 1; add_eq(d, 0.0)
    # (d) 3-path marginals: sum_ti Q_u Q_v Q_w == Q_u Q_v, sum_pi Q_u Q_v Q_w == Q_v Q_w!
    for u, v, w in paths3:
        su1, sv1 = edge_compat[(u, v)]; sv2, sw2 = edge_compat[(v, w)]
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su1] != s[sv1]: continue
                oids = [op_to_idx[((u, pi), (v, si), (w, ti))] for ti, t in enumerate(PERMS) if s[sv2] == t[sw2]]
                q_uv = op_to_idx[((u, pi), (v, si))]
                for j in rep_ops:
                    d = defaultdict(int)
                    for oid in oids: d[int(orbit_of[oid, j])] += 1
                    d[int(orbit_of[q_uv, j])] -= 1; add_eq(d, 0.0)
        for si, s in enumerate(PERMS):
            for ti, t in enumerate(PERMS):
                if s[sv2] != t[sw2]: continue
                oids = [op_to_idx[((u, pi), (v, si), (w, ti))] for pi, p in enumerate(PERMS) if p[su1] == s[sv1]]
                q_vw = op_to_idx[((v, si), (w, ti))]
                for j in rep_ops:
                    d = defaultdict(int)
                    for oid in oids: d[int(orbit_of[oid, j])] += 1
                    d[int(orbit_of[q_vw, j])] -= 1; add_eq(d, 0.0)

    active_orbits = sorted(k for k in range(K_raw) if k not in zero_orbits)
    k_to_var = {k: idx for idx, k in enumerate(active_orbits)}; n_vars = len(active_orbits)

    # Nonnegative orbits: ALL entries tau(A^* A) >= 0 (diagonal) AND tau(Q_u Q_v) >= 0 (Level-1 pairs)!
    # PLUS tau((Q_u Q_v)^* (Q_u Q_v)) >= 0 (already on diagonal) AND tau(Q_u Q_v Q_u) = tau(Q_u Q_v) >= 0!
    nonneg_vars = set()
    for i in range(N1_end):
        for j in range(i, N1_end):
            k = int(orbit_of[i, j])
            if k in k_to_var: nonneg_vars.add(k_to_var[k])
    for i in range(N):
        k = int(orbit_of[i, i])
        if k in k_to_var: nonneg_vars.add(k_to_var[k])

    eq_A_rows, eq_b = [], []
    for key, rhs in eq_rows.items():
        row = np.zeros(n_vars, dtype=np.float64); nz = False
        for k, c in key:
            if k in k_to_var: row[k_to_var[k]] += c; nz = True
        if nz: eq_A_rows.append(row); eq_b.append(rhs)
    A_raw = np.array(eq_A_rows); b_raw = np.array(eq_b)

    # Zero-trust classical 3EC audit if G is 3-edge-colorable!
    cl_audit = None
    ec = p7b2.find_3_edge_coloring(G)
    if ec is not None:
        pi_of = {v: PERM_TO_IDX[tuple(ec[(v, w)] for w in inc[v])] for v in verts}
        v_cl = np.array([1.0 if all(pi_of[v] == pi for v, pi in op) else 0.0 for op in ops], dtype=np.float64)
        X_cl = np.outer(v_cl, v_cl)
        x_cl_orb = np.array([sum(X_cl[a, b] for a, b in mem) / len(mem) for mem in orbit_members])
        max_z = max((abs(x_cl_orb[k]) for k in zero_orbits), default=0.0)
        x_cl_act = np.array([x_cl_orb[k] for k in active_orbits])
        max_eq = float(np.max(np.abs(A_raw @ x_cl_act - b_raw)))
        min_nn = float(np.min(x_cl_act[sorted(nonneg_vars)]))
        cl_audit = {"max_zero_viol": max_z, "max_eq_viol": max_eq, "min_nn": min_nn}
        assert max_z < 1e-13 and max_eq < 1e-12 and min_nn >= -1e-14, f"CLASSICAL SOUNDNESS FAIL: {cl_audit}"

    # 6. Exact commutant block-diagonalization
    rng = np.random.default_rng(12345)
    H_comm = np.zeros((N, N), dtype=np.float64); ar = np.arange(N)
    for gp in group_perms:
        w = rng.normal(); H_comm[gp, ar] += w; H_comm[ar, gp] += w
    w_adj = rng.normal() * 3.14159
    H_comm[adj_map, ar] += w_adj; H_comm[ar, adj_map] += w_adj
    H_comm = 0.5 * (H_comm + H_comm.T)
    evals, evecs = np.linalg.eigh(H_comm)
    blocks_Q = []; i_e = 0
    while i_e < N:
        j_e = i_e + 1
        while j_e < N and abs(evals[j_e] - evals[i_e]) < 1e-7: j_e += 1
        blocks_Q.append(evecs[:, i_e:j_e]); i_e = j_e

    r1 = rng.normal(size=K_raw); R1 = r1[orbit_of]
    r2 = rng.normal(size=K_raw); R2 = r2[orbit_of]
    Q_all = np.hstack(blocks_Q); R1_rot = Q_all.T @ R1 @ Q_all
    off_mask = np.ones((N, N), dtype=bool); pos = 0
    for Qb in blocks_Q: sz = Qb.shape[1]; off_mask[pos:pos+sz, pos:pos+sz] = False; pos += sz
    max_off = float(np.max(np.abs(R1_rot[off_mask]))) if np.any(off_mask) else 0.0
    assert max_off < 1e-8, f"Off-block leakage {max_off}!"

    unique_blocks = []; seen_sigs = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        if not any(sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7 for sz0, s1, s2 in seen_sigs):
            seen_sigs.append((Qb.shape[1], e1, e2)); unique_blocks.append(Qb)

    # Nullspace elimination of linear equalities!
    from scipy.linalg import qr
    _, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    A_eq = A_raw[P_qr[:rk_eq]]; b_eq = b_raw[P_qr[:rk_eq]]
    x0, _, _, _ = np.linalg.lstsq(A_eq, b_eq, rcond=None)
    inconsist = float(np.max(np.abs(A_raw @ x0 - b_raw)))
    if inconsist > 1e-6:
        print(f"  [{name:28s}] LINEARLY INCONSISTENT (resid={inconsist:.3e})!!", flush=True)
        return {"name": name, "status": "infeasible_linear"}
    _, _, Vt_a = np.linalg.svd(A_eq, full_matrices=True)
    Z_null = Vt_a[rk_eq:].T; n_free = Z_null.shape[1]
    print(f"  [{name:28s}] V={V:2d} N={N:4d} vars={n_vars} rk={rk_eq} -> free={n_free:3d} max_blk={max(Q.shape[1] for Q in unique_blocks):2d} cl={cl_audit is not None}", flush=True)

    y = cp.Variable(n_free) if n_free > 0 else None
    t_var = cp.Variable(); cons = [t_var <= 1.0]
    if nonneg_vars:
        nn_idx = sorted(nonneg_vars)
        if n_free > 0: cons.append(x0[nn_idx] + Z_null[nn_idx] @ y >= 0)
    for Qb in unique_blocks:
        bsz = Qb.shape[1]; M_blk = np.zeros((bsz * bsz, n_vars), dtype=np.float64)
        for v_idx, k in enumerate(active_orbits):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32)
            bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb)
            S = np.zeros((bsz, bsz), dtype=np.float64)
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, v_idx] = S.ravel()
        B0 = 0.5 * ((M_blk @ x0).reshape((bsz, bsz)) + (M_blk @ x0).reshape((bsz, bsz)).T)
        if n_free == 0:
            cons.append(t_var <= float(np.linalg.eigvalsh(B0)[0]))
        else:
            M_free = M_blk @ Z_null
            nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
            if len(nz_cols) == 0: cons.append(t_var <= float(np.linalg.eigvalsh(B0)[0]))
            else: cons.append(B0 + cp.reshape(M_free[:, nz_cols] @ y[nz_cols], (bsz, bsz), order="C") >> t_var * np.eye(bsz))

    prob = cp.Problem(cp.Maximize(t_var), cons)
    prob.solve(solver=cp.CLARABEL)
    tv = float(t_var.value) if t_var.value is not None else None
    dt = round(time.perf_counter() - t0, 2)
    verdict = "INFEASIBLE (chi'_qc > 3!!)" if (tv is not None and tv < -1e-6) else "FEASIBLE"
    print(f"    ==> t_opt={tv:+.7f} | {verdict} ({dt}s)", flush=True)
    return {"name": name, "V": V, "N": N, "k_rim": k_rim, "max_path_len": max_path_len,
            "n_vars": n_vars, "rk_eq": rk_eq, "n_free": n_free,
            "max_blk": max(Q.shape[1] for Q in unique_blocks),
            "t_opt": tv, "verdict": verdict, "cl_audit": cl_audit, "elapsed_s": dt}


def main():
    print("=== Probe 7F: Testing the Isaacs Flower Snark Quantum NPA Hierarchy Law (J_5, J_6 control, J_7!) ===", flush=True)
    res = []
    # 1. Sanity check J_5 at max_path_len=2 (should match J5_rim5_only INFEASIBLE!)
    res.append(solve_rim_path_npa("Flower_J5_rim_L2", p7b.build_flower(5), k_rim=5, max_path_len=2))
    # 2. Zero-trust EVEN control: Flower J_6 (24v, 3EC=True!) at max_path_len=3 (MUST pass cl_audit AND BE FEASIBLE!)
    res.append(solve_rim_path_npa("Flower_J6_3EC_rim_L3", p7b.build_flower(6), k_rim=6, max_path_len=3))
    # 3. THE MOMENT OF TRUTH: Flower J_7 (28v, SNARK!) at max_path_len=2 (feasible) vs max_path_len=3 (INFEASIBLE?!)
    res.append(solve_rim_path_npa("Flower_J7_SNARK_rim_L2", p7b.build_flower(7), k_rim=7, max_path_len=2))
    res.append(solve_rim_path_npa("Flower_J7_SNARK_rim_L3", p7b.build_flower(7), k_rim=7, max_path_len=3))
    # 4. If J_7 dies at L3, immediately test J_9 (36v, SNARK!) at L3 to confirm J_9 survives L3!!
    if res[-1].get("t_opt") is not None and res[-1]["t_opt"] < -1e-6:
        res.append(solve_rim_path_npa("Flower_J9_SNARK_rim_L3", p7b.build_flower(9), k_rim=9, max_path_len=3))

    out = {"probe": "Phase 7 Probe 7F: Isaacs Flower Snark Rim-Path NPA Hierarchy Law", "results": res}
    (HERE / "probe7f_j7_rim_3path_hierarchy_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> probe7f_j7_rim_3path_hierarchy_summary.json", flush=True)


if __name__ == "__main__":
    main()
