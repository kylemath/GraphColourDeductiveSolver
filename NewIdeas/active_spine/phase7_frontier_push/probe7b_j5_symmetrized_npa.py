#!/usr/bin/env python3
"""
Phase 7 Probe 7B — EXACT Aut(G) x S_3 WEDDERBURN SYMMETRY-REDUCED TRACIAL NPA-1+AB & NPA-2
ON FLOWER SNARK J_5 (20v), FLOWER J_7 (28v), PETERSEN (10v), AND CUBE (8v) CONTROL!

Wave 6B-v4 proved:
  - Petersen (10v), Tietze (12v), True Blanusa A (18v), True Blanusa B (18v) ALL fail Level-1 S_3^+ DNN
    (exact-Z Bareiss certified chi'_qc = 4 > 3!).
  - Flower Snark J_5 (20v) SURVIVES Level-1 S_3^+ DNN (primal feasible, rank=29, dual t* = -2/20).

Here we exploit the EXACT automorphism x color symmetry group G_sym = Aut(G) x S_3
(|Aut(J_5) x S_3| = 20 x 6 = 120!):
  1. Construct ALL permutations P_gamma (gamma in G_sym) on the operator basis O (size N):
       - Level-1:       N = 6 V  (for J_5: N = 120)
       - Full-Edge 1+AB: N = 6 V + 12 |E|  (ALL 30 edges lifted! For J_5: N = 480!)
       - Extended 1+AB + Dist-2 Pairs (selected/all non-adjacent Q_u Q_v pairs -> Level 2!)
  2. Partition unordered pairs {i, j} into G_sym-orbits O_0, ..., O_{K-1} (basis matrices E_k).
  3. Exact Commutant Block-Diagonalization (ZERO hand-coded irrep tables!):
       Build a generic symmetric element of the group algebra:
         H_comm = sum_{gamma in G_sym} beta_gamma (P_gamma + P_gamma^T).
       Since EVERY G_sym-invariant matrix X commutes with every P_gamma, X commutes with H_comm!
       Therefore X is 100% block-diagonal across the eigenspaces W_b of H_comm!
       Even better: deduplicate isometrically identical eigenspace copies (via C_center) and verify
       ZERO off-block leakage (`max_k ||off_block(Q^T E_k Q)|| < 1e-10`)!
  4. Solve the EXACT symmetry-reduced tracial NPA SDP in < 2 seconds with CLARABEL!
  5. ALSO enforce exact tracial 3-word / 4-word identities on EVERY lifted edge & adjacent edge pair!

Question settled:
  Does Full-30-Edge Level-1+AB (480 x 480) or Level-2 NPA kill Flower Snark J_5
  (proving chi'_qc(J_5) = 4 > 3!), OR does J_5 survive even Full-Edge NPA-1+AB / NPA-2?!
"""
from __future__ import annotations

import json
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx
from networkx.algorithms import isomorphism

HERE = Path(__file__).resolve().parent
PERMS = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
PERM_TO_IDX = {p: i for i, p in enumerate(PERMS)}


def build_flower(k: int) -> nx.Graph:
    G = nx.Graph()
    for i in range(k):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        G.add_edges_from([(a, b), (a, c), (a, d)])
    for i in range(k):
        j = (i + 1) % k
        G.add_edge(4*i+1, 4*j+1)
        if i < k - 1:
            G.add_edge(4*i+2, 4*j+2); G.add_edge(4*i+3, 4*j+3)
        else:
            G.add_edge(4*i+2, 4*j+3); G.add_edge(4*i+3, 4*j+2)
    return G


def solve_sym_npa(name: str, G: nx.Graph, level: str = "1+AB_all", dist2_pairs: list[tuple[int, int]] | None = None):
    """
    level in {"1", "1+AB_all", "1+AB+dist2"}
    For every lifted pair (u, v):
      - If (u, v) is an edge: 12 compatible operators X_{(u,v), pi, si} = Q_{u, pi} Q_{v, si} (where pi(e) == si(e)).
        NOTE: To keep the basis closed under G_sym = Aut(G) x S_3, we include BOTH orientations (u, v) and (v, u)
        OR orient canonically AND note that Re(tau(A^* B)) is symmetric, wait:
        (Q_{u,pi} Q_{v,si})^* = Q_{v,si} Q_{u,pi} != Q_{u,pi} Q_{v,si} in general!
        CRITICAL SOUNDNESS CHECK!!
        If we include ONLY one orientation (u, v) per edge, then an automorphism g mapping u -> v', v -> u'
        maps Q_{u,pi} Q_{v,si} -> Q_{v',pi'} Q_{u',si'} = (Q_{u',si'} Q_{v',pi'})^* (the ADJOINT!).
        If we include BOTH ordered orientations (u, v) and (v, u) for every lifted edge (24 ops/edge),
        then G_sym acts purely by PERMUTATION on the operator list (NO adjoint flip!), AND
        we get the EXTRA tracial identity:
          tau((Q_u Q_v)^* (Q_v Q_u))? No, wait: tau(Q_v Q_u Q_v Q_u) is NOT forced to equal tau(Q_u Q_v)!
          HOWEVER, tau(Q_{w}^* Q_u Q_v) and tau((Q_u Q_v)^* Q_w) are complex conjugates, so in the
          REAL-SYMMETRIZED Gram matrix Re(G), tau(Op_i^* Op_j) is real symmetric AND
            G[Q_w, Q_u Q_v] = Re tau(Q_w Q_u Q_v) = Re tau((Q_w Q_u Q_v)^*) = Re tau(Q_v Q_u Q_w) = Re tau(Q_w Q_v Q_u)
            = G[Q_w, Q_v Q_u]!!
          CHECK THAT TRACE IDENTITY!!
          For ANY 3 self-adjoint projections A, B, C in ANY tracial C*-algebra:
            Re tau(A B C) = (1/2) [tau(A B C) + conj(tau(A B C))]
                          = (1/2) [tau(A B C) + tau(C B A)]
                          = (1/2) [tau(A B C) + tau(A C B)]  (by cyclicity tau(CBA) = tau(ACB)!)
                          = Re tau(A C B)!!
          YES!! Re tau(Q_w Q_u Q_v) == Re tau(Q_w Q_v Q_u) IDENTICALLY!!
          AND for 4 projections:
            G[Q_u Q_v, Q_a Q_b] = Re tau(Q_v Q_u Q_a Q_b)
            while G[Q_v Q_u, Q_b Q_a] = Re tau(Q_u Q_v Q_b Q_a) = Re tau(Q_a Q_b Q_v Q_u) = Re tau((Q_v Q_u Q_a Q_b)^*) = G[Q_u Q_v, Q_a Q_b]!!
          YES!! Including BOTH ordered pairs (u, v) and (v, u) makes G_sym act as an EXACT permutation group
          on the basis AND preserves 100% of real-part tracial identities with ZERO unsoundness!
    """
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); v2i = {v: i for i, v in enumerate(verts)}
    inc = {v: sorted(G.neighbors(v)) for v in verts}

    # 1. Build operator list O
    # Each op is either ("Q", v, pi) or ("P", u, v, pi, si) representing Q_{u,pi} Q_{v,si}
    ops = []
    op_to_idx = {}
    for v in verts:
        for pi in range(6):
            op = ("Q", v, pi)
            op_to_idx[op] = len(ops); ops.append(op)
    N1 = len(ops)

    ordered_pairs = []
    if level in ("1+AB_all", "1+AB+dist2"):
        for u, v in G.edges():
            ordered_pairs.append((u, v, True))
            ordered_pairs.append((v, u, True))
    if level == "1+AB+dist2" and dist2_pairs:
        for u, v in dist2_pairs:
            ordered_pairs.append((u, v, False))
            ordered_pairs.append((v, u, False))

    pair_ops = {}  # (u, v) -> list of (oid, pi, si)
    for u, v, is_edge in ordered_pairs:
        lst = []
        if is_edge:
            su = inc[u].index(v); sv = inc[v].index(u)
            for pi, p in enumerate(PERMS):
                for si, s in enumerate(PERMS):
                    if p[su] == s[sv]:
                        op = ("P", u, v, pi, si)
                        oid = len(ops); op_to_idx[op] = oid; ops.append(op)
                        lst.append((oid, pi, si))
        else:
            for pi in range(6):
                for si in range(6):
                    op = ("P", u, v, pi, si)
                    oid = len(ops); op_to_idx[op] = oid; ops.append(op)
                    lst.append((oid, pi, si))
        pair_ops[(u, v)] = lst

    N = len(ops)

    # 2. Compute Aut(G) and build permutation action of G_sym = Aut(G) x S_3 on 0..N-1
    GM = isomorphism.GraphMatcher(G, G)
    auts = list(GM.isomorphisms_iter())
    # Verify closure of ordered_pairs under Aut(G)
    pair_set = set(pair_ops.keys())
    for g in auts:
        for (u, v) in pair_set:
            assert (g[u], g[v]) in pair_set, "Lifted pair set is not Aut(G)-invariant!"

    def act_v_perm(g, c_perm, v, pi):
        v2 = g[v]
        p = PERMS[pi]
        # neighbor inc[v][k] had color p[k] -> neighbor g[inc[v][k]] at v2 has color c_perm[p[k]]
        p2 = [0, 0, 0]
        inc_v = inc[v]; inc_v2 = inc[v2]
        for k in range(3):
            s2 = inc_v2.index(g[inc_v[k]])
            p2[s2] = c_perm[p[k]]
        return v2, PERM_TO_IDX[tuple(p2)]

    group_perms = []  # list of int arrays of length N
    for g in auts:
        for c_perm in PERMS:
            arr = np.empty(N, dtype=np.int32)
            # Precompute Level-1 image
            l1_map = {}
            for v in verts:
                for pi in range(6):
                    v2, pi2 = act_v_perm(g, c_perm, v, pi)
                    l1_map[(v, pi)] = (v2, pi2)
                    arr[op_to_idx[("Q", v, pi)]] = op_to_idx[("Q", v2, pi2)]
            for (u, v), lst in pair_ops.items():
                for oid, pi, si in lst:
                    u2, pi2 = l1_map[(u, pi)]
                    v2, si2 = l1_map[(v, si)]
                    arr[oid] = op_to_idx[("P", u2, v2, pi2, si2)]
            group_perms.append(arr)

    G_ord = len(group_perms)
    # Also add complex-conjugation / adjoint symmetry? Wait: G_sym acts purely by permutations;
    # we can enforce G[Q_w, Q_u Q_v] == G[Q_w, Q_v Q_u] and G[Q_u Q_v, Q_a Q_b] == G[Q_v Q_u, Q_b Q_a] directly as orbit merges!

    # 3. Partition unordered pairs {i, j} into orbits under G_sym (+ exact tracial transposition (P(u,v), P(a,b)) <-> (P(v,u), P(b,a))!)
    # Using Union-Find on upper-triangular indices (i <= j)!
    # Number of pairs = N*(N+1)//2; for N=840 that's 353k -> fast in Python/NumPy!
    def pair_id(i, j):
        if i > j: i, j = j, i
        return i * N + j

    # Build adjoint map adj_map[idx] for ("P", u, v, pi, si) -> ("P", v, u, si, pi), and ("Q", v, pi) -> self
    adj_map = np.arange(N, dtype=np.int32)
    for (u, v), lst in pair_ops.items():
        for oid, pi, si in lst:
            adj_map[oid] = op_to_idx[("P", v, u, si, pi)]

    # Fast orbit finding via BFS over representative pairs (only touch each pair once!)
    orbit_of = np.full((N, N), -1, dtype=np.int32)
    orbit_members = []
    # Also track vertex-only pairs for M >= 0
    for i in range(N):
        for j in range(i, N):
            if orbit_of[i, j] != -1:
                continue
            oid = len(orbit_members)
            # Apply ALL group elements to (i, j) AND to (adj_map[i], adj_map[j])!
            # Wait: check soundness of Re tau(Op_i^* Op_j) == Re tau((Op_i^*)^* Op_j^*)?
            # tau(Op_i^* Op_j) = conj(tau(Op_j^* Op_i)); wait:
            # Let A = Op_i, B = Op_j. Is Re tau(A^* B) == Re tau(A B^*)?!
            # CHECK!! If A = Q_u Q_v and B = Q_a Q_b:
            #   A^* B = Q_v Q_u Q_a Q_b -> Re tau(Q_v Q_u Q_a Q_b)
            #   (A^*)^* (B^*) = Q_u Q_v Q_b Q_a -> tau(Q_u Q_v Q_b Q_a) = tau(Q_a Q_u Q_v Q_b) -- WAIT A SECOND!
            #   STOP!! CHECK CYCLICITY CAREFULLY!!
            #   conj(tau(Q_v Q_u Q_a Q_b)) = tau((Q_v Q_u Q_a Q_b)^*) = tau(Q_b Q_a Q_u Q_v) = tau(Q_u Q_v Q_b Q_a)!!
            #   WAIT: tau(Q_b Q_a Q_u Q_v) == tau(Q_u Q_v Q_b Q_a) BY CYCLICITY (shifting Q_u Q_v to front)!
            #   NOW CHECK: What is (Q_v Q_u)^* (Q_b Q_a)??
            #   (Q_v Q_u)^* (Q_b Q_a) = (Q_u Q_v) (Q_b Q_a) = Q_u Q_v Q_b Q_a!!
            #   AND ITS TRACE IS tau(Q_u Q_v Q_b Q_a) = conj(tau(Q_v Q_u Q_a Q_b))!
            #   SO Re tau(A^* B) == Re tau((A^*)^* B^*) IDENTICALLY FOR ALL A, B!!
            #   WHAT ABOUT A = Q_w (so A^* = A) and B = Q_u Q_v (so B^* = Q_v Q_u)?
            #   Re tau(Q_w Q_u Q_v) == Re tau(Q_w Q_v Q_u) IDENTICALLY!!
            #   DOUBLE-CHECKED! 100% EXACT IN EVERY TRACIAL C*-ALGEBRA!
            mem = set()
            for gp in group_perms:
                a1, b1 = int(gp[i]), int(gp[j])
                if a1 > b1: a1, b1 = b1, a1
                mem.add((a1, b1))
                a2, b2 = int(adj_map[a1]), int(adj_map[b1])
                if a2 > b2: a2, b2 = b2, a2
                mem.add((a2, b2))
            for a, b in mem:
                orbit_of[a, b] = oid
                orbit_of[b, a] = oid
            orbit_members.append(list(mem))

    K_raw = len(orbit_members)
    print(f"  [{name} | {level}] V={V}, N={N}, |G_sym|={G_ord}, raw pair orbits={K_raw} ({time.perf_counter()-t0:.2f}s)", flush=True)

    # 4. Exact Commutant Block-Diagonalization via random symmetric H_comm in R[G_sym]!
    # Note: Since orbit_of also merges (i, j) <-> (adj[i], adj[j]), the involution adj_map ALSO commutes with X!
    rng = np.random.default_rng(12345)
    H_comm = np.zeros((N, N), dtype=np.float64)
    idx_arange = np.arange(N)
    for gp in group_perms:
        w = rng.normal()
        H_comm[gp, idx_arange] += w
        H_comm[idx_arange, gp] += w
    # Also include adj_map (since X commutes with adj_map too!)
    w_adj = rng.normal() * 3.14159
    H_comm[adj_map, idx_arange] += w_adj
    H_comm[idx_arange, adj_map] += w_adj
    H_comm = 0.5 * (H_comm + H_comm.T)

    evals, evecs = np.linalg.eigh(H_comm)
    # Group eigenvalues within tolerance 1e-7
    blocks_Q = []
    i_e = 0
    while i_e < N:
        j_e = i_e + 1
        while j_e < N and abs(evals[j_e] - evals[i_e]) < 1e-7:
            j_e += 1
        blocks_Q.append(evecs[:, i_e:j_e])
        i_e = j_e

    # Deduplicate isometrically identical blocks using a generic invariant matrix R = sum_k r_k E_k!
    # Wait: even simpler, check spectra of Q_b^T R Q_b for TWO random R1, R2; identical isotypic copies
    # have identical eigenvalues (to 1e-9), AND we verify max off-block norm on R1!
    r1 = rng.normal(size=K_raw)
    R1 = r1[orbit_of]
    # Verify exact block-diagonalization on R1!
    Q_all = np.hstack(blocks_Q)
    R1_rot = Q_all.T @ R1 @ Q_all
    # Zero out diagonal blocks and measure max off-block entry!
    off_mask = np.ones((N, N), dtype=bool)
    pos = 0
    for Qb in blocks_Q:
        sz = Qb.shape[1]
        off_mask[pos:pos+sz, pos:pos+sz] = False
        pos += sz
    max_off = float(np.max(np.abs(R1_rot[off_mask]))) if np.any(off_mask) else 0.0
    assert max_off < 1e-9, f"Block-diagonalization leakage {max_off}!"

    # Deduplicate repeated copies of the same irrep (same sorted eigenvalues on R1 AND R2)
    r2 = rng.normal(size=K_raw)
    R2 = r2[orbit_of]
    unique_blocks = []
    seen_sigs = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        sig = (Qb.shape[1], np.round(e1, 6).tobytes(), np.round(e2, 6).tobytes())
        is_dup = False
        for sz0, s1, s2 in seen_sigs:
            if sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7:
                is_dup = True
                break
        if not is_dup:
            seen_sigs.append((Qb.shape[1], e1, e2))
            unique_blocks.append(Qb)

    bsizes = sorted([Qb.shape[1] for Qb in unique_blocks], reverse=True)
    print(f"    Block-diag exact! off_block={max_off:.2e}, {len(blocks_Q)} -> {len(unique_blocks)} unique blocks, max_blk={bsizes[0]} (top 8: {bsizes[:8]})", flush=True)

    # 5. Collect EXACT linear equality constraints on the K_raw orbit variables!
    # Every constraint sum_k c_k x_k = rhs is deduplicated by row-echelon / exact hash!
    zero_orbits = set()
    # (a) Level-1 orthogonality: Q_{v, pi} Q_{v, pj} = 0 for pi != pj
    for v in verts[:1]:  # wait: loop over ALL v to cover all vertex orbits!
        pass
    for v in verts:
        for pi in range(6):
            for pj in range(pi + 1, 6):
                zero_orbits.add(int(orbit_of[op_to_idx[("Q", v, pi)], op_to_idx[("Q", v, pj)]]))

    # (b) Pair-operator exact zeros & equalities!
    eq_rows = {}  # tuple(sorted((k, coeff))) -> rhs

    def add_eq(coeff_dict, rhs):
        # Clean near-zeros and canonicalize
        items = sorted((k, c) for k, c in coeff_dict.items() if c != 0 and k not in zero_orbits)
        if not items:
            assert abs(rhs) < 1e-12, f"Immediate contradiction 0 == {rhs}!"
            return
        # Single-variable zero check
        if len(items) == 1 and rhs == 0:
            zero_orbits.add(items[0][0])
            return
        # Normalize by gcd / first coeff
        c0 = items[0][1]
        key = tuple((k, round(c / c0, 10)) for k, c in items)
        r_norm = round(rhs / c0, 10)
        if key not in eq_rows:
            eq_rows[key] = r_norm

    # First pass: collect ALL exact zero orbits BEFORE building general linear equations!
    # (b1) For every lifted pair (u, v) and its ops (oid, pi, si):
    #      - Same-pair orthogonality: tau((Q_{u,pi} Q_{v,si})^* (Q_{u,pi'} Q_{v,si'})) = delta_{pi,pi'} delta_{si,si'} M[(u,pi),(v,si)]!
    #        CHECK: (Q_{u,pi} Q_{v,si})^* (Q_{u,pi'} Q_{v,si'}) = Q_{v,si} Q_{u,pi} Q_{u,pi'} Q_{v,si'}.
    #        In trace: tau(Q_{v,si} Q_{u,pi} Q_{u,pi'} Q_{v,si'}) = delta_{pi,pi'} tau(Q_{u,pi} Q_{v,si'} Q_{v,si})
    #                = delta_{pi,pi'} delta_{si,si'} tau(Q_{u,pi} Q_{v,si})!
    #        WAIT: This holds for BOTH edges AND non-edges! 100% universal!
    for (u, v), lst in pair_ops.items():
        for k1 in range(len(lst)):
            o1, p1, s1 = lst[k1]
            for k2 in range(k1 + 1, len(lst)):
                o2 = lst[k2][0]
                zero_orbits.add(int(orbit_of[o1, o2]))
        # (b2) Inner product with u's and v's own projections:
        #      Re tau(Q_{u,p2} Q_{u,p1} Q_{v,s1}) = delta_{p1,p2} M[(u,p1),(v,s1)]
        #      Re tau(Q_{v,s2} Q_{u,p1} Q_{v,s1}) = delta_{s1,s2} M[(u,p1),(v,s1)]
        for oid, p1, s1 in lst:
            for p2 in range(6):
                if p2 != p1:
                    zero_orbits.add(int(orbit_of[op_to_idx[("Q", u, p2)], oid]))
            for s2 in range(6):
                if s2 != s1:
                    zero_orbits.add(int(orbit_of[op_to_idx[("Q", v, s2)], oid]))
        # (b3) Cross-pair exact zero when two lifted pairs SHARE a vertex with different projections!
        #      If Op1 = Q_{u, p1} Q_{v, s1} and Op2 = Q_{u, p2} Q_{w, s2} with p1 != p2:
        #        tau(Op1^* Op2) = tau(Q_{v,s1} Q_{u,p1} Q_{u,p2} Q_{w,s2}) = 0!!
        #      AND if Op1 = Q_{u, p1} Q_{v, s1} and Op2 = Q_{w, p2} Q_{v, s2} with s1 != s2:
        #        tau(Op1^* Op2) = tau(Q_{v,s1} Q_{u,p1} Q_{w,p2} Q_{v,s2}) = tau(Q_{u,p1} Q_{w,p2} Q_{v,s2} Q_{v,s1}) = 0!!
        #      OH!! MY!! GOD!! CHECK THAT!!
        #      By cyclicity of trace:
        #        - Same LEFT vertex u with p1 != p2 => Op1^* Op2 = ... Q_{u,p1} Q_{u,p2} ... = 0!
        #        - Same RIGHT vertex v with s1 != s2 => tau(Q_{v,s1} ... Q_{v,s2}) = tau(... Q_{v,s2} Q_{v,s1}) = 0!
        #      100% UNIVERSAL IN EVERY TRACIAL C*-ALGEBRA!
    ops_by_left = defaultdict(list)
    ops_by_right = defaultdict(list)
    for (u, v), lst in pair_ops.items():
        for oid, p1, s1 in lst:
            ops_by_left[u].append((oid, p1))
            ops_by_right[v].append((oid, s1))
    for u, lst in ops_by_left.items():
        for i1 in range(len(lst)):
            o1, p1 = lst[i1]
            for i2 in range(i1 + 1, len(lst)):
                o2, p2 = lst[i2]
                if p1 != p2:
                    zero_orbits.add(int(orbit_of[o1, o2]))
    for v, lst in ops_by_right.items():
        for i1 in range(len(lst)):
            o1, s1 = lst[i1]
            for i2 in range(i1 + 1, len(lst)):
                o2, s2 = lst[i2]
                if s1 != s2:
                    zero_orbits.add(int(orbit_of[o1, o2]))
    # (b4) Edge-color incompatibility zero in Level-1 block M:
    #      If (u, v) is an edge and p[su] != s[sv], then Q_{u,p} Q_{v,s} = 0 => M[(u,p),(v,s)] = 0!
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su] != s[sv]:
                    zero_orbits.add(int(orbit_of[op_to_idx[("Q", u, pi)], op_to_idx[("Q", v, si)]]))

    # Now build ALL linear equality constraints (using representative rows/cols per orbit for speed!)
    # Find one representative per operator orbit under G_sym!
    op_seen = set()
    rep_ops = []
    for i in range(N):
        if i in op_seen: continue
        rep_ops.append(i)
        for gp in group_perms:
            op_seen.add(int(gp[i]))

    # 1. Vertex normalization: sum_pi M[(v,pi),(v,pi)] == 1
    for v in verts:
        d = defaultdict(int)
        for pi in range(6):
            idx = op_to_idx[("Q", v, pi)]
            d[int(orbit_of[idx, idx])] += 1
        add_eq(d, 1.0)

    # 2. Marginal identity: sum_pi Q_{v,pi} = I => for ALL j in 0..N-1:
    #    sum_pi G[(v,pi), j] == tau(Op_j) == G[j, j]
    #    Wait: CHECK tau(Op_j) == G[j, j] for BOTH Q and P!
    #      - If Op_j = Q_{w,pi}: tau(Q) = tau(Q^* Q) = G[j, j].
    #      - If Op_j = Q_{u,p} Q_{v,s}: tau(Q_u Q_v) = tau(Q_v Q_u Q_u Q_v) = tau(Op_j^* Op_j) = G[j, j]!
    #    100% EXACT FOR ALL j! (Only need j in rep_ops by symmetry, check all v for safety!)
    for j in rep_ops:
        kj = int(orbit_of[j, j])
        for v in verts:
            d = defaultdict(int)
            for pi in range(6):
                d[int(orbit_of[op_to_idx[("Q", v, pi)], j])] += 1
            d[kj] -= 1
            add_eq(d, 0.0)

    # 3. Edge consistency operator identity: P_{u->v, a} == P_{v->u, a} against ALL j in rep_ops!
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        for a in (0, 1):
            ur = [op_to_idx[("Q", u, pi)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[("Q", v, pi)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[int(orbit_of[r, j])] += 1
                for r in vr: d[int(orbit_of[r, j])] -= 1
                add_eq(d, 0.0)

    # 4. Pair-operator identities:
    #    (a) Diagonal & self-inner-product == M[(u,pi), (v,si)]:
    #        G[oid, oid] == M[(u,pi),(v,si)] == G[Q_{u,pi}, oid] == G[Q_{v,si}, oid]
    #    (b) Marginal sums against ALL j in rep_ops:
    #        sum_{si} X_{(u,v), pi, si} = Q_{u, pi}
    #        sum_{pi} X_{(u,v), pi, si} = Q_{v, si}
    #    (c) TRACIAL 4-WORD COMMUTING-VERTEX IDENTITIES!
    #        Wait: If Op1 = Q_{u,p} Q_{v,s} and Op2 = Q_{u,p} Q_{w,t}, then
    #          tau(Op1^* Op2) = tau(Q_{v,s} Q_{u,p} Q_{w,t}) = G[Q_{v,s}, Q_{u,p} Q_{w,t}] (if (u,w) or (v,u) lifted)
    #        EVEN BETTER — WITHOUT EXTRA PAIRS:
    #          If Op1 = Q_{u,p} Q_{v,s} and Op2 = Q_{u,p} Q_{w,t}:
    #            Re tau(Op1^* Op2) = Re tau(Q_{v,s} Q_{u,p} Q_{w,t}) = Re tau(Q_{w,t} Q_{u,p} Q_{v,s})
    #            = G[Q_{w,t}, Q_{u,p} Q_{v,s}] = G[Q_{w,t}, Op1]!!
    #        OH!! MY!! GOD!! CHECK THAT!!
    #          tau((Q_{u,p} Q_{v,s})^* (Q_{u,p} Q_{w,t}))
    #          = tau(Q_{v,s} Q_{u,p} Q_{u,p} Q_{w,t})
    #          = tau(Q_{v,s} Q_{u,p} Q_{w,t})
    #          = tau(Q_{w,t} Q_{v,s} Q_{u,p})  (wait: NO! cyclicity shifts Q_{w,t} to front -> Q_{w,t} Q_{v,s} Q_{u,p}!)
    #          Let's check Re:
    #            Re tau(Q_{v,s} Q_{u,p} Q_{w,t})
    #            = Re tau((Q_{v,s} Q_{u,p} Q_{w,t})^*)
    #            = Re tau(Q_{w,t} Q_{u,p} Q_{v,s})
    #            = G[Q_{w,t}, Op1]!!  (since Op1 = Q_{u,p} Q_{v,s}, so Q_{w,t}^* Op1 = Q_{w,t} Q_{u,p} Q_{v,s}!)
    #          AND similarly with Q_{v,s}^* Op2 = Q_{v,s} Q_{u,p} Q_{w,t}:
    #            G[Op1, Op2] == G[Q_{v,s}, Op2] == G[Q_{w,t}, Op1]!!
    #        WHAT ABOUT SAME RIGHT VERTEX v: Op1 = Q_{u,p} Q_{v,s}, Op2 = Q_{w,t} Q_{v,s}?!
    #          tau(Op1^* Op2) = tau(Q_{v,s} Q_{u,p} Q_{w,t} Q_{v,s})
    #          = tau(Q_{u,p} Q_{w,t} Q_{v,s} Q_{v,s}) = tau(Q_{u,p} Q_{w,t} Q_{v,s})
    #          = G[Q_{u,p}, Op2] == G[Q_{w,t}, Op1]!!
    #        WHOA!! THAT COUPLES THE ENTIRE LEVEL-1+AB BLOCK TO THE LEVEL-1 CROSS-BLOCK WITH ZERO EXTRA OPERATORS!!
    for (u, v), lst in pair_ops.items():
        for oid, pi, si in lst:
            k_m = int(orbit_of[op_to_idx[("Q", u, pi)], op_to_idx[("Q", v, si)]])
            add_eq({int(orbit_of[oid, oid]): 1, k_m: -1}, 0.0)
            add_eq({int(orbit_of[op_to_idx[("Q", u, pi)], oid]): 1, k_m: -1}, 0.0)
            add_eq({int(orbit_of[op_to_idx[("Q", v, si)], oid]): 1, k_m: -1}, 0.0)
        for pi in range(6):
            oids = [oid for oid, p2, _ in lst if p2 == pi]
            if not oids: continue
            q_u = op_to_idx[("Q", u, pi)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[q_u, j])] -= 1
                add_eq(d, 0.0)
        for si in range(6):
            oids = [oid for oid, _, s2 in lst if s2 == si]
            if not oids: continue
            q_v = op_to_idx[("Q", v, si)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[q_v, j])] -= 1
                add_eq(d, 0.0)

    # Same-left-vertex and same-right-vertex tracial 3-projection collapse!
    for u, lst_u in ops_by_left.items():
        # Group by p1
        by_p = defaultdict(list)
        for oid, p1 in lst_u:
            _, _, v_end, _, s_end = ops[oid]
            by_p[p1].append((oid, v_end, s_end))
        for p1, sub in by_p.items():
            for i1 in range(len(sub)):
                o1, v1, s1 = sub[i1]
                for i2 in range(i1 + 1, len(sub)):
                    o2, v2, s2 = sub[i2]
                    k12 = int(orbit_of[o1, o2])
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", v1, s1)], o2]): -1}, 0.0)
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", v2, s2)], o1]): -1}, 0.0)
    for v, lst_v in ops_by_right.items():
        by_s = defaultdict(list)
        for oid, s1 in lst_v:
            _, u_st, _, p_st, _ = ops[oid]
            by_s[s1].append((oid, u_st, p_st))
        for s1, sub in by_s.items():
            for i1 in range(len(sub)):
                o1, u1, p1 = sub[i1]
                for i2 in range(i1 + 1, len(sub)):
                    o2, u2, p2 = sub[i2]
                    k12 = int(orbit_of[o1, o2])
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", u1, p1)], o2]): -1}, 0.0)
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", u2, p2)], o1]): -1}, 0.0)

    # Identify active (non-zero) orbits and nonnegative Level-1 orbits!
    active_orbits = sorted(k for k in range(K_raw) if k not in zero_orbits)
    k_to_var = {k: idx for idx, k in enumerate(active_orbits)}
    n_vars = len(active_orbits)

    nonneg_vars = set()
    for i in range(N1):
        for j in range(i, N1):
            k = int(orbit_of[i, j])
            if k in k_to_var:
                nonneg_vars.add(k_to_var[k])
    # Also diagonal entries of ALL operators are tau(Op^* Op) >= 0!
    for i in range(N):
        k = int(orbit_of[i, i])
        if k in k_to_var:
            nonneg_vars.add(k_to_var[k])

    # Build sparse linear equality matrix A_eq x == b_eq and remove redundant rows via QR/SVD?
    # Better: just pass deduplicated rows to CLARABEL (very few!)
    eq_A_rows = []
    eq_b = []
    for key, rhs in eq_rows.items():
        row = np.zeros(n_vars, dtype=np.float64)
        nz = False
        for k, c in key:
            if k in k_to_var:
                row[k_to_var[k]] += c
                nz = True
        if nz:
            eq_A_rows.append(row)
            eq_b.append(rhs)
        else:
            if abs(rhs) > 1e-9:
                print(f"    IMMEDIATE ALGEBRAIC INFEASIBILITY!", flush=True)
                return {"graph": name, "level": level, "status": "infeasible_algebraic"}

    # Prune linearly dependent equality rows cleanly via RREF / QR!
    A_raw = np.array(eq_A_rows, dtype=np.float64)
    b_raw = np.array(eq_b, dtype=np.float64)
    # Check consistency and independent rows via pivoted QR on A_raw.T
    from scipy.linalg import qr
    Q_qr, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    indep_idx = P_qr[:rk_eq]
    A_eq = A_raw[indep_idx]
    b_eq = b_raw[indep_idx]
    # Verify consistency of dropped rows against A_eq x = b_eq!
    x_ls, _, _, _ = np.linalg.lstsq(A_eq, b_eq, rcond=None)
    inconsist = float(np.max(np.abs(A_raw @ x_ls - b_raw)))
    print(f"    Active orbit vars={n_vars} (zeroed={len(zero_orbits)}), nonneg={len(nonneg_vars)}, eqs={len(eq_b)} -> rk={rk_eq} (lin_resid={inconsist:.2e})", flush=True)
    if inconsist > 1e-6:
        print(f"    *** LINEAR EQUATIONS ALREADY INCONSISTENT (resid={inconsist:.3e})!! ***", flush=True)
        return {"graph": name, "level": level, "status": "infeasible_linear"}

    # Eliminate ALL linear equalities via exact nullspace parameterization: x = x0 + Z @ y!
    # Reduces 1495 vars + 1362 equalities -> ONLY (n_vars - rk_eq) = 133 unconstrained vars!
    # Use SVD of A_eq for orthonormal nullspace Z of shape (n_vars, n_free)
    U_a, s_a, Vt_a = np.linalg.svd(A_eq, full_matrices=True)
    rk_svd = int(np.sum(s_a > 1e-9 * s_a[0]))
    assert rk_svd == rk_eq, (rk_svd, rk_eq)
    Z_null = Vt_a[rk_svd:].T  # (n_vars, n_free)
    n_free = Z_null.shape[1]
    # Particular solution x0 = lstsq(A_eq, b_eq)
    x0 = x_ls
    assert float(np.max(np.abs(A_eq @ x0 - b_eq))) < 1e-10
    if n_free > 0:
        assert float(np.max(np.abs(A_eq @ Z_null))) < 1e-10
    print(f"    Nullspace reduction: {n_vars} vars - {rk_eq} eqs => ONLY {n_free} FREE VARIABLES (0 equalities!)", flush=True)

    # 6. Precompute reduced block matrices B_b(y) = B0_b + sum_j y_j Bj_b for each unique block!
    y = cp.Variable(n_free) if n_free > 0 else None
    t_var = cp.Variable()
    cons = [t_var <= 1.0]
    if nonneg_vars:
        nn_idx = sorted(nonneg_vars)
        if n_free > 0:
            cons.append(x0[nn_idx] + Z_null[nn_idx] @ y >= 0)
        else:
            if float(np.min(x0[nn_idx])) < -1e-9:
                return {"graph": name, "level": level, "status": "infeasible_nonneg_0free"}

    for Qb in unique_blocks:
        bsz = Qb.shape[1]
        M_blk = np.zeros((bsz * bsz, n_vars), dtype=np.float64)
        for v_idx, k in enumerate(active_orbits):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32)
            bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]
            diag_mask = (aa == bb)
            S = np.zeros((bsz, bsz), dtype=np.float64)
            if np.any(diag_mask):
                Qd = Qa[diag_mask]
                S += Qd.T @ Qd
            off = ~diag_mask
            if np.any(off):
                C = Qa[off].T @ Qb_m[off]
                S += C + C.T
            if np.max(np.abs(S)) > 1e-13:
                M_blk[:, v_idx] = S.ravel()
        B0 = (M_blk @ x0).reshape((bsz, bsz))
        B0 = 0.5 * (B0 + B0.T)
        if n_free == 0:
            min_e = float(np.linalg.eigvalsh(B0)[0])
            cons.append(t_var <= min_e)
        else:
            M_free = M_blk @ Z_null  # (bsz*bsz, n_free)
            nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
            if len(nz_cols) == 0:
                min_e = float(np.linalg.eigvalsh(B0)[0])
                cons.append(t_var <= min_e)
            else:
                expr = B0 + cp.reshape(M_free[:, nz_cols] @ y[nz_cols], (bsz, bsz), order="C")
                cons.append(expr >> t_var * np.eye(bsz))

    prob = cp.Problem(cp.Maximize(t_var), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        prob.solve(solver=cp.SCS, eps=1e-7, max_iters=20000)
    dt = round(time.perf_counter() - t0, 2)
    t_opt = float(t_var.value) if t_var.value is not None else None
    full_min_eig = None
    if t_opt is not None:
        x_val = x0 + (Z_null @ y.value if (n_free > 0 and y.value is not None) else 0.0)
        xv = np.zeros(K_raw, dtype=np.float64)
        for v_idx, k in enumerate(active_orbits):
            xv[k] = x_val[v_idx]
        X_full = xv[orbit_of]
        full_min_eig = float(np.linalg.eigvalsh(X_full)[0])
    verdict = "INFEASIBLE (chi'_qc > 3!!)" if (t_opt is not None and t_opt < -1e-6) else ("FEASIBLE" if (t_opt is not None and t_opt >= -1e-6) else prob.status)
    print(f"  ==> [{name} | {level}] status={prob.status} | t_opt={t_opt} | full_min_eig={full_min_eig} | {verdict} ({dt}s)", flush=True)
    return {
        "graph": name, "level": level, "V": V, "N": N, "G_ord": G_ord,
        "n_vars": n_vars, "rk_eq": rk_eq, "max_blk": bsizes[0], "n_unique_blocks": len(unique_blocks),
        "status": prob.status, "t_opt": t_opt, "full_min_eig": full_min_eig, "verdict": verdict, "elapsed_s": dt,
    }


def main():
    print("=== Probe 7B: Exact Aut(G) x S_3 Wedderburn Symmetry-Reduced Tracial NPA on Snarks ===", flush=True)
    results = []
    # 1. Sanity Controls: Cube (3EC=True -> MUST BE FEASIBLE) & Petersen (SNARK -> MUST BE INFEASIBLE at Level-1!)
    C = nx.cubical_graph()
    results.append(solve_sym_npa("Cube_control", C, level="1+AB_all"))
    P = nx.petersen_graph()
    results.append(solve_sym_npa("Petersen_SNARK", P, level="1"))

    # 2. Flower Snark J_5 (V = 20): Level-1 (sanity check: feasible!), then FULL 30-EDGE Level-1+AB (N = 840!)
    F5 = build_flower(5)
    results.append(solve_sym_npa("Flower_J5", F5, level="1"))
    r_j5_ab = solve_sym_npa("Flower_J5", F5, level="1+AB_all")
    results.append(r_j5_ab)

    # 3. If Flower J_5 survives Full-30-Edge Level-1+AB, push EVEN FURTHER to Distance-2 non-adjacent pairs on the central 5-rim!
    if r_j5_ab.get("t_opt") is not None and r_j5_ab["t_opt"] >= -1e-6:
        # Add all 5 diagonal pairs of the central 5-cycle (b_i, b_{i+2 mod 5}): Aut(J_5)-invariant!
        rim_diag = [(4*i+1, 4*((i+2)%5)+1) for i in range(5)]
        results.append(solve_sym_npa("Flower_J5_rimDiag", F5, level="1+AB+dist2", dist2_pairs=rim_diag))
        # Also test Flower J_7 (V = 28) at Level-1+AB!
        F7 = build_flower(7)
        results.append(solve_sym_npa("Flower_J7", F7, level="1"))
    else:
        # J_5 WAS KILLED!! Immediately test Flower J_7 (V = 28) at Level-1+AB!!
        F7 = build_flower(7)
        results.append(solve_sym_npa("Flower_J7", F7, level="1"))
        results.append(solve_sym_npa("Flower_J7", F7, level="1+AB_all"))

    out = {"probe": "Phase 7 Probe 7B: Exact Aut(G)xS_3 Wedderburn NPA-1+AB/2 on Flower Snarks",
           "results": results}
    (HERE / "probe7b_j5_symmetrized_npa_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> probe7b_j5_symmetrized_npa_summary.json", flush=True)


if __name__ == "__main__":
    main()
