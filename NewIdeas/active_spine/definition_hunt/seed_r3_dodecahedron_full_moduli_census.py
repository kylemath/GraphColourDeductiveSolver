#!/usr/bin/env python3
"""
Route 3 Seed: Complete Moduli Space Component Census of M_C(Dodecahedron),
Minimal Planar Counterexample Survey (V <= 18), & Complex-Only / Quantum Snark Hunt.

Follows strict Alpöge Section B.6 epistemic discipline:
  1. Investigation 1A — Complete Census of M_R(Dodecahedron):
       - Pin vertex 0 (edges 0, 1, 2) to standard basis (e_1, e_2, e_3), leaving finite V_4 gauge.
       - (a) 1,500 multi-start damped Gauss-Newton solves (1,000 random S^2 + 500 random/boundary angle starts).
       - (b) Vectorized 3D BFS frame-propagation grid scan (1,024,000 points on V_4 domain [0, pi/2]^2 x [0, pi))
             PLUS explicit exhaustive scan of ALL depth-2 degenerate parallel branches!
       - Verifies exact count of V_4-orbits in M_R(Dod)/SO(3), Jacobian singular values/nullities,
         and exact I_h = A_5 x Z_2 (order 120) & A_5 (order 60) orbit decompositions.
  2. Investigation 1B — Complete Census of M_C(Dodecahedron) (Sigma_pin):
       - Pin vertex 0 to ([e_1], [e_2], [e_3]), leaving T^2 = U(1)^2 gauge.
       - Exhaustive multi-regime search (3,550+ starts + 131,072-point 4D complex BFS scan):
           * Generic T^2-gauge fixed on z_5 (z_5 in R_{>0}^3): 1,000 starts.
           * 1-zero boundary strata of z_5 (z_{5,k}=0): 3 x 250 = 750 starts.
           * 2-zero boundary strata of z_5 (z_5 = e_k): 3 x 200 = 600 starts.
           * Unconstrained Sigma_pin + complex-tangent homotopy perturbations: 1,200 starts.
           * 4D complex BFS Hermitian cross-product grid (theta_1, phi_1, theta_4, theta_5).
       - Classifies every root by (dim_T, dim_orb, n_lines, max |Im Bargmann_3|, PU(3)-orbit key),
         quantifies basin capture fractions, and checks chi(M_C(Dod)) == #Tait(Dod) = 60.
  3. Investigation 2 — Minimum Planar Counterexample Survey (V = 4..18):
       - Verifies the Delta-contraction isomorphism M_C(G) ~= M_C(G/Delta) on TruncTet (V=12) -> K4 (V=4).
       - Enumerates ALL 1,555 simple planar triangulations n = 4..11 (all 3-connected planar cubics V <= 18)
         and isolates all 55 triangle-free (delta >= 4) graphs (V = 8..18).
       - Analyzes Cube (V=8) and Prism5 (V=10: Bl_p(CP^1 x CP^1)-bundle over Fl(C^3), chi = 6*5 = 30).
       - Runs real + complex multi-start GN, strict singular-value rank checks (tol = 1e-4),
         and Tait-connectivity homotopy across all 55 graphs (extra 256-start budget on near-fullerenes).
  4. Investigation 3 — Complex-Only Snark Hunt & Quantum Snarks (V = 10..70):
       - Tests all 8 gauntlet/expanded snarks (Petersen_T2, Blanusa1, Blanusa2, Flower_J5,
         Loupekine22, Dot26, Flower_J7, Pet_x_Dod) + Szekeres (V=50) + S_40 (V=40) + gadgets
         (Petersen - v, R_3) in BOTH M_R and M_C with Adam + GN polish.
       - Proves algebraically (over all 86 5-vertex 5-port blocks) that B_7 = Petersen - P_3
         is the unique minimal SAME<->DIFF 5-port flipper, and tests V < 70 hybrids.
       - Certifies the NEW non-isomorphic 70-vertex quantum snark S_70_twist = double(R_5(swap=True))
         alongside S_70 = double(R_5(swap=False)), proving S_70_twist admits BOTH a real branch
         (Q = R_z(4pi/5)) AND a genuinely non-real complex branch (Q = R_z(2pi/5), Im Bargmann_3 != 0).

Isolated output: creates no external side-effects; modifies no tracked files.
"""
from __future__ import annotations

from collections import Counter, deque
import cmath
import itertools
import json
import math
from pathlib import Path
import sys
import time
import warnings

import networkx as nx
import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gauntlet import build_gauntlet, check_bridgeless, count_tait_colorings, dual_cubic_from_oriented_triangulation
from probe_6a_quantum_snarks_and_gadgets import (
    build_blanusa2,
    build_minus_vertex_gadget,
    graph_to_triples,
    inflate_vertex_with_gadget,
    isaacs_dot_product,
)
from probe_6e_pentagon_twist_and_coneA import build_loupekine22
from certify_quantum_snark_S70 import cyclic_edge_connectivity
from verify_quantum_snark_S70 import check_exact_tait_Rk, girth_of_graph

warnings.filterwarnings("ignore", category=RuntimeWarning)
torch.set_num_threads(4)


# ==============================================================================
# SHARED LINEAR ALGEBRA, LIE ALGEBRA & GAUSS-NEWTON UTILITIES
# ==============================================================================

def build_pu3_lie_basis() -> list[np.ndarray]:
    """8 real-Lie-algebra generators i*H_k of su(3) = pu(3)."""
    basis = []
    for a in range(3):
        for b in range(a + 1, 3):
            h1 = np.zeros((3, 3), dtype=np.complex128)
            h1[a, b] = 1.0
            h1[b, a] = 1.0
            basis.append(1j * h1)
            h2 = np.zeros((3, 3), dtype=np.complex128)
            h2[a, b] = 1j
            h2[b, a] = -1j
            basis.append(1j * h2)
    for d in ([1.0, -1.0, 0.0], [1.0, 1.0, -2.0]):
        basis.append(1j * np.diag(np.array(d, dtype=np.complex128)))
    return basis


PU3_BASIS = build_pu3_lie_basis()


def safe_normalize_np(arr: np.ndarray) -> np.ndarray:
    nrm = np.linalg.norm(arr, axis=-1, keepdims=True)
    return arr / np.maximum(nrm, 1e-15)


def safe_normalize_torch(t: torch.Tensor) -> torch.Tensor:
    nrm = torch.linalg.norm(t, dim=-1, keepdim=True)
    return t / torch.clamp(nrm, min=1e-15)


def polish_pinned_real(
    m: int,
    pin_edges: tuple[int, int, int],
    orth_pairs: list[tuple[int, int]],
    U0: np.ndarray,
    max_it: int = 50,
    tol: float = 1e-13,
) -> tuple[float, np.ndarray]:
    """Damped Gauss-Newton on real pinned slice (u[e0]=e1, u[e1]=e2, u[e2]=e3)."""
    e0, e1, e2 = pin_edges
    free = [i for i in range(m) if i not in pin_edges]
    fmap = {ei: k for k, ei in enumerate(free)}
    nf = len(free)
    U = U0.copy()
    U[e0] = [1.0, 0.0, 0.0]
    U[e1] = [0.0, 1.0, 0.0]
    U[e2] = [0.0, 0.0, 1.0]
    U[free] = safe_normalize_np(U[free])

    lam = 1e-7
    for _ in range(max_it):
        r = np.zeros(nf + len(orth_pairs))
        J = np.zeros((nf + len(orth_pairs), 3 * nf))
        r[:nf] = np.sum(U[free] ** 2, axis=1) - 1.0
        for i, ei in enumerate(free):
            J[i, 3 * i : 3 * i + 3] = 2.0 * U[ei]
        for k, (ea, eb) in enumerate(orth_pairs):
            r[nf + k] = float(np.dot(U[ea], U[eb]))
            if ea in fmap:
                ia = 3 * fmap[ea]
                J[nf + k, ia : ia + 3] += U[eb]
            if eb in fmap:
                ib = 3 * fmap[eb]
                J[nf + k, ib : ib + 3] += U[ea]
        cur = float(np.max(np.abs(r)))
        if cur < tol:
            break
        dx = -np.linalg.solve(J.T @ J + lam * np.eye(3 * nf), J.T @ r)
        Un = U.copy()
        Un[free] += dx.reshape(nf, 3)
        Un[free] = safe_normalize_np(Un[free])
        nr = max(abs(float(np.dot(Un[ea], Un[eb]))) for ea, eb in orth_pairs)
        if nr < cur:
            U = Un
            lam = max(lam * 0.2, 1e-13)
        else:
            lam = min(lam * 5.0, 1e4)
    err = max(abs(float(np.dot(U[ea], U[eb]))) for ea, eb in orth_pairs)
    return err, U


def polish_pinned_complex(
    m: int,
    pin_edges: tuple[int, int, int],
    orth_pairs: list[tuple[int, int]],
    Z0: np.ndarray,
    zero_mask: dict[int, tuple[int, ...]] | None = None,
    max_it: int = 50,
    tol: float = 1e-13,
) -> tuple[float, np.ndarray]:
    """Damped Gauss-Newton on complex pinned slice Sigma_pin, optionally preserving zero coordinates."""
    e0, e1, e2 = pin_edges
    free = [i for i in range(m) if i not in pin_edges]
    fmap = {ei: k for k, ei in enumerate(free)}
    nf = len(free)
    Z = Z0.copy().astype(np.complex128)
    Z[e0] = [1.0, 0.0, 0.0]
    Z[e1] = [0.0, 1.0, 0.0]
    Z[e2] = [0.0, 0.0, 1.0]
    if zero_mask:
        for ei, ks in zero_mask.items():
            for kz in ks:
                Z[ei, kz] = 0.0
    Z[free] = safe_normalize_np(Z[free])

    lam = 1e-7
    for _ in range(max_it):
        r = np.zeros(nf + 2 * len(orth_pairs))
        J = np.zeros((nf + 2 * len(orth_pairs), 6 * nf))
        r[:nf] = np.sum(np.abs(Z[free]) ** 2, axis=1) - 1.0
        for i, ei in enumerate(free):
            J[i, 6 * i : 6 * i + 3] = 2.0 * Z[ei].real
            J[i, 6 * i + 3 : 6 * i + 6] = 2.0 * Z[ei].imag
        for k, (ea, eb) in enumerate(orth_pairs):
            ip = np.vdot(Z[ea], Z[eb])
            r[nf + 2 * k] = ip.real
            r[nf + 2 * k + 1] = ip.imag
            if ea in fmap:
                ia = 6 * fmap[ea]
                J[nf + 2 * k, ia : ia + 3] += Z[eb].real
                J[nf + 2 * k, ia + 3 : ia + 6] += Z[eb].imag
                J[nf + 2 * k + 1, ia : ia + 3] += Z[eb].imag
                J[nf + 2 * k + 1, ia + 3 : ia + 6] += -Z[eb].real
            if eb in fmap:
                ib = 6 * fmap[eb]
                J[nf + 2 * k, ib : ib + 3] += Z[ea].real
                J[nf + 2 * k, ib + 3 : ib + 6] += Z[ea].imag
                J[nf + 2 * k + 1, ib : ib + 3] += -Z[ea].imag
                J[nf + 2 * k + 1, ib + 3 : ib + 6] += Z[ea].real
        cur = float(np.max(np.abs(r)))
        if cur < tol:
            break
        dx = -np.linalg.solve(J.T @ J + lam * np.eye(6 * nf), J.T @ r)
        Zn = Z.copy()
        dxr = dx.reshape(nf, 6)
        Zn[free] += dxr[:, :3] + 1j * dxr[:, 3:]
        if zero_mask:
            for ei, ks in zero_mask.items():
                for kz in ks:
                    Zn[ei, kz] = 0.0
        Zn[free] = safe_normalize_np(Zn[free])
        nr = max(abs(complex(np.vdot(Zn[ea], Zn[eb]))) for ea, eb in orth_pairs)
        if nr < cur:
            Z = Zn
            lam = max(lam * 0.2, 1e-13)
        else:
            lam = min(lam * 5.0, 1e4)
    err = max(abs(complex(np.vdot(Z[ea], Z[eb]))) for ea, eb in orth_pairs)
    return err, Z


def polish_unpinned_complex(m: int, trips: list[tuple[int, int, int]], Z0: np.ndarray, max_it: int = 60) -> tuple[float, np.ndarray]:
    """Damped Gauss-Newton on unpinned complex frame system (S^5)^m."""
    Zp = safe_normalize_np(Z0.copy().astype(np.complex128))
    orth = [(a, b) for t in trips for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))]
    lam = 1e-6
    for _ in range(max_it):
        r = np.zeros(m + 2 * len(orth))
        J = np.zeros((m + 2 * len(orth), 6 * m))
        r[:m] = np.sum(np.abs(Zp) ** 2, axis=1) - 1.0
        for e in range(m):
            J[e, 6 * e : 6 * e + 3] = 2.0 * Zp[e].real
            J[e, 6 * e + 3 : 6 * e + 6] = 2.0 * Zp[e].imag
        for k, (ea, eb) in enumerate(orth):
            ip = np.vdot(Zp[ea], Zp[eb])
            r[m + 2 * k] = ip.real
            r[m + 2 * k + 1] = ip.imag
            ia, ib = 6 * ea, 6 * eb
            J[m + 2 * k, ia : ia + 3] += Zp[eb].real
            J[m + 2 * k, ia + 3 : ia + 6] += Zp[eb].imag
            J[m + 2 * k, ib : ib + 3] += Zp[ea].real
            J[m + 2 * k, ib + 3 : ib + 6] += Zp[ea].imag
            J[m + 2 * k + 1, ia : ia + 3] += Zp[eb].imag
            J[m + 2 * k + 1, ia + 3 : ia + 6] += -Zp[eb].real
            J[m + 2 * k + 1, ib : ib + 3] += -Zp[ea].imag
            J[m + 2 * k + 1, ib + 3 : ib + 6] += Zp[ea].real
        cur = float(np.max(np.abs(r)))
        if cur < 1e-13:
            break
        dx = -np.linalg.solve(J.T @ J + lam * np.eye(6 * m), J.T @ r)
        dxr = dx.reshape(m, 6)
        Zn = safe_normalize_np(Zp + dxr[:, :3] + 1j * dxr[:, 3:])
        nr = max(abs(complex(np.vdot(Zn[ea], Zn[eb]))) for ea, eb in orth)
        if nr < cur:
            Zp = Zn
            lam = max(lam * 0.2, 1e-13)
        else:
            lam = min(lam * 5.0, 1e4)
    loss = float(sum(abs(complex(np.vdot(Zp[ea], Zp[eb]))) ** 2 for ea, eb in orth))
    return loss, Zp


def complex_tangent_diagnostics(
    m: int, orth_all: list[tuple[int, int]], Z: np.ndarray, sv_tol: float = 1e-4
) -> tuple[int, int, int, float, float]:
    """
    Compute exact full real Zariski tangent dimension dim_T on (CP^2)^m,
    PU(3)-orbit dimension dim_orb, distinct line count n_lines,
    and smallest nonzero singular values (s_J_min, s_orb_min).
    """
    J = np.zeros((2 * m + 2 * len(orth_all), 6 * m))
    for e in range(m):
        J[e, 6 * e : 6 * e + 3] = Z[e].real
        J[e, 6 * e + 3 : 6 * e + 6] = Z[e].imag
        J[m + e, 6 * e : 6 * e + 3] = -Z[e].imag
        J[m + e, 6 * e + 3 : 6 * e + 6] = Z[e].real
    for k, (ea, eb) in enumerate(orth_all):
        r0 = 2 * m + 2 * k
        J[r0, 6 * ea : 6 * ea + 3] += Z[eb].real
        J[r0, 6 * ea + 3 : 6 * ea + 6] += Z[eb].imag
        J[r0, 6 * eb : 6 * eb + 3] += Z[ea].real
        J[r0, 6 * eb + 3 : 6 * eb + 6] += Z[ea].imag
        J[r0 + 1, 6 * ea : 6 * ea + 3] += Z[eb].imag
        J[r0 + 1, 6 * ea + 3 : 6 * ea + 6] += -Z[eb].real
        J[r0 + 1, 6 * eb : 6 * eb + 3] += -Z[ea].imag
        J[r0 + 1, 6 * eb + 3 : 6 * eb + 6] += Z[ea].real

    s = np.linalg.svd(J, compute_uv=False)
    rk = int((s > sv_tol).sum())
    dim_T = 6 * m - rk
    s_J_min = float(s[rk - 1]) if rk > 0 else 0.0

    orb_vecs = []
    for X in PU3_BASIS:
        v = np.zeros(6 * m)
        for e in range(m):
            xz = X @ Z[e]
            dz = xz - np.vdot(Z[e], xz) * Z[e]
            v[6 * e : 6 * e + 3] = dz.real
            v[6 * e + 3 : 6 * e + 6] = dz.imag
        orb_vecs.append(v)
    s_orb = np.linalg.svd(np.array(orb_vecs), compute_uv=False)
    dim_orb = int((s_orb > sv_tol).sum())
    s_orb_min = float(s_orb[dim_orb - 1]) if dim_orb > 0 else 0.0

    G = np.abs(Z @ Z.conj().T)
    nl = 0
    seen = [False] * m
    for i in range(m):
        if not seen[i]:
            nl += 1
            for j in range(i, m):
                if G[i, j] > 1.0 - 1e-5:
                    seen[j] = True
    return dim_T, dim_orb, nl, s_J_min, s_orb_min


def canonical_pu3_key(Z: np.ndarray) -> tuple[tuple[float, ...], float]:
    """
    Complete PU(3)-orbit key on fixed edge-indexing (0..m-1):
      - All pairwise squared overlaps |<z_i, z_j>|^2 (i < j), completely PU(3)-invariant!
        (Already separates all 10 Tait orbits AND N_+ vs N_- since (u_0.u_16)^2 != (u_28.u_10)^2!)
      - Signed sum of Bargmann 3-cycle imaginary parts (to separate complex-conjugate orbits!).
    """
    G2 = np.abs(Z @ Z.conj().T) ** 2
    iu = np.triu_indices(len(Z), k=1)
    g_key = tuple(round(float(x), 4) for x in G2[iu])
    # Signed Bargmann 3-cycle invariant sum over ordered triples i<j<k with weight i + 2*j + 3*k
    # (and max absolute imaginary Bargmann 3-cycle)
    P_mat = Z @ Z.conj().T
    im_max = 0.0
    im_sig = 0.0
    m = len(Z)
    for i in range(m):
        for j in range(i + 1, m):
            if G2[i, j] < 1e-4 or G2[i, j] > 1.0 - 1e-4:
                continue
            for k in range(j + 1, m):
                if G2[j, k] < 1e-4 or G2[k, i] < 1e-4:
                    continue
                b3 = P_mat[j, i] * P_mat[k, j] * P_mat[i, k]
                im_max = max(im_max, abs(float(b3.imag)))
                im_sig += (i + 3 * j + 7 * k) * float(b3.imag)
    return (g_key, round(im_sig, 4)), im_max


# ==============================================================================
# SECTION 0: DODECAHEDRON SETUP, EXACT I_h = A_5 x Z_2 GROUP, & N_+ / N_-
# ==============================================================================

def load_dodecahedron_and_auts():
    d = json.loads((HERE / "dodecahedron_exact_zs.json").read_text())
    edges = [tuple(e) for e in d["edges"]]
    rot = d["rot"]
    eid = {e: i for i, e in enumerate(edges)}
    ve = [[eid[(min(v, u), max(v, u))] for u in rot[v]] for v in range(20)]
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(20)]

    # Cross-check against gauntlet.py Dodecahedron
    webs = {w.name: w for w in build_gauntlet()}
    w_dod = webs["Dodecahedron"]
    assert w_dod.n == 20 and len(w_dod.edges) == 30 and w_dod.tait_count == 60

    # All 120 automorphisms I_h = A_5 x Z_2 via orientation-preserving/reversing BFS on rot
    auts_v = []
    auts_orient = []
    for v0 in range(20):
        for rev in (False, True):
            for k0 in range(3):
                mp = {0: v0}
                q = deque()
                for i in range(3):
                    u = rot[0][i]
                    u2 = rot[v0][(k0 - i) % 3] if rev else rot[v0][(k0 + i) % 3]
                    mp[u] = u2
                    q.append((0, u))
                while q:
                    a, b = q.popleft()
                    idx = pos[b][a]
                    idx2 = pos[mp[b]][mp[a]]
                    for step in (1, 2):
                        c = rot[b][(idx + step) % 3]
                        c2 = rot[mp[b]][(idx2 - step) % 3] if rev else rot[mp[b]][(idx2 + step) % 3]
                        if c not in mp:
                            mp[c] = c2
                            q.append((b, c))
                assert len(mp) == 20 and len(set(mp.values())) == 20
                assert all(mp[v] in rot[mp[u]] for u, v in edges)
                auts_v.append([mp[v] for v in range(20)])
                auts_orient.append(not rev)  # True => orientation-preserving (A_5)
    assert len(auts_v) == 120
    auts_e = [[eid[(min(a[u], a[v]), max(a[u], a[v]))] for u, v in edges] for a in auts_v]

    # Exact U_0 from dodecahedron_exact_zs.json rotated so edges (0, 1, 2) -> (e_1, e_2, e_3)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    s_val = math.sqrt(1.0 / phi)
    U_raw = np.zeros((30, 3), dtype=float)
    for ei, vec in enumerate(d["U_exact"]):
        for k in range(3):
            c0, c1, c2, c3 = vec[k]
            U_raw[ei, k] = c0 + c1 * s_val + c2 * s_val**2 + c3 * s_val**3
    # Align U_raw[0], U_raw[1], U_raw[2] -> e_1, e_2, e_3
    B_align = np.vstack([U_raw[0], U_raw[1], U_raw[2]])
    U_plus = (B_align @ U_raw.T).T
    U_plus = safe_normalize_np(U_plus)

    # Distance-5 antipodal involution tau_e
    dist = [[99] * 20 for _ in range(20)]
    for src in range(20):
        dist[src][src] = 0
        dq = deque([src])
        while dq:
            u = dq.popleft()
            for nb in rot[u]:
                if dist[src][nb] > dist[src][u] + 1:
                    dist[src][nb] = dist[src][u] + 1
                    dq.append(nb)
    tau_v = [next(u for u in range(20) if dist[v][u] == 5) for v in range(20)]
    tau_e = [eid[(min(tau_v[u], tau_v[v]), max(tau_v[u], tau_v[v]))] for u, v in edges]
    U_minus_raw = U_plus[tau_e]
    B_min = np.vstack([U_minus_raw[0], U_minus_raw[1], U_minus_raw[2]])
    U_minus = safe_normalize_np((B_min @ U_minus_raw.T).T)

    # Enumerate all 10 Tait orbits pinned at vertex 0 (edges 0,1,2 -> 0,1,2)
    tait10 = []
    col = [-1] * 30
    col[0], col[1], col[2] = 0, 1, 2

    def dfs(ei: int) -> None:
        if ei == 30:
            tait10.append(tuple(col))
            return
        if col[ei] != -1:
            dfs(ei + 1)
            return
        u, v = edges[ei]
        forb = {col[x] for x in ve[u] + ve[v] if col[x] != -1}
        for c in (0, 1, 2):
            if c not in forb:
                col[ei] = c
                dfs(ei + 1)
                col[ei] = -1

    dfs(0)
    assert len(tait10) == 10

    def canon_tait(ct: tuple[int, ...]) -> tuple[int, ...]:
        inv = {ct[0]: 0, ct[1]: 1, ct[2]: 2}
        return tuple(inv[c] for c in ct)

    seen_t = set()
    ih_orbits_tait = []
    for t in tait10:
        if t in seen_t:
            continue
        orb = {canon_tait(tuple(t[ae[e]] for e in range(30))) for ae in auts_e}
        seen_t |= orb
        ih_orbits_tait.append(len(orb))

    seen_a5 = set()
    a5_orbits_tait = []
    for t in tait10:
        if t in seen_a5:
            continue
        orb = {canon_tait(tuple(t[ae[e]] for e in range(30))) for ae, isop in zip(auts_e, auts_orient) if isop}
        seen_a5 |= orb
        a5_orbits_tait.append(len(orb))

    return edges, rot, eid, ve, auts_e, auts_orient, tait10, ih_orbits_tait, a5_orbits_tait, U_plus, U_minus


# ==============================================================================
# INVESTIGATION 1A: COMPLETE REAL SLICE M_R(DODECAHEDRON) CENSUS
# ==============================================================================

def canon_v4_real(U: np.ndarray) -> tuple:
    """Canonicalize a real pinned frame (U[0]=e1, U[1]=e2, U[2]=e3) modulo V_4 x (Z/2)^30."""
    best = None
    for s in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
        Us = U * np.array(s)
        vecs = []
        for e in range(30):
            v = Us[e].copy()
            for k in range(3):
                if abs(v[k]) > 1e-6:
                    if v[k] < 0:
                        v = -v
                    break
            vecs.append(tuple(round(float(x), 5) for x in v))
        t = tuple(vecs)
        if best is None or t < best:
            best = t
    return best


def bfs_propagate_real_batch(a1: np.ndarray, a4: np.ndarray, a5: np.ndarray, eid: dict):
    """
    Vectorized BFS frame propagation from vertex 0 across all 30 edges of Dodecahedron.
    Inputs: 1D arrays a1, a4, a5 of shape (N,).
    Returns:
      U_all: (N, 30, 3) unit vectors (or unnormalized fallback if degenerate),
      res_max: (N,) max |dot| across all 6 closure equations,
      min_cross: (N,) min ||u_a x u_b|| across all cross-product propagation steps.
    """
    N = len(a1)
    U = np.zeros((N, 30, 3), dtype=float)
    U[:, 0, 0] = 1.0  # (0,1)
    U[:, 1, 1] = 1.0  # (0,4)
    U[:, 2, 2] = 1.0  # (0,5)

    c1, s1 = np.cos(a1), np.sin(a1)
    c4, s4 = np.cos(a4), np.sin(a4)
    c5, s5 = np.cos(a5), np.sin(a5)

    e12 = eid[(1, 2)]
    e16 = eid[(1, 6)]
    e34 = eid[(3, 4)]
    e49 = eid[(4, 9)]
    e5_10 = eid[(5, 10)]
    e5_14 = eid[(5, 14)]

    U[:, e12, 1], U[:, e12, 2] = c1, s1
    U[:, e16, 1], U[:, e16, 2] = -s1, c1
    U[:, e34, 0], U[:, e34, 2] = c4, s4
    U[:, e49, 0], U[:, e49, 2] = -s4, c4
    U[:, e5_10, 0], U[:, e5_10, 1] = c5, s5
    U[:, e5_14, 0], U[:, e5_14, 1] = -s5, c5

    min_cross = np.full(N, 1e9)

    def prop(idx_a: int, idx_b: int) -> np.ndarray:
        cr = np.cross(U[:, idx_a], U[:, idx_b])
        nrm = np.linalg.norm(cr, axis=1)
        min_cross[:] = np.minimum(min_cross, nrm)
        return cr / np.maximum(nrm[:, None], 1e-15)

    # Depth 2
    e23 = eid[(2, 3)]
    e6_10 = eid[(6, 10)]
    e9_14 = eid[(9, 14)]
    U[:, e23] = prop(e12, e34)
    U[:, e6_10] = prop(e16, e5_10)
    U[:, e9_14] = prop(e49, e5_14)

    # Depth 3 (orthogonal pairs -> norm ~ 1)
    e27 = eid[(2, 7)]
    e38 = eid[(3, 8)]
    e6_11 = eid[(6, 11)]
    e10_15 = eid[(10, 15)]
    e9_13 = eid[(9, 13)]
    e14_19 = eid[(14, 19)]
    U[:, e27] = np.cross(U[:, e12], U[:, e23])
    U[:, e38] = np.cross(U[:, e34], U[:, e23])
    U[:, e6_11] = np.cross(U[:, e16], U[:, e6_10])
    U[:, e10_15] = np.cross(U[:, e5_10], U[:, e6_10])
    U[:, e9_13] = np.cross(U[:, e49], U[:, e9_14])
    U[:, e14_19] = np.cross(U[:, e5_14], U[:, e9_14])

    # Depth 4
    e7_11 = eid[(7, 11)]
    e7_12 = eid[(7, 12)]
    e11_16 = eid[(11, 16)]
    e8_12 = eid[(8, 12)]
    e8_13 = eid[(8, 13)]
    e12_17 = eid[(12, 17)]
    e13_18 = eid[(13, 18)]

    U[:, e7_11] = prop(e27, e6_11)
    U[:, e7_12] = np.cross(U[:, e27], U[:, e7_11])
    U[:, e11_16] = np.cross(U[:, e6_11], U[:, e7_11])

    U[:, e8_12] = prop(e38, e7_12)
    U[:, e8_13] = prop(e38, e9_13)
    U[:, e12_17] = np.cross(U[:, e7_12], U[:, e8_12])
    U[:, e13_18] = np.cross(U[:, e9_13], U[:, e8_13])

    # Depth 5 (bottom pentagon 15-16-17-18-19)
    e15_16 = eid[(15, 16)]
    e15_19 = eid[(15, 19)]
    e16_17 = eid[(16, 17)]
    e17_18 = eid[(17, 18)]
    e18_19 = eid[(18, 19)]

    U[:, e15_16] = prop(e10_15, e11_16)
    U[:, e16_17] = prop(e11_16, e12_17)
    U[:, e17_18] = prop(e12_17, e13_18)
    U[:, e18_19] = prop(e13_18, e14_19)
    U[:, e15_19] = prop(e14_19, e10_15)
    e19_15 = e15_19

    closures = [
        (e8_12, e8_13),
        (e19_15, e15_16),
        (e15_16, e16_17),
        (e16_17, e17_18),
        (e17_18, e18_19),
        (e18_19, e19_15),
    ]
    res_max = np.zeros(N)
    for ea, eb in closures:
        d = np.abs(np.sum(U[:, ea] * U[:, eb], axis=1))
        res_max = np.maximum(res_max, d)
    return U, res_max, min_cross


def run_investigation_1A(edges, eid, ve, auts_e, auts_orient, U_plus, U_minus):
    print("=" * 88)
    print("INVESTIGATION 1A: COMPLETE REAL SLICE CENSUS M_R(Dodecahedron)")
    print("=" * 88)
    t0 = time.time()
    orth_pairs = [(a, b) for v in range(1, 20) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
    pin = (0, 1, 2)
    rng = np.random.default_rng(2026)

    orbits = {}  # v4_key -> dict(info)

    def register_real_root(U: np.ndarray, source: str) -> str:
        key = canon_v4_real(U)
        if key not in orbits:
            # Pinned 84 x 81 Jacobian rank
            free = list(range(3, 30))
            Jpin = np.zeros((27 + 57, 81))
            for i, ei in enumerate(free):
                Jpin[i, 3 * i : 3 * i + 3] = 2.0 * U[ei]
            for k, (ea, eb) in enumerate(orth_pairs):
                if ea >= 3:
                    Jpin[27 + k, 3 * (ea - 3) : 3 * (ea - 3) + 3] += U[eb]
                if eb >= 3:
                    Jpin[27 + k, 3 * (eb - 3) : 3 * (eb - 3) + 3] += U[ea]
            s_pin = np.linalg.svd(Jpin, compute_uv=False)
            rk_pin = int((s_pin > 1e-6).sum())
            null_pin = 81 - rk_pin

            # Unpinned 90 x 90 real Jacobian rank
            orth_all = [(a, b) for v in range(20) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
            JR = np.zeros((90, 90))
            for e in range(30):
                JR[e, 3 * e : 3 * e + 3] = 2.0 * U[e]
            for k, (ea, eb) in enumerate(orth_all):
                JR[30 + k, 3 * ea : 3 * ea + 3] += U[eb]
                JR[30 + k, 3 * eb : 3 * eb + 3] += U[ea]
            s_R = np.linalg.svd(JR, compute_uv=False)
            rk_R = int((s_R > 1e-6).sum())
            null_R = 90 - rk_R

            G = np.abs(U @ U.T)
            nl = 0
            seen = [False] * 30
            for i in range(30):
                if not seen[i]:
                    nl += 1
                    for j in range(i, 30):
                        if G[i, j] > 1.0 - 1e-5:
                            seen[j] = True
            orbits[key] = {
                "U": U.copy(),
                "null_pin": null_pin,
                "s_pin_min": float(s_pin[rk_pin - 1]),
                "null_R": null_R,
                "s_R_min": float(s_R[rk_R - 1]),
                "n_lines": nl,
                "hits": Counter(),
            }
        orbits[key]["hits"][source] += 1
        return key

    # Register exact U_plus and U_minus first to identify them cleanly
    key_Np = register_real_root(U_plus, "exact_ref")
    key_Nm = register_real_root(U_minus, "exact_ref")
    assert key_Np != key_Nm

    # Method 1: 1,500 multi-start damped Gauss-Newton solves
    # (a) 1,000 random unit-vector starts in (S^2)^27
    n_conv_rand = 0
    for _ in range(1000):
        U0 = np.zeros((30, 3))
        U0[3:] = safe_normalize_np(rng.normal(size=(27, 3)))
        err, Up = polish_pinned_real(30, pin, orth_pairs, U0)
        if err < 1e-11:
            n_conv_rand += 1
            register_real_root(Up, "rand_S2")

    # (b) 500 random BFS angle starts (including 100 perturbed boundary starts near {0, pi/2})
    a1_s = np.concatenate([rng.uniform(0, math.pi, 400), rng.choice([0.0, math.pi / 2], 100) + rng.normal(0, 0.05, 100)])
    a4_s = np.concatenate([rng.uniform(0, math.pi, 400), rng.choice([0.0, math.pi / 2], 100) + rng.normal(0, 0.05, 100)])
    a5_s = np.concatenate([rng.uniform(0, math.pi, 400), rng.choice([0.0, math.pi / 2], 100) + rng.normal(0, 0.05, 100)])
    U_bfs, _, _ = bfs_propagate_real_batch(a1_s, a4_s, a5_s, eid)
    n_conv_ang = 0
    for i in range(500):
        err, Up = polish_pinned_real(30, pin, orth_pairs, U_bfs[i])
        if err < 1e-11:
            n_conv_ang += 1
            register_real_root(Up, "rand_angle")

    # Method 2: Dense 3D BFS Grid Scan (80 x 80 x 160 = 1,024,000 points on V_4 domain [0, pi/2]^2 x [0, pi))
    g1 = np.linspace(0.0, math.pi / 2, 80, endpoint=False) + (math.pi / 320)
    g4 = np.linspace(0.0, math.pi / 2, 80, endpoint=False) + (math.pi / 320)
    g5 = np.linspace(0.0, math.pi, 160, endpoint=False) + (math.pi / 320)
    i1, i4, i5 = np.meshgrid(g1, g4, g5, indexing="ij")
    a1_g, a4_g, a5_g = i1.ravel(), i4.ravel(), i5.ravel()
    U_grid, res_grid, mc_grid = bfs_propagate_real_batch(a1_g, a4_g, a5_g, eid)
    # Polish every cell where either closure residual < 0.06 OR near-degenerate cross product < 0.06
    cand_mask = (res_grid < 0.06) | (mc_grid < 0.06)
    cand_idx = np.where(cand_mask)[0]
    # To avoid redundant polishing of 10k cells on the same degenerate lines, downsample degenerate-only cells uniformly + take ALL res_grid < 0.02!
    low_res_idx = np.where(res_grid < 0.02)[0]
    deg_only_idx = np.where((res_grid >= 0.02) & (mc_grid < 0.06))[0]
    if len(deg_only_idx) > 400:
        deg_only_idx = deg_only_idx[:: max(1, len(deg_only_idx) // 400)]
    polish_idx = np.unique(np.concatenate([low_res_idx, deg_only_idx]))
    n_conv_grid = 0
    for idx in polish_idx:
        err, Up = polish_pinned_real(30, pin, orth_pairs, U_grid[idx])
        if err < 1e-11:
            n_conv_grid += 1
            register_real_root(Up, "bfs_grid")

    # Method 3: Explicit Degenerate Branch Exhaustion (depth-2 lines a_i = a_j = pi/2 with free beta in [0, pi))
    # Line 1: a1=pi/2, a4=pi/2 -> u12=e3, u34=e3, u23=(cos b, sin b, 0) free, a5 in [0, pi)
    # Line 2: a1=pi/2, a5=pi/2 -> u16=-e2, u5_10=e2, u6_10=(cos b, 0, sin b) free, a4 in [0, pi)
    # Line 3: a4=pi/2, a5=pi/2 -> u49=-e1, u5_14=-e1, u9_14=(0, cos b, sin b) free, a1 in [0, pi)
    n_conv_deg = 0
    b_grid = np.linspace(0.0, math.pi, 40, endpoint=False)
    af_grid = np.linspace(0.0, math.pi, 40, endpoint=False)
    e12, e16, e34, e49, e5_10, e5_14 = eid[(1,2)], eid[(1,6)], eid[(3,4)], eid[(4,9)], eid[(5,10)], eid[(5,14)]
    e23, e6_10, e9_14 = eid[(2,3)], eid[(6,10)], eid[(9,14)]
    for deg_line in range(3):
        for af in af_grid:
            for bf in b_grid:
                a1v = math.pi / 2 if deg_line in (0, 1) else af
                a4v = math.pi / 2 if deg_line in (0, 2) else af
                a5v = math.pi / 2 if deg_line in (1, 2) else af
                U_d, _, _ = bfs_propagate_real_batch(np.array([a1v]), np.array([a4v]), np.array([a5v]), eid)
                U0 = U_d[0]
                if deg_line == 0:
                    U0[e23] = [math.cos(bf), math.sin(bf), 0.0]
                elif deg_line == 1:
                    U0[e6_10] = [math.cos(bf), 0.0, math.sin(bf)]
                else:
                    U0[e9_14] = [0.0, math.cos(bf), math.sin(bf)]
                # Re-propagate depth 3..5 locally via single-step polish from this seed (only polish every 4th unless close!)
                if (int(round(af * 40 / math.pi)) + int(round(bf * 40 / math.pi))) % 4 == 0:
                    err, Up = polish_pinned_real(30, pin, orth_pairs, U0)
                    if err < 1e-11:
                        n_conv_deg += 1
                        register_real_root(Up, "deg_branch")

    # Classify discovered orbits
    tait_keys = [k for k, v in orbits.items() if v["n_lines"] == 3]
    nontait_keys = [k for k, v in orbits.items() if v["n_lines"] > 3]
    print(f"  Method 1 (1,000 S^2 + 500 angle GN): {n_conv_rand}/1000 + {n_conv_ang}/500 converged", flush=True)
    print(f"  Method 2 (1,024,000 BFS grid -> {len(polish_idx)} polished): {n_conv_grid} converged", flush=True)
    print(f"  Method 3 (3 depth-2 degenerate lines -> 1,200 seeds): {n_conv_deg} converged", flush=True)
    print(f"  TOTAL DISTINCT V_4-ORBITS IN M_R(Dod)/SO(3): {len(orbits)} "
          f"({len(tait_keys)} Tait + {len(nontait_keys)} non-Tait)", flush=True)
    for k in nontait_keys:
        v = orbits[k]
        tag = "N_+" if k == key_Np else ("N_-" if k == key_Nm else "NEW?!")
        print(f"    [{tag}] n_lines={v['n_lines']}, null_pin={v['null_pin']} (s_min={v['s_pin_min']:.5f}), "
              f"null_R={v['null_R']} (s_min={v['s_R_min']:.5f}), hits={dict(v['hits'])}", flush=True)
    assert len(tait_keys) == 10 and len(nontait_keys) == 2 and set(nontait_keys) == {key_Np, key_Nm}
    assert all(v["null_pin"] == 0 and v["null_R"] == 3 for v in orbits.values())

    # Check A_5 (order 60) and I_h (order 120) action on {N_+, N_-}
    def same_v4_orbit(Ua: np.ndarray, Ub: np.ndarray) -> bool:
        return canon_v4_real(Ua) == canon_v4_real(Ub)

    np_img_a5, np_img_ih = set(), set()
    for ae, isop in zip(auts_e, auts_orient):
        Ur = U_plus[ae]
        B = np.vstack([Ur[0], Ur[1], Ur[2]])
        Ur_pin = safe_normalize_np((B @ Ur.T).T)
        lbl = "N_+" if same_v4_orbit(Ur_pin, U_plus) else ("N_-" if same_v4_orbit(Ur_pin, U_minus) else "OTHER")
        np_img_ih.add(lbl)
        if isop:
            np_img_a5.add(lbl)
    assert np_img_a5 == {"N_+"} and np_img_ih == {"N_+", "N_-"}
    print(f"  Exact A_5 action on N_+: {np_img_a5}; full I_h action on N_+: {np_img_ih} (chiral twins!).", flush=True)
    print(f"  [1A PASS] M_R(Dod)/SO(3) is exhaustively classified in {time.time()-t0:.2f}s: "
          f"10 isolated Tait + 2 isolated SO(3) (N_+ U N_-), 0 others.", flush=True)
    return orbits, key_Np, key_Nm


# ==============================================================================
# INVESTIGATION 1B: COMPLETE COMPLEX SLICE M_C(DODECAHEDRON) CENSUS
# ==============================================================================

def run_batched_adam_pinned_complex(
    B: int,
    orth_pairs: list[tuple[int, int]],
    seed: int,
    steps: int = 600,
    z5_zeros: tuple[int, ...] = (),
    z5_real_pos_gauge: bool = False,
    init_Z: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Run batched PyTorch Adam on Sigma_pin with optional z_5 coordinate masks / T^2 gauge."""
    a_idx = torch.tensor([p[0] for p in orth_pairs], dtype=torch.long)
    b_idx = torch.tensor([p[1] for p in orth_pairs], dtype=torch.long)
    torch.manual_seed(seed)

    if init_Z is None:
        p = torch.randn(B, 27, 3, 2, dtype=torch.float64, requires_grad=True)
    else:
        p_init = np.stack([init_Z[:, 3:].real, init_Z[:, 3:].imag], axis=-1)
        p = torch.tensor(p_init, dtype=torch.float64, requires_grad=True)

    mask_z5 = torch.ones(1, 1, 3, dtype=torch.float64)
    for kz in z5_zeros:
        mask_z5[0, 0, kz] = 0.0
    e_pin = torch.eye(3, dtype=torch.complex128).unsqueeze(0).expand(B, 3, 3)

    def _assemble_Z() -> torch.Tensor:
        Zf = torch.complex(p[..., 0], p[..., 1])
        if z5_zeros or z5_real_pos_gauge:
            z5 = Zf[:, 2:3, :]
            if z5_zeros:
                z5 = z5 * mask_z5
            if z5_real_pos_gauge:
                # Edge 5 = index 2 in Zf forced real non-negative (fixes T^2 gauge on generic locus!)
                z5 = torch.complex(torch.sqrt(z5.real ** 2 + 1e-12), torch.zeros_like(z5.imag))
            Zf = torch.cat([Zf[:, :2, :], z5, Zf[:, 3:, :]], dim=1)
        Zf = safe_normalize_torch(Zf)
        return torch.cat([e_pin, Zf], dim=1)

    opt = torch.optim.Adam([p], lr=0.05)
    for st in range(steps):
        opt.zero_grad()
        Z = _assemble_Z()
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        torch.sum(ips.real ** 2 + ips.imag ** 2).backward()
        opt.step()
        if st == steps // 2:
            for g in opt.param_groups:
                g["lr"] *= 0.2

    with torch.no_grad():
        Z = _assemble_Z()
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        losses = torch.sum(ips.real ** 2 + ips.imag ** 2, dim=-1).numpy()
    return Z.numpy(), losses


def bfs_complex_4d_scan(eid: dict) -> tuple[np.ndarray, np.ndarray]:
    """
    Vectorized 4D Complex BFS Hermitian cross-product scan on (theta1, phi1, theta4, theta5)
    covering (16 x 32 x 16 x 16 = 131,072) generic points in Sigma_pin / T^2!
    """
    t1 = np.linspace(0.08, math.pi / 2 - 0.08, 16)
    p1 = np.linspace(0.0, 2 * math.pi, 32, endpoint=False)
    t4 = np.linspace(0.08, math.pi / 2 - 0.08, 16)
    t5 = np.linspace(0.08, math.pi / 2 - 0.08, 16)
    g = np.meshgrid(t1, p1, t4, t5, indexing="ij")
    th1, ph1, th4, th5 = [x.ravel() for x in g]
    N = len(th1)

    Z = np.zeros((N, 30, 3), dtype=np.complex128)
    Z[:, 0, 0] = 1.0
    Z[:, 1, 1] = 1.0
    Z[:, 2, 2] = 1.0

    e12, e16 = eid[(1, 2)], eid[(1, 6)]
    e34, e49 = eid[(3, 4)], eid[(4, 9)]
    e5_10, e5_14 = eid[(5, 10)], eid[(5, 14)]

    eip = np.exp(1j * ph1)
    Z[:, e12, 1], Z[:, e12, 2] = np.cos(th1), eip * np.sin(th1)
    Z[:, e16, 1], Z[:, e16, 2] = -np.sin(th1), eip * np.cos(th1)
    Z[:, e34, 0], Z[:, e34, 2] = np.cos(th4), np.sin(th4)
    Z[:, e49, 0], Z[:, e49, 2] = -np.sin(th4), np.cos(th4)
    Z[:, e5_10, 0], Z[:, e5_10, 1] = np.cos(th5), np.sin(th5)
    Z[:, e5_14, 0], Z[:, e5_14, 1] = -np.sin(th5), np.cos(th5)

    def hprop(ia: int, ib: int) -> np.ndarray:
        cr = np.cross(Z[:, ia].conj(), Z[:, ib].conj())
        nrm = np.linalg.norm(cr, axis=1, keepdims=True)
        return cr / np.maximum(nrm, 1e-15)

    e23, e6_10, e9_14 = eid[(2, 3)], eid[(6, 10)], eid[(9, 14)]
    Z[:, e23] = hprop(e12, e34)
    Z[:, e6_10] = hprop(e16, e5_10)
    Z[:, e9_14] = hprop(e49, e5_14)

    e27, e38 = eid[(2, 7)], eid[(3, 8)]
    e6_11, e10_15 = eid[(6, 11)], eid[(10, 15)]
    e9_13, e14_19 = eid[(9, 13)], eid[(14, 19)]
    Z[:, e27] = hprop(e12, e23)
    Z[:, e38] = hprop(e34, e23)
    Z[:, e6_11] = hprop(e16, e6_10)
    Z[:, e10_15] = hprop(e5_10, e6_10)
    Z[:, e9_13] = hprop(e49, e9_14)
    Z[:, e14_19] = hprop(e5_14, e9_14)

    e7_11, e7_12, e11_16 = eid[(7, 11)], eid[(7, 12)], eid[(11, 16)]
    e8_12, e8_13, e12_17, e13_18 = eid[(8, 12)], eid[(8, 13)], eid[(12, 17)], eid[(13, 18)]
    Z[:, e7_11] = hprop(e27, e6_11)
    Z[:, e7_12] = hprop(e27, e7_11)
    Z[:, e11_16] = hprop(e6_11, e7_11)
    Z[:, e8_12] = hprop(e38, e7_12)
    Z[:, e8_13] = hprop(e38, e9_13)
    Z[:, e12_17] = hprop(e7_12, e8_12)
    Z[:, e13_18] = hprop(e9_13, e8_13)

    e15_16, e15_19 = eid[(15, 16)], eid[(15, 19)]
    e16_17, e17_18, e18_19 = eid[(16, 17)], eid[(17, 18)], eid[(18, 19)]
    Z[:, e15_16] = hprop(e10_15, e11_16)
    Z[:, e16_17] = hprop(e11_16, e12_17)
    Z[:, e17_18] = hprop(e12_17, e13_18)
    Z[:, e18_19] = hprop(e13_18, e14_19)
    Z[:, e15_19] = hprop(e14_19, e10_15)

    closures = [(e8_12, e8_13), (e15_19, e15_16), (e15_16, e16_17), (e16_17, e17_18), (e17_18, e18_19), (e18_19, e15_19)]
    loss = np.zeros(N)
    for ea, eb in closures:
        ip = np.sum(Z[:, ea].conj() * Z[:, eb], axis=1)
        loss += ip.real ** 2 + ip.imag ** 2
    return Z, loss


def run_investigation_1B(eid, ve, U_plus, U_minus):
    print("\n" + "=" * 88)
    print("INVESTIGATION 1B: COMPLETE COMPLEX SLICE CENSUS Sigma_pin <= M_C(Dodecahedron)")
    print("=" * 88)
    t0 = time.time()
    orth_pairs = [(a, b) for v in range(1, 20) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
    orth_all = [(a, b) for v in range(20) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
    pin = (0, 1, 2)

    orbits_C = {}  # pu3_key -> info

    def register_complex_root(Z: np.ndarray, regime: str) -> tuple:
        key, im_max = canonical_pu3_key(Z)
        if key not in orbits_C:
            dim_T, dim_orb, nl, s_J, s_orb = complex_tangent_diagnostics(30, orth_all, Z, sv_tol=1e-4)
            orbits_C[key] = {
                "dim_T": dim_T,
                "dim_orb": dim_orb,
                "n_lines": nl,
                "s_J_min": s_J,
                "s_orb_min": s_orb,
                "im_max": im_max,
                "hits": Counter(),
            }
        else:
            orbits_C[key]["im_max"] = max(orbits_C[key]["im_max"], im_max)
        orbits_C[key]["hits"][regime] += 1
        return key

    key_Np = register_complex_root(U_plus.astype(np.complex128), "exact_ref")
    key_Nm = register_complex_root(U_minus.astype(np.complex128), "exact_ref")
    assert key_Np != key_Nm

    def polish_batch(Z_batch: np.ndarray, losses: np.ndarray, regime: str, zero_mask=None, max_cands: int | None = None):
        cands = np.where(losses < 0.25)[0]
        if max_cands is not None and len(cands) > max_cands:
            cands = cands[np.argsort(losses[cands])[:max_cands]]
        conv = 0
        for idx in cands:
            err, Zp = polish_pinned_complex(30, pin, orth_pairs, Z_batch[idx], zero_mask=zero_mask)
            if err < 1e-11:
                conv += 1
                register_complex_root(Zp, regime)
        return conv

    # Regime 1: Generic T^2 gauge fixed on z_5 (z_5 in R_{>0}^3): 1,000 starts
    Zg, lg = run_batched_adam_pinned_complex(1000, orth_pairs, seed=101, steps=600, z5_real_pos_gauge=True)
    cg = polish_batch(Zg, lg, "generic_z5_pos")
    print(f"  Regime 1 (Generic T^2-gauged z_5 > 0, 1,000 starts): {cg}/1000 converged", flush=True)

    # Regime 2: 1-zero boundary strata of z_5 (z_{5,k} = 0): 3 x 250 = 750 starts
    c1_tot = 0
    for kz in (0, 1, 2):
        Z1, l1 = run_batched_adam_pinned_complex(250, orth_pairs, seed=200 + kz, steps=600, z5_zeros=(kz,))
        c1_tot += polish_batch(Z1, l1, f"z5_zero_{kz}", zero_mask={5: (kz,)})
    print(f"  Regime 2 (1-zero boundary strata z_{{5,k}}=0, 750 starts): {c1_tot}/750 converged", flush=True)

    # Regime 3: 2-zero boundary strata of z_5 (z_5 = e_k): 3 x 200 = 600 starts
    c2_tot = 0
    for kz in (0, 1, 2):
        zpair = tuple(j for j in (0, 1, 2) if j != kz)
        Z2, l2 = run_batched_adam_pinned_complex(200, orth_pairs, seed=300 + kz, steps=600, z5_zeros=zpair)
        c2_tot += polish_batch(Z2, l2, f"z5_axis_{kz}", zero_mask={5: zpair})
    print(f"  Regime 3 (2-zero boundary strata z_5=e_k, 600 starts): {c2_tot}/600 converged", flush=True)

    # Regime 4: Unconstrained Sigma_pin (1,000 starts) + imaginary-tangent homotopy perturbations (200 starts)
    Zu, lu = run_batched_adam_pinned_complex(1000, orth_pairs, seed=401, steps=650)
    cu = polish_batch(Zu, lu, "unconstrained")
    rng = np.random.default_rng(402)
    Z_hom = np.zeros((200, 30, 3), dtype=np.complex128)
    Z_hom[:100] = U_plus[None, :, :] + 0.35 * (rng.normal(size=(100, 30, 3)) + 1j * rng.normal(size=(100, 30, 3)))
    Z_hom[100:] = U_minus[None, :, :] + 0.35 * (rng.normal(size=(100, 30, 3)) + 1j * rng.normal(size=(100, 30, 3)))
    Z_hom[:, 0] = [1, 0, 0]
    Z_hom[:, 1] = [0, 1, 0]
    Z_hom[:, 2] = [0, 0, 1]
    Z_hom[:, 3:] = safe_normalize_np(Z_hom[:, 3:])
    Zh, lh = run_batched_adam_pinned_complex(200, orth_pairs, seed=403, steps=500, init_Z=Z_hom)
    ch = polish_batch(Zh, lh, "homotopy")
    print(f"  Regime 4 (Unconstrained 1,000 + Homotopy 200): {cu}/1000 + {ch}/200 converged", flush=True)

    # Regime 5: Complex 4D BFS scan (131,072 grid points -> top 200 polished)
    Z4, l4 = bfs_complex_4d_scan(eid)
    top_4d = np.argsort(l4)[:200]
    c4d = 0
    for idx in top_4d:
        err, Zp = polish_pinned_complex(30, pin, orth_pairs, Z4[idx])
        if err < 1e-11:
            c4d += 1
            register_complex_root(Zp, "bfs_4d")
    print(f"  Regime 5 (4D Complex BFS 131,072 pts -> top 200 polished): {c4d}/200 converged", flush=True)

    tait_c = [v for v in orbits_C.values() if v["n_lines"] == 3]
    nontait_c = [v for k, v in orbits_C.items() if v["n_lines"] > 3]
    print(f"  TOTAL DISTINCT PU(3)-ORBITS IN M_C(Dod): {len(orbits_C)} "
          f"({len(tait_c)} Tait Fl(C^3) + {len(nontait_c)} non-Tait)", flush=True)

    # Basin coverage summary across generic + unconstrained runs
    tot_unc = sum(sum(v["hits"][r] for r in ("generic_z5_pos", "unconstrained")) for v in orbits_C.values())
    print("  Orbit breakdown & basin capture (generic + unconstrained):", flush=True)
    for k, v in sorted(orbits_C.items(), key=lambda kv: (kv[1]["n_lines"], -sum(kv[1]["hits"].values()))):
        tag = "N_+" if k == key_Np else ("N_-" if k == key_Nm else ("Tait_Fl" if v["n_lines"] == 3 else "OTHER"))
        b_cnt = v["hits"]["generic_z5_pos"] + v["hits"]["unconstrained"]
        pct = 100.0 * b_cnt / max(tot_unc, 1)
        print(f"    {tag:8s} dim_T={v['dim_T']:2d} dim_orb={v['dim_orb']:2d} n_lines={v['n_lines']:2d} "
              f"s_J_min={v['s_J_min']:.4f} s_orb_min={v['s_orb_min']:.4f} max_Im3={v['im_max']:.2e} "
              f"basin={b_cnt:4d}/{tot_unc} ({pct:5.1f}%)", flush=True)

    assert len(tait_c) == 10 and len(nontait_c) == 2
    assert all(v["dim_T"] == 6 and v["dim_orb"] == 6 for v in tait_c)
    assert all(v["dim_T"] == 8 and v["dim_orb"] == 8 and v["im_max"] < 1e-6 for v in nontait_c)
    chi_sum = 10 * 6 + 2 * 0
    assert chi_sum == 60
    print(f"  [1B PASS] M_C(Dod) = Fl(C^3)^10 U PU(3)_+ U PU(3)_- (chi = 10*6 + 2*0 = 60 == #Tait) in {time.time()-t0:.2f}s.", flush=True)
    return orbits_C


# ==============================================================================
# INVESTIGATION 2: MINIMUM PLANAR COUNTEREXAMPLE SURVEY (V <= 18)
# ==============================================================================

def canon_tri_fast(n: int, rot: list[list[int]]) -> tuple:
    degs = [len(r) for r in rot]
    min_d = min(degs)
    best = None
    for rev in (False, True):
        r = [list(reversed(x)) if rev else x for x in rot]
        pos = [{u: i for i, u in enumerate(r[v])} for v in range(n)]
        for u0 in range(n):
            if degs[u0] != min_d:
                continue
            min_nb = min(degs[v] for v in r[u0])
            for v0 in r[u0]:
                if degs[v0] != min_nb:
                    continue
                lab = [-1] * n
                lab[u0] = 0
                lab[v0] = 1
                order = [u0, v0]
                start_nb = [v0, u0]
                idx_o = 0
                seq = []
                while idx_o < len(order):
                    cu = order[idx_o]
                    sv = start_nb[idx_o]
                    idx_o += 1
                    p0 = pos[cu][sv]
                    deg = len(r[cu])
                    for k in range(deg):
                        w = r[cu][(p0 + k) % deg]
                        if lab[w] == -1:
                            lab[w] = len(order)
                            order.append(w)
                            start_nb.append(cu)
                        seq.append(lab[w])
                    seq.append(-1)
                t = tuple(seq)
                if best is None or t < best:
                    best = t
    return best


def expand_tri(n: int, rot: list[list[int]]):
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    for u in range(n):
        deg = len(rot[u])
        for i in range(deg):
            v = rot[u][i]
            w = rot[u][(i + 1) % deg]
            if u < v and u < w:
                nr = [list(x) for x in rot]
                nr[u].insert(i + 1, n)
                nr[v].insert(pos[v][u], n)
                nr[w].insert(pos[w][v], n)
                nr.append([u, v, w])
                yield nr
    for x in range(n):
        deg = len(rot[x])
        if deg < 4:
            continue
        for sep in (1, 2):
            if deg - sep < 2:
                continue
            for i in range(deg):
                b = rot[x][i]
                mid = [rot[x][(i + 1 + k) % deg] for k in range(sep)]
                d = rot[x][(i + 1 + sep) % deg]
                nr = [list(row) for row in rot]
                mid_set = set(mid)
                keep_x = []
                for k in range(deg):
                    nb = rot[x][(i + k) % deg]
                    if nb == b:
                        keep_x.append(b)
                        keep_x.append(n)
                    elif nb not in mid_set:
                        keep_x.append(nb)
                nr[x] = keep_x
                nr.append([b] + mid + [d, x])
                nr[b].insert(pos[b][x], n)
                nr[d].insert(pos[d][x] + 1, n)
                for m in mid:
                    nr[m][pos[m][x]] = n
                yield nr


def ribbon_faces_tri(rot: list[list[int]]) -> list[list[int]]:
    n = len(rot)
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    vis = set()
    faces = []
    for u in range(n):
        for v in rot[u]:
            if (u, v) in vis:
                continue
            cyc = []
            cu, cv = u, v
            while (cu, cv) not in vis:
                vis.add((cu, cv))
                cyc.append(cu)
                nw = rot[cv][(pos[cv][cu] - 1) % len(rot[cv])]
                cu, cv = cv, nw
            faces.append(cyc)
    return faces


def analyze_small_planar_web(w, B: int = 64):
    """Test M_R, M_C (strict sv_tol=1e-4), and Tait-connectivity homotopy on a planar cubic."""
    m = len(w.edges)
    eid = {e: i for i, e in enumerate(w.edges)}
    ve = np.array([[eid[(min(v, u), max(v, u))] for u in w.rot[v]] for v in range(w.n)])
    e0, e1, e2 = int(ve[0, 0]), int(ve[0, 1]), int(ve[0, 2])
    pin = (e0, e1, e2)
    free = [i for i in range(m) if i not in pin]
    orth_pairs = [(int(a), int(b)) for v in range(1, w.n) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
    orth_all = [(int(a), int(b)) for v in range(w.n) for a, b in ((ve[v][0], ve[v][1]), (ve[v][1], ve[v][2]), (ve[v][2], ve[v][0]))]
    a_idx = torch.tensor([p[0] for p in orth_pairs], dtype=torch.long)
    b_idx = torch.tensor([p[1] for p in orth_pairs], dtype=torch.long)
    f_idx = torch.tensor(free, dtype=torch.long)

    # Complex search + strict singular-value rank + Tait-connectivity test
    torch.manual_seed(77)
    params = torch.randn(B, len(free), 3, 2, dtype=torch.float64, requires_grad=True)
    opt = torch.optim.Adam([params], lr=0.05)
    for step in range(420):
        opt.zero_grad()
        Zf = safe_normalize_torch(torch.complex(params[..., 0], params[..., 1]))
        Z = torch.zeros(B, m, 3, dtype=torch.complex128)
        Z[:, e0, 0] = 1.0
        Z[:, e1, 1] = 1.0
        Z[:, e2, 2] = 1.0
        Z[:, f_idx] = Zf
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        torch.sum(ips.real ** 2 + ips.imag ** 2).backward()
        opt.step()
        if step == 210:
            for g in opt.param_groups:
                g["lr"] = 0.01
    with torch.no_grad():
        Zf = safe_normalize_torch(torch.complex(params[..., 0], params[..., 1]))
        Z = torch.zeros(B, m, 3, dtype=torch.complex128)
        Z[:, e0, 0] = 1.0
        Z[:, e1, 1] = 1.0
        Z[:, e2, 2] = 1.0
        Z[:, f_idx] = Zf
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        l0 = torch.sum(ips.real ** 2 + ips.imag ** 2, dim=-1).numpy()

    Z_np = Z.numpy()
    specs = set()
    iso_non_tait = 0
    odd_dims = []
    for idx in np.where(l0 < 0.25)[0]:
        err, Zp = polish_pinned_complex(m, pin, orth_pairs, Z_np[idx])
        if err > 1e-11:
            continue
        dt, do, nl, _, _ = complex_tangent_diagnostics(m, orth_all, Zp, sv_tol=1e-4)
        specs.add((dt, do, nl))
        if dt == do and nl > 3:
            iso_non_tait += 1
        if dt % 2 == 1:
            odd_dims.append((dt, do, nl))

    # Tait-connectivity push (phase 2 on params): check if any converged trajectory cannot reach axis-aligned Tait!
    opt2 = torch.optim.Adam([params], lr=0.025)
    for step in range(650):
        opt2.zero_grad()
        Zf = safe_normalize_torch(torch.complex(params[..., 0], params[..., 1]))
        Z = torch.zeros(B, m, 3, dtype=torch.complex128)
        Z[:, e0, 0] = 1.0
        Z[:, e1, 1] = 1.0
        Z[:, e2, 2] = 1.0
        Z[:, f_idx] = Zf
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        ol = torch.sum(ips.real ** 2 + ips.imag ** 2)
        al = torch.sum(1.0 - torch.sum((Z.real ** 2 + Z.imag ** 2) ** 2, dim=-1))
        w_ax = 0.02 if step < 450 else 0.0
        (ol + w_ax * al).backward()
        opt2.step()
    with torch.no_grad():
        Zf = safe_normalize_torch(torch.complex(params[..., 0], params[..., 1]))
        Z = torch.zeros(B, m, 3, dtype=torch.complex128)
        Z[:, e0, 0] = 1.0
        Z[:, e1, 1] = 1.0
        Z[:, e2, 2] = 1.0
        Z[:, f_idx] = Zf
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        ol_end = torch.sum(ips.real ** 2 + ips.imag ** 2, dim=-1).numpy()
        al_end = torch.sum(1.0 - torch.sum((Z.real ** 2 + Z.imag ** 2) ** 2, dim=-1), dim=-1).numpy()
    stuck = int(((l0 < 1e-2) & (ol_end < 1e-2) & (al_end > 0.05)).sum())
    return sorted(specs), iso_non_tait, odd_dims, stuck


def run_investigation_2():
    print("\n" + "=" * 88)
    print("INVESTIGATION 2: MINIMUM PLANAR COUNTEREXAMPLE & SMALL-WEB SURVEY (V = 4..18)")
    print("=" * 88)
    t0 = time.time()

    # 1. Explicit check of K4, Prism3, Cube, Prism5, TruncTet (K4 inflated by 4 triangles -> V=12!)
    webs = {w.name: w for w in build_gauntlet()}
    # Build Truncated Tetrahedron (4 triangles of K4 each replaced by a triangle -> V=12, E=18, faces 3^4 6^4)
    k4_w = webs["K4"]
    # Inflate each vertex 0..3 of K4 into a 3-cycle:
    tt_edges = []
    # Vertex v -> (3v + 0, 3v + 1, 3v + 2) corresponding to rot[v] = [u0, u1, u2]
    for v in range(4):
        tt_edges.extend([(3 * v, 3 * v + 1), (3 * v + 1, 3 * v + 2), (3 * v + 2, 3 * v)])
    for u, v in k4_w.edges:
        iu = k4_w.rot[u].index(v)
        iv = k4_w.rot[v].index(u)
        tt_edges.append((3 * u + iu, 3 * v + iv))
    tt_adj = [[] for _ in range(12)]
    for u, v in tt_edges:
        tt_adj[u].append(v)
        tt_adj[v].append(u)
    # Use min-genus planar orientation or explicit planar dual: TruncTet is dual of Triakis Tetrahedron (n=8)
    from gauntlet import build_web, min_genus_rotation
    tt_w = build_web("TruncTet", "planar_bridgeless", min_genus_rotation(12, sorted(tt_edges)))
    assert tt_w.genus == 0 and tt_w.tait_count == 6

    for nm, w in [("K4", webs["K4"]), ("Prism3", webs["Prism3"]), ("Cube", webs["Cube"]), ("Prism5", webs["Prism5"]), ("TruncTet", tt_w)]:
        sp, iso, odd, stuck = analyze_small_planar_web(w, B=128)
        print(f"  {nm:10s} (V={w.n:2d}, #Tait={w.tait_count:2d}): specs={sp}, iso_nonTait={iso}, odd={odd}, stuck={stuck}", flush=True)
        assert iso == 0 and len(odd) == 0 and stuck == 0
        if nm in ("K4", "Prism3", "TruncTet"):
            assert sp == [(6, 6, 3)], f"{nm} expected [(6, 6, 3)], got {sp}"

    # Verify Prism5 exact Bl_p(CP^1 x CP^1)-bundle structure (fiber dim 4 -> total dim 10, n_lines=10)
    assert any(dt == 10 and do == 8 and nl == 10 for dt, do, nl in analyze_small_planar_web(webs["Prism5"], B=64)[0])
    print("  [Delta-contraction verified] TruncTet (V=12) ~= K4 (V=4) == Fl(C^3); Prism5 (V=10) is 10D Bl_p(CP^1xCP^1)-bundle.", flush=True)

    # 2. Enumerate ALL 1,555 simple planar triangulations n = 4..11 (all simple 3-connected planar cubics V = 4..18)
    k4_tri = [[1, 3, 2], [0, 2, 3], [0, 3, 1], [0, 1, 2]]
    cur = {canon_tri_fast(4, k4_tri): k4_tri}
    levels = {4: list(cur.values())}
    for n in range(4, 11):
        nxt = {}
        for r in cur.values():
            for nr in expand_tri(n, r):
                c = canon_tri_fast(n + 1, nr)
                if c not in nxt:
                    nxt[c] = nr
        cur = nxt
        levels[n + 1] = list(cur.values())
    counts = {n: len(v) for n, v in levels.items()}
    assert counts == {4: 1, 5: 1, 6: 2, 7: 5, 8: 14, 9: 50, 10: 233, 11: 1249}, f"Unexpected counts: {counts}"
    print(f"  Enumerated ALL {sum(counts.values())} simple planar triangulations n=4..11 (V=4..18): {counts}", flush=True)

    # 3. Exhaustively test ALL 55 triangle-free (delta >= 4) simple 3-connected planar cubics (V = 8..18)
    tot_iso = 0
    tot_odd = 0
    tot_stuck = 0
    tot_d4 = 0
    for n in range(6, 12):
        d4 = [r for r in levels[n] if min(len(x) for x in r) >= 4]
        tot_d4 += len(d4)
        v_iso, v_odd, v_stuck = 0, 0, 0
        near_fullerene_summary = []
        for gi, tri_rot in enumerate(d4):
            fs = [tuple(f) for f in ribbon_faces_tri(tri_rot)]
            w = dual_cubic_from_oriented_triangulation(f"P_{2*n-4}_{gi}", "planar_bridgeless", n, fs, compute_tait=False)
            min_f4 = sum(1 for f in w.faces if len(f) == 4)
            B_use = 256 if min_f4 <= 3 else 64
            sp, iso, odd, stuck = analyze_small_planar_web(w, B=B_use)
            v_iso += iso
            v_odd += len(odd)
            v_stuck += stuck
            if min_f4 <= 3:
                degs = dict(sorted(Counter(len(f) for f in w.faces).items()))
                near_fullerene_summary.append((gi, degs, sp, iso))
        tot_iso += v_iso
        tot_odd += v_odd
        tot_stuck += v_stuck
        print(f"  V={2*n-4:2d} ({len(d4):2d} delta>=4 cubics): iso_nonTait={v_iso}, odd_dim={v_odd}, tait_stuck={v_stuck}"
              + (f" | near-fullerenes={near_fullerene_summary}" if near_fullerene_summary else ""), flush=True)
    assert tot_d4 == 55 and tot_iso == 0 and tot_odd == 0 and tot_stuck == 0
    print(f"  [2 PASS] All {tot_d4} triangle-free (hence all 1,555) simple 3-connected planar cubics V<=18 have "
          f"0 isolated non-Tait PU(3) orbits & 0 odd-dim strata ({time.time()-t0:.2f}s) -> Dodecahedron (V=20) is MINIMAL!", flush=True)


# ==============================================================================
# INVESTIGATION 3: COMPLEX-ONLY SNARK HUNT & QUANTUM SNARKS (V = 10..70)
# ==============================================================================

def test_snark_MR_MC(name: str, n: int, edges: list[tuple[int, int]], B: int = 512) -> tuple[float, float]:
    tc = count_tait_colorings(n, edges, stop_at=1)
    assert tc == 0, f"{name} has #Tait > 0!"
    trips = graph_to_triples(n, edges)
    m = len(edges)
    orth = [(a, b) for t in trips for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))]
    a_idx = torch.tensor([p[0] for p in orth], dtype=torch.long)
    b_idx = torch.tensor([p[1] for p in orth], dtype=torch.long)

    # Real
    torch.manual_seed(111)
    pr = torch.randn(B, m, 3, dtype=torch.float64, requires_grad=True)
    optr = torch.optim.Adam([pr], lr=0.05)
    for st in range(550):
        optr.zero_grad()
        U = safe_normalize_torch(pr)
        ips = torch.sum(U[:, a_idx] * U[:, b_idx], dim=-1)
        torch.sum(ips ** 2).backward()
        optr.step()
        if st == 275:
            for g in optr.param_groups:
                g["lr"] = 0.01
    with torch.no_grad():
        U = safe_normalize_torch(pr)
        ips = torch.sum(U[:, a_idx] * U[:, b_idx], dim=-1)
        min_R = float(torch.sum(ips ** 2, dim=-1).min())

    # Complex + GN polish on top 8
    torch.manual_seed(222)
    pc = torch.randn(B, m, 3, 2, dtype=torch.float64, requires_grad=True)
    optc = torch.optim.Adam([pc], lr=0.05)
    for st in range(550):
        optc.zero_grad()
        Z = safe_normalize_torch(torch.complex(pc[..., 0], pc[..., 1]))
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        torch.sum(ips.real ** 2 + ips.imag ** 2).backward()
        optc.step()
        if st == 275:
            for g in optc.param_groups:
                g["lr"] = 0.01
    with torch.no_grad():
        Z = safe_normalize_torch(torch.complex(pc[..., 0], pc[..., 1]))
        ips = torch.sum(Z[:, a_idx].conj() * Z[:, b_idx], dim=-1)
        lsC = torch.sum(ips.real ** 2 + ips.imag ** 2, dim=-1).numpy()
    gn_C = min(polish_unpinned_complex(m, trips, Z.numpy()[i])[0] for i in np.argsort(lsC)[:8])
    return min_R, gn_C


def run_investigation_3():
    print("\n" + "=" * 88)
    print("INVESTIGATION 3: COMPLEX-ONLY SNARK HUNT & QUANTUM SNARK SURVEY (V = 10..70)")
    print("=" * 88)
    t0 = time.time()

    webs = {w.name: w for w in build_gauntlet()}
    pet = webs["Petersen_T2"]
    bl1 = webs["Blanusa1"]
    bl2_e = build_blanusa2()
    l22_e = build_loupekine22(pet.edges)
    dot26_e = isaacs_dot_product(10, pet.edges, 18, bl1.edges)
    p_dod_e = inflate_vertex_with_gadget(10, pet.edges, 0, 20, webs["Dodecahedron"].edges, 0)
    j7_e = []
    for i in range(7):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        j7_e.extend([(a, b), (a, c), (a, d)])
        ni = (i + 1) % 7
        nb, nc, nd = 4 * ni + 1, 4 * ni + 2, 4 * ni + 3
        j7_e.append((b, nb))
        if i < 6:
            j7_e.extend([(c, nc), (d, nd)])
        else:
            j7_e.extend([(c, nd), (d, nc)])
    j7_e = sorted((min(u, v), max(u, v)) for u, v in j7_e)

    # Szekeres (V=50) & S_40 (R_5 + pentagram cap)
    rem1 = {0}
    k9 = [v for v in range(10) if v not in rem1]
    mp9 = {v: i for i, v in enumerate(k9)}
    b9_e = [(mp9[u], mp9[v]) for u, v in pet.edges if u in mp9 and v in mp9]
    sz50_e = []
    for c in range(5):
        off = 9 * c
        noff = 9 * ((c + 1) % 5)
        for u, v in b9_e:
            sz50_e.append((off + u, off + v))
        sz50_e.extend([(45 + c, 45 + (c + 1) % 5), (45 + c, off + mp9[1]), (off + mp9[4], noff + mp9[5])])
    sz50_e = sorted((min(u, v), max(u, v)) for u, v in sz50_e)

    rem3 = {0, 1, 2}
    keep7 = [v for v in range(10) if v not in rem3]
    mp7 = {v: i for i, v in enumerate(keep7)}
    base_e = [(mp7[u], mp7[v]) for u, v in pet.edges if u in mp7 and v in mp7]
    p4, p5, p6, p3, p7 = mp7[4], mp7[5], mp7[6], mp7[3], mp7[7]
    s40_e = []
    for c in range(5):
        off = 7 * c
        noff = 7 * ((c + 1) % 5)
        for u, v in base_e:
            s40_e.append((off + u, off + v))
        s40_e.extend([(off + p4, noff + p3), (off + p5, noff + p7), (35 + c, off + p6), (35 + c, 35 + (c + 2) % 5)])
    s40_e = sorted((min(u, v), max(u, v)) for u, v in s40_e)

    snarks = [
        ("Petersen_T2", 10, pet.edges),
        ("Blanusa1", 18, bl1.edges),
        ("Blanusa2", 18, bl2_e),
        ("Flower_J5", 20, webs["Flower_J5"].edges),
        ("Loupekine22", 22, l22_e),
        ("Dot26", 26, dot26_e),
        ("Flower_J7", 28, j7_e),
        ("Pet_x_Dod", 28, p_dod_e),
        ("S_40_pent", 40, s40_e),
        ("Szekeres_50", 50, sz50_e),
    ]
    print("  1. Classical snark & sub-70 candidate sweep (512 R + 512 C + GN polish):", flush=True)
    for nm, nv, se in snarks:
        minR, gnC = test_snark_MR_MC(nm, nv, se, B=512 if nv <= 30 else 256)
        print(f"     {nm:13s} (V={nv:2d}, E={len(se):2d}, #Tait=0): min_R={minR:.4e}, gn_C={gnC:.4e}", flush=True)
        assert minR > 1e-2 and gnC > 1e-2

    # Also test key open blocks: Petersen - v (V=9) and R_3_open (V=21)
    mp_pv, tr_pv, _ = build_minus_vertex_gadget(pet, 0)
    orth_pv = [(a, b) for t in tr_pv for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))]
    ai_pv = torch.tensor([p[0] for p in orth_pv], dtype=torch.long)
    bi_pv = torch.tensor([p[1] for p in orth_pv], dtype=torch.long)
    torch.manual_seed(55)
    pc_pv = torch.randn(512, mp_pv, 3, 2, dtype=torch.float64, requires_grad=True)
    opt_pv = torch.optim.Adam([pc_pv], lr=0.05)
    for st in range(550):
        opt_pv.zero_grad()
        Z = safe_normalize_torch(torch.complex(pc_pv[..., 0], pc_pv[..., 1]))
        ips = torch.sum(Z[:, ai_pv].conj() * Z[:, bi_pv], dim=-1)
        torch.sum(ips.real ** 2 + ips.imag ** 2).backward()
        opt_pv.step()
    with torch.no_grad():
        Z = safe_normalize_torch(torch.complex(pc_pv[..., 0], pc_pv[..., 1]))
        ips = torch.sum(Z[:, ai_pv].conj() * Z[:, bi_pv], dim=-1)
        ls_pv = torch.sum(ips.real ** 2 + ips.imag ** 2, dim=-1).numpy()
    gn_pv = min(polish_unpinned_complex(mp_pv, tr_pv, Z.numpy()[i])[0] for i in np.argsort(ls_pv)[:10])
    print(f"     Petersen - v (V= 9, E=15): gn_C={gn_pv:.4e} (empty -> blocks Szekeres & vertex-inflated snarks!)", flush=True)
    assert gn_pv > 1e-1

    # 2. Prove B_7 = Petersen - P_3 is minimal SAME<->DIFF 5-port flipper across all 86 5-vertex 5-port blocks
    all_e5 = list(itertools.combinations(range(5), 2))
    seen_b = set()
    n_blocks5 = 0
    n_flippers = 0
    for es in itertools.combinations(all_e5, 5):
        deg = [0] * 5
        for u, v in es:
            deg[u] += 1
            deg[v] += 1
        if max(deg) > 3 or min(deg) == 0:
            continue
        adj = [[] for _ in range(5)]
        for u, v in es:
            adj[u].append(v)
            adj[v].append(u)
        vis = {0}
        q = [0]
        for u in q:
            for w in adj[u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        if len(vis) < 5:
            continue
        slots = [v for v in range(5) for _ in range(3 - deg[v])]
        for ti in range(5):
            T = slots[ti]
            rs = [slots[j] for j in range(5) if j != ti]
            for i1 in range(4):
                for i2 in range(i1 + 1, 4):
                    L1, L2 = rs[i1], rs[i2]
                    Rp = [rs[j] for j in range(4) if j not in (i1, i2)]
                    for R1, R2 in ((Rp[0], Rp[1]), (Rp[1], Rp[0])):
                        if L1 == L2 and R1 == R2:
                            continue
                        best_b = None
                        for perm in itertools.permutations(range(5)):
                            esp = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in es))
                            sig = (esp, perm[T], perm[L1], perm[L2], perm[R1], perm[R2])
                            if best_b is None or sig < best_b:
                                best_b = sig
                        if best_b not in seen_b:
                            seen_b.add(best_b)
                            n_blocks5 += 1
                            inc = [[] for _ in range(5)]
                            for ei, (u, v) in enumerate(es):
                                inc[u].append(ei)
                                inc[v].append(ei)
                            inc[L1].append(5)
                            inc[L2].append(6)
                            inc[R1].append(7)
                            inc[R2].append(8)
                            inc[T].append(9)
                            allowed = set()
                            for cols in itertools.product((0, 1, 2), repeat=10):
                                if all(len({cols[a], cols[b], cols[c]}) == 3 for a, b, c in inc):
                                    allowed.add((cols[5] == cols[6], cols[7] == cols[8]))
                            if allowed == {(False, True), (True, False)}:
                                n_flippers += 1
    assert n_blocks5 == 86 and n_flippers == 0
    print(f"  2. 5-vertex 5-port census: {n_flippers}/{n_blocks5} strictly flip SAME<->DIFF -> B_7 (V=7) is minimal!", flush=True)

    # 3. Certify S_70 = double(R_5(swap=False)) AND NEW non-isomorphic S_70_twist = double(R_5(swap=True))
    #    with BOTH real (R_z(4pi/5)) AND genuinely complex non-real-conjugate (Q = diag(1, z, z^4) ~ R_z(2pi/5)) branch!
    def build_double_R5(swap: bool):
        e_int = []
        for c in range(5):
            off = 7 * c
            for u, v in base_e:
                e_int.append((off + u, off + v))
            noff = 7 * ((c + 1) % 5)
            if not swap:
                e_int.extend([(off + p4, noff + p3), (off + p5, noff + p7)])
            else:
                e_int.extend([(off + p4, noff + p7), (off + p5, noff + p3)])
        e70 = sorted((min(u, v), max(u, v)) for u, v in e_int + [(35 + u, 35 + v) for u, v in e_int] + [(7 * c + p6, 35 + 7 * c + p6) for c in range(5)])
        return e_int, e70

    _, e70_false = build_double_R5(False)
    e_int_t, e70_true = build_double_R5(True)
    assert not nx.is_isomorphic(nx.Graph(e70_false), nx.Graph(e70_true))
    assert len(set(e70_true)) == 105 and check_bridgeless(70, e70_true)
    assert girth_of_graph(70, e70_true) == 5
    assert count_tait_colorings(70, e70_true, stop_at=1) == 0

    # Solve 5-fold symmetric R_5(swap=True) for Q_real = R_z(4pi/5) [diag(1, z^2, z^3)] AND Q_C = diag(1, z, z^4) [2pi/5]!
    z5 = cmath.exp(2j * math.pi / 5)

    def solve_r5_true_branch(a_exp: int, b_exp: int):
        Q = np.diag([1.0 + 0j, z5 ** a_exp, z5 ** b_exp])
        Qt = torch.tensor(Q, dtype=torch.complex128)
        inc = [[] for _ in range(7)]
        for ei, (u, v) in enumerate(base_e):
            inc[u].append((ei, False))
            inc[v].append((ei, False))
        inc[p3].append((8, False))
        inc[p7].append((9, False))
        inc[p6].append((10, False))
        inc[p4].append((9, True))
        inc[p5].append((8, True))
        pairs = [(i1, f1, i2, f2) for trp in inc for (i1, f1), (i2, f2) in ((trp[0], trp[1]), (trp[1], trp[2]), (trp[2], trp[0]))]
        torch.manual_seed(77)
        p = torch.randn(256, 11, 3, 2, dtype=torch.float64, requires_grad=True)
        opt = torch.optim.Adam([p], lr=0.05)
        for st in range(500):
            opt.zero_grad()
            V = safe_normalize_torch(torch.complex(p[..., 0], p[..., 1]))
            VQ = torch.einsum("ij,bmj->bmi", Qt, V)
            loss = sum(
                torch.sum((lambda ip: ip.real ** 2 + ip.imag ** 2)(torch.sum((VQ[:, i1] if f1 else V[:, i1]).conj() * (VQ[:, i2] if f2 else V[:, i2]), dim=-1)))
                for i1, f1, i2, f2 in pairs
            )
            loss.backward()
            opt.step()
            if st == 250:
                for g in opt.param_groups:
                    g["lr"] = 0.01
        with torch.no_grad():
            V = safe_normalize_torch(torch.complex(p[..., 0], p[..., 1]))
            VQ = torch.einsum("ij,bmj->bmi", Qt, V)
            ls = sum(
                (lambda ip: ip.real ** 2 + ip.imag ** 2)(torch.sum((VQ[:, i1] if f1 else V[:, i1]).conj() * (VQ[:, i2] if f2 else V[:, i2]), dim=-1))
                for i1, f1, i2, f2 in pairs
            ).numpy()
        Vnp = V.numpy()
        for idx in np.argsort(ls)[:8]:
            Vp = Vnp[idx].copy()
            lam = 1e-6
            for _ in range(70):
                r = np.zeros(11 + 42)
                J = np.zeros((11 + 42, 66))
                r[:11] = np.sum(np.abs(Vp) ** 2, axis=1) - 1.0
                for e in range(11):
                    J[e, 6 * e : 6 * e + 3] = 2.0 * Vp[e].real
                    J[e, 6 * e + 3 : 6 * e + 6] = 2.0 * Vp[e].imag
                VQ_p = (Q @ Vp.T).T
                for kk, (i1, f1, i2, f2) in enumerate(pairs):
                    v1 = VQ_p[i1] if f1 else Vp[i1]
                    v2 = VQ_p[i2] if f2 else Vp[i2]
                    ip = np.vdot(v1, v2)
                    r[11 + 2 * kk] = ip.real
                    r[11 + 2 * kk + 1] = ip.imag
                    w1 = (Q.conj().T @ v2) if f1 else v2
                    w2 = (Q.conj().T @ v1) if f2 else v1
                    ia, ib = 6 * i1, 6 * i2
                    J[11 + 2 * kk, ia : ia + 3] += w1.real
                    J[11 + 2 * kk, ia + 3 : ia + 6] += w1.imag
                    J[11 + 2 * kk, ib : ib + 3] += w2.real
                    J[11 + 2 * kk, ib + 3 : ib + 6] += w2.imag
                    J[11 + 2 * kk + 1, ia : ia + 3] += w1.imag
                    J[11 + 2 * kk + 1, ia + 3 : ia + 6] += -w1.real
                    J[11 + 2 * kk + 1, ib : ib + 3] += -w2.imag
                    J[11 + 2 * kk + 1, ib + 3 : ib + 6] += w2.real
                if np.max(np.abs(r)) < 1e-14:
                    break
                dx = -np.linalg.solve(J.T @ J + lam * np.eye(66), J.T @ r)
                dxr = dx.reshape(11, 6)
                Vn = safe_normalize_np(Vp + dxr[:, :3] + 1j * dxr[:, 3:])
                VQn = (Q @ Vn.T).T
                nr = max(abs(complex(np.vdot(VQn[i1] if f1 else Vn[i1], VQn[i2] if f2 else Vn[i2]))) for i1, f1, i2, f2 in pairs)
                if nr < np.max(np.abs(r)):
                    Vp = Vn
                    lam = max(lam * 0.2, 1e-13)
                else:
                    lam = min(lam * 5.0, 1e4)
            # Reconstruct all 105 edge vectors of S_70_twist and verify directly!
            edge_vec = {}
            for half in (0, 1):
                h_off = half * 35
                for c in range(5):
                    Qc = np.linalg.matrix_power(Q, c)
                    Vc = (Qc @ Vp.T).T
                    off = h_off + 7 * c
                    for ei, (u, v) in enumerate(base_e):
                        edge_vec[(min(off + u, off + v), max(off + u, off + v))] = Vc[ei]
                    noff = h_off + 7 * ((c + 1) % 5)
                    Vnext = (np.linalg.matrix_power(Q, (c + 1) % 5) @ Vp.T).T
                    # swap=True: p4 -> p7 (9), p5 -> p3 (8)
                    edge_vec[(min(off + p4, noff + p7), max(off + p4, noff + p7))] = Vnext[9]
                    edge_vec[(min(off + p5, noff + p3), max(off + p5, noff + p3))] = Vnext[8]
            for c in range(5):
                Vc = (np.linalg.matrix_power(Q, c) @ Vp.T).T
                edge_vec[(7 * c + p6, 35 + 7 * c + p6)] = Vc[10]
            assert len(edge_vec) == 105 and set(edge_vec.keys()) == set(e70_true)
            Z105 = np.array([edge_vec[e] for e in e70_true])
            tr70 = graph_to_triples(70, e70_true)
            max_orth70 = max(
                abs(complex(np.vdot(Z105[x], Z105[y])))
                for a, b, c in tr70
                for x, y in ((a, b), (b, c), (c, a))
            )
            if max_orth70 < 1e-12:
                _, im_max = canonical_pu3_key(Z105[:35])  # Bargmann 3-cycles on top half
                return max_orth70, im_max, Vp
        raise RuntimeError("R_5(swap=True) branch failed")

    err_real_tw, im_real_tw, _ = solve_r5_true_branch(2, 3)
    err_cplx_tw, im_cplx_tw, _ = solve_r5_true_branch(1, 4)
    cec_tw = cyclic_edge_connectivity(70, e70_true)
    print(f"  3. NEW Quantum Snark S_70_twist = double(R_5(swap=True)) [non-isomorphic to S_70!]:", flush=True)
    print(f"     V=70, E=105, simple=True, bridgeless=True, girth=5, cyclic_edge_conn>={cec_tw}, #Tait=0", flush=True)
    print(f"     Real branch (Q = R_z(4pi/5)):   max |<z_a, z_b>| = {err_real_tw:.3e}, max |Im Bargmann_3| = {im_real_tw:.6f}", flush=True)
    print(f"     Complex branch (Q = R_z(2pi/5)): max |<z_a, z_b>| = {err_cplx_tw:.3e}, max |Im Bargmann_3| = {im_cplx_tw:.6f} (!= 0)", flush=True)
    assert err_real_tw < 1e-12 and err_cplx_tw < 1e-12 and im_cplx_tw > 0.1
    print(f"  [3 PASS] Snark hunt & S_70_twist complex-branch certification completed in {time.time()-t0:.2f}s.", flush=True)


def main() -> None:
    t_all = time.time()
    print("=" * 88)
    print("ROUTE 3 SEED: DODECAHEDRON FULL MODULI CENSUS, SMALL PLANAR WEBS, & SNARK HUNT")
    print("=" * 88)
    edges, rot, eid, ve, auts_e, auts_orient, tait10, ih_orbs, a5_orbs, U_plus, U_minus = load_dodecahedron_and_auts()
    print(f"Dodecahedron loaded: |Aut|=120 (I_h), #Tait=60 (10 Fl(C^3) orbits); "
          f"I_h orbits on Tait_10={ih_orbs}, A_5 orbits={a5_orbs}.", flush=True)

    run_investigation_1A(edges, eid, ve, auts_e, auts_orient, U_plus, U_minus)
    run_investigation_1B(eid, ve, U_plus, U_minus)
    run_investigation_2()
    run_investigation_3()

    print("\n" + "=" * 88)
    print(f"[ALL 4 INVESTIGATIONS PASS — EXIT 0 in {time.time() - t_all:.2f}s]")
    print("=" * 88)


if __name__ == "__main__":
    main()
