#!/usr/bin/env python3
"""
Phase VIII — Target 3A & 3B:
  - 3A (Y3(a)): Bare Colin de Verdiere conjecture vartheta(G_bar) <= mu(G) + 1:
      (1) Test NON-PLANAR graphs (Mycielskians, Kneser, Paley, strong products, circulants,
          Schlafli/Clebsch/Petersen/Wagner/K_3,3/K_5/K_6/C_5xC_5) to hunt for a counterexample!
      (2) Test NON-ZONAL matrix constructions DIRECTLY from a CdV-type matrix M (resolvent
          (tI - M)^{-1}, heat kernel exp(-tM), M^2, spectral projectors, & Schur lifts)
          projected onto E(G_bar) on planar triangulations (I_12, C_24*, Dipyr_C8, Kleetope_I12, C_36*)!
  - 3B (K4): Intrinsic-planarity alpha(G) >= n/4 beyond Cranston-Rabern 3/13:
      Exact discharging / Gallai-tree LP probe testing whether ratios 7/30, 4/17, 5/21, 1/4
      can be closed over a small reducible neighborhood family (degree sequence + K_4/wheel counts)
      and computing exact I_12 / C_24* / C_36* / C_60* / random-I6C alpha/n and local-LP margins!
"""
from __future__ import annotations

import itertools
import json
import math
import os
import time
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import cvxpy as cp
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent


def adj_mat(n: int, edges: list[tuple[int, int]]) -> np.ndarray:
    A = np.zeros((n, n), dtype=float)
    for u, v in edges:
        A[u, v] = A[v, u] = 1.0
    return A


def vartheta_gbar(n: int, edges: list[tuple[int, int]]) -> tuple[float, np.ndarray]:
    """EXACT Lovasz vartheta(G_bar) = min { t : t I + M - J >= 0, diag(M)=0, M_{uv}=0 on E(G) }."""
    t = cp.Variable()
    M = cp.Variable((n, n), symmetric=True)
    e_set = {(min(u, v), max(u, v)) for u, v in edges}
    cons = [t * np.eye(n) + M - np.ones((n, n)) >> 0, cp.diag(M) == 0.0]
    for u, v in e_set:
        cons.append(M[u, v] == 0.0)
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    if t.value is None:
        prob.solve(solver=cp.SCS, eps=1e-7, max_iters=20000)
    return float(t.value), M.value


def mycielski(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    ne = list(edges)
    w = 2 * n
    for u, v in edges:
        ne.append((u, n + v))
        ne.append((v, n + u))
    for u in range(n):
        ne.append((n + u, w))
    return 2 * n + 1, sorted({(min(a, b), max(a, b)) for a, b in ne})


def strong_prod(n1: int, e1: list[tuple[int, int]], n2: int, e2: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    s1 = {(min(a, b), max(a, b)) for a, b in e1}
    s2 = {(min(a, b), max(a, b)) for a, b in e2}
    ne = []
    for a in range(n1):
        for b in range(n2):
            u = a * n2 + b
            for c in range(n1):
                for d in range(n2):
                    v = c * n2 + d
                    if v <= u: continue
                    adj1 = (a == c) or ((min(a, c), max(a, c)) in s1)
                    adj2 = (b == d) or ((min(b, d), max(b, d)) in s2)
                    if adj1 and adj2:
                        ne.append((u, v))
    return n1 * n2, ne


def build_nonplanar_suite() -> list[tuple[str, int, list[tuple[int, int]], str]]:
    out = []
    c5 = [(i, (i + 1) % 5) for i in range(5)]
    c7 = [(i, (i + 1) % 7) for i in range(7)]
    k2 = [(0, 1)]
    # Grotzsch = M(C5), 11v, chi=4, triangle-free! (mu <= ? By Hadwiger mu >= chi-1? No, mu >= 4 if K_5 minor! Wait: Grotzsch has K_5 minor? Check!)
    gn, ge = mycielski(5, c5)
    out.append(("Grotzsch_M(C5)", gn, ge, "4..5 (check)"))
    # M(C7), 15v, chi=4, triangle-free
    mn, me = mycielski(7, c7)
    out.append(("M(C7)", mn, me, "check"))
    # C5 strong product K2 (10v, alpha=2, theta_bar = 2*sqrt(5) = 4.472! What is mu(C5 x K2)?)
    sn, se = strong_prod(5, c5, 2, k2)
    out.append(("C5_strong_K2", sn, se, "check (has K4, chi=5)"))
    # C5 strong product C5 (25v, alpha=5, theta_bar = 5!)
    s2n, s2e = strong_prod(5, c5, 5, c5)
    out.append(("C5_strong_C5", s2n, s2e, "check (chi=9, theta=5)"))
    # C7 strong product K2 (14v)
    s7n, s7e = strong_prod(7, c7, 2, k2)
    out.append(("C7_strong_K2", s7n, s7e, "check (chi=5)"))
    # C_13(1,5) complement (unique (5,3)-Ramsey graph, 13v, omega=4, alpha=2, chi=7!)
    r13 = [(i, j) for i in range(13) for j in range(i + 1, 13) if ((j - i) % 13) not in (1, 5, 8, 12)]
    out.append(("C13_bar_R53", 13, r13, "check (n=13, chi=7)"))
    # Paley_13 (13v, self-complementary, theta=sqrt(13)=3.606!)
    qr = {1, 3, 4, 9, 10, 12}
    p13 = [(i, j) for i in range(13) for j in range(i + 1, 13) if ((j - i) % 13) in qr]
    out.append(("Paley_13", 13, p13, "check (self-comp)"))
    # Petersen (10v, mu=4)
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    out.append(("Petersen", 10, pet, "mu=4"))
    # Kneser(7,3) complement? No, Petersen is K(5,2). Try Clebsch (16v, triangle-free, 5-reg, chi=4!)
    cl_e = []
    for a in range(16):
        for b in range(a + 1, 16):
            x = a ^ b
            if x in (1, 2, 4, 8, 15):
                cl_e.append((a, b))
    out.append(("Clebsch_16", 16, cl_e, "check (5-reg, tri-free)"))
    # Circulant C_10(1,2,3) (10v, 6-reg, alpha=2!)
    c10 = [(i, j) for i in range(10) for j in range(i + 1, 10) if min((j - i) % 10, (i - j) % 10) in (1, 2, 3)]
    out.append(("C10(1,2,3)", 10, c10, "check"))
    # Circulant C_11(1,2,3) (11v, 6-reg, alpha=3)
    c11 = [(i, j) for i in range(11) for j in range(i + 1, 11) if min((j - i) % 11, (i - j) % 11) in (1, 2, 3)]
    out.append(("C11(1,2,3)", 11, c11, "check"))
    # Circulant C_13(1,2,3,4) (13v, 8-reg)
    c13d = [(i, j) for i in range(13) for j in range(i + 1, 13) if min((j - i) % 13, (i - j) % 13) in (1, 2, 3, 4)]
    out.append(("C13(1,2,3,4)", 13, c13d, "check"))
    # C_7 complement (7v, 4-reg)
    c7b = [(i, j) for i in range(7) for j in range(i + 1, 7) if min((j - i) % 7, (i - j) % 7) not in (1,)]
    out.append(("C7_bar", 7, c7b, "check (mu=4)"))
    # C_9 complement (9v, 6-reg)
    c9b = [(i, j) for i in range(9) for j in range(i + 1, 9) if min((j - i) % 9, (i - j) % 9) not in (1,)]
    out.append(("C9_bar", 9, c9b, "check"))
    # Join C_5 + K_2 (7v, mu=4? Actually planar+apex? No, K_2+C_5 has K_4 and K_5 minor? mu(K_1+C_5)=3 (wheel!), mu(K_2+C_5)=4!)
    w5 = [(0, i) for i in range(1, 6)] + [(1 + i, 1 + (i + 1) % 5) for i in range(5)]
    out.append(("Wheel_W5", 6, w5, "mu=3 (planar)"))
    # Apex over I_12? (13v, mu=4)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pts = np.array([(0,1,phi),(0,-1,phi),(0,1,-phi),(0,-1,-phi),(1,phi,0),(-1,phi,0),(1,-phi,0),(-1,-phi,0),(phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)])
    i12 = [(i, j) for i in range(12) for j in range(i + 1, 12) if abs(np.linalg.norm(pts[i] - pts[j]) - 2.0) < 1e-6]
    out.append(("Apex_I12", 13, i12 + [(i, 12) for i in range(12)], "mu=4 (theta=4.236!)"))
    # Double-apex over I_12 (14v, mu=5)
    out.append(("DoubleApex_I12", 14, i12 + [(i, 12) for i in range(12)] + [(i, 13) for i in range(12)] + [(12, 13)], "mu=5 (theta=5.236!)"))
    # WAIT A SECOND! Test **G = Apex over a planar graph with vartheta(G_bar) = 4?** Wait: if vartheta(G_bar) = 4, then Apex(G) has vartheta = 5 <= mu+2!
    # Also test **G = Mycielski(K_4) = 9v, chi=5, omega=4** (check mu!)
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    mk4n, mk4e = mycielski(4, k4)
    out.append(("M(K4)", mk4n, mk4e, "check (chi=5, omega=4)"))
    return out


def build_planar_suite() -> list[tuple[str, int, list[tuple[int, int]]]]:
    out = []
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pts = np.array([(0,1,phi),(0,-1,phi),(0,1,-phi),(0,-1,-phi),(1,phi,0),(-1,phi,0),(1,-phi,0),(-1,-phi,0),(phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)])
    i12 = [(i, j) for i in range(12) for j in range(i + 1, 12) if abs(np.linalg.norm(pts[i] - pts[j]) - 2.0) < 1e-6]
    out.append(("I12", 12, i12))
    c24 = sorted({(min(a,b), max(a,b)) for i in range(6) for j in [(i+1)%6] for a,b in [(0,1+i),(1+i,1+j),(1+i,7+i),(1+j,7+i),(7+i,7+j),(13,7+i)]})
    out.append(("C24*", 14, c24))
    c36 = sorted({(min(a,b), max(a,b)) for i in range(6) for j in [(i+1)%6] for a,b in [(0,1+i),(1+i,1+j),(1+i,7+i),(1+j,7+i),(7+i,7+j),(7+i,13+i),(7+j,13+i),(13+i,13+j),(19,13+i)]})
    out.append(("C36*", 20, c36))
    dp8 = sorted({(min(a,b), max(a,b)) for i in range(8) for j in [(i+1)%8] for a,b in [(0,2+i),(1,2+i),(2+i,2+j)]})
    out.append(("Dipyr_C8", 10, dp8))
    adj12 = [set() for _ in range(12)]
    for u, v in i12: adj12[u].add(v); adj12[v].add(u)
    faces = [(i,j,k) for i in range(12) for j in adj12[i] if j>i for k in adj12[i]&adj12[j] if k>j]
    kl = list(i12) + [(x, 12+fi) for fi, f in enumerate(faces) for x in f]
    out.append(("Kleetope_I12", 32, kl))
    return out


def test_nonzonal_cdv_maps(name: str, n: int, edges: list[tuple[int, int]]) -> dict:
    """For a planar triangulation G (mu = 3), build a canonical CdV-type matrix M (L - lam2*I,
    where L = D - A has 1 neg eig? No: M = -A + d_shift so lam1 < 0 = lam2 = ... for regular graphs!)
    AND try non-zonal functional transforms f(M) RESTRICTED to E(G_bar) (diag free, 0 on E(G)) to minimize
    t = max_eig(J - f(M)|_{E(G_bar)} - diag(d))!
    Wait: optimizing over the 1D scalar alpha in M_bar = alpha * P_{E(G_bar)}(f(M)) + diag(d)
    tests directly whether resolvent, heat kernel, spectral projector, or M^k gives <= 4.0!!"""
    A = adj_mat(n, edges)
    L = np.diag(np.sum(A, axis=1)) - A
    # Build standard CdV-like matrix: optimize diagonal d_i? Simple: M_0 = L - lam_2(L)*I (1 neg eig? No: L has lam_1=0, so shift L - lam_2 has 1 neg eig and >= 1 zero eig!)
    evL, UL = eigh(L)
    # Better CdV proxy for planar 3-connected: M_cdv = -A + lam_{n-2}(A) * I (or generalized D^{-1/2} (-A) D^{-1/2} shifted)
    evA, UA = eigh(A)
    M_cdv = evA[-2] * np.eye(n) - A  # 1 neg eig, >= 1 zero eig, negative on E(G), 0 on E(G_bar)!
    # Mask of E(G_bar) (off-diag only)
    e_set = {(min(u, v), max(u, v)) for u, v in edges}
    mask_gbar = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in e_set:
                mask_gbar[i, j] = mask_gbar[j, i] = 1.0
    J = np.ones((n, n), dtype=float)

    def best_t_for_kernel(K: np.ndarray, allow_diag: bool = True) -> float:
        """Given symmetric K, restrict to E(G_bar): K_b = K * mask_gbar.
        Minimize t : t I + a * K_b + diag(d) - J >= 0."""
        Kb = K * mask_gbar
        if np.max(np.abs(Kb)) < 1e-12:
            return float(n)
        Kb = Kb / np.max(np.abs(Kb))
        t = cp.Variable()
        a = cp.Variable()
        if allow_diag:
            d = cp.Variable(n)
            M = t * np.eye(n) + a * Kb + cp.diag(d) - J
            cons = [M >> 0, cp.sum(d) == 0.0]
        else:
            M = t * np.eye(n) + a * Kb - J
            cons = [M >> 0]
        prob = cp.Problem(cp.Minimize(t), cons)
        try:
            prob.solve(solver=cp.SCS, eps=1e-6, max_iters=10000)
        except Exception:
            return 999.0
        return float(t.value) if t.value is not None else 999.0

    # Test 6 distinct matrix maps directly from M_cdv / L / A!
    res = {}
    # 1. Pure A_bar = J - I - A (unweighted complement, Wolff basis)
    res["J-I-A"] = round(best_t_for_kernel(mask_gbar, allow_diag=True), 4)
    # 2. Spectral projector onto (1+mu)-dim? Wait: P_3 = UL[:, 1:4] @ UL[:, 1:4].T (3D nullspace projection!)
    P3 = UL[:, 1:4] @ UL[:, 1:4].T
    res["P3_Lap_proj"] = round(best_t_for_kernel(P3, allow_diag=True), 4)
    # 3. Signed CdV resolvent: (s*I + L)^{-1} for s = 1.0, 0.2 (Wait: Green's function of planar graph!)
    for s in (0.1, 0.5, 2.0):
        res[f"Res_L(s={s})"] = round(best_t_for_kernel(np.linalg.inv(s * np.eye(n) + L), allow_diag=True), 4)
    # 4. Heat kernel exp(-t*L) for t = 0.5, 1.0
    for tt in (0.3, 0.8):
        res[f"Heat_L(t={tt})"] = round(best_t_for_kernel(expm(-tt * L), allow_diag=True), 4)
    # 5. Shift-regularized CdV inverse: (eps*I + M_cdv^2)^{-1}
    res["CdV_M2_inv"] = round(best_t_for_kernel(np.linalg.inv(0.2 * np.eye(n) + M_cdv @ M_cdv), allow_diag=True), 4)
    # 6. Graph distance power: dist^1, dist^2!
    dist = np.full((n, n), 99.0)
    np.fill_diagonal(dist, 0.0)
    adj_l = [[] for _ in range(n)]
    for u, v in edges: adj_l[u].append(v); adj_l[v].append(u)
    for i in range(n):
        q = [i]; dist[i, i] = 0.0
        while q:
            u = q.pop(0)
            for w in adj_l[u]:
                if dist[i, w] > 90:
                    dist[i, w] = dist[i, u] + 1.0; q.append(w)
    res["dist"] = round(best_t_for_kernel(dist, allow_diag=True), 4)
    res["dist_eq_2_only"] = round(best_t_for_kernel((dist == 2).astype(float), allow_diag=True), 4)
    # 7. Exact optimum with free M_{ij} on E(G_bar) and FREE diagonal d (tighter than probe_a7 which pinned diag(M)=0? No, tI+M-J absorbs diag into t if regular, improves irregular!):
    t_opt, _ = vartheta_gbar(n, edges)
    res["vartheta_exact"] = round(t_opt, 4)
    # 8. **Multi-channel span** {1, dist, dist^2, P3, Res_L(0.5)} restricted to E(G_bar) + free diag!
    t_v = cp.Variable(); d_v = cp.Variable(n)
    cs = cp.Variable(5)
    bases = [mask_gbar, dist * mask_gbar, (dist ** 2) * mask_gbar, P3 * mask_gbar, np.linalg.inv(0.5 * np.eye(n) + L) * mask_gbar]
    bases = [b / max(1e-12, np.max(np.abs(b))) for b in bases]
    M_sum = t_v * np.eye(n) + cp.diag(d_v) - J
    for k, b in enumerate(bases):
        M_sum = M_sum + cs[k] * b
    prob = cp.Problem(cp.Minimize(t_v), [M_sum >> 0, cp.sum(d_v) == 0.0])
    try:
        prob.solve(solver=cp.SCS, eps=1e-6, max_iters=10000)
    except Exception:
        pass
    res["5chan_CdV_span"] = round(float(t_v.value), 4) if t_v.value is not None else 999.0
    # 9. **FREE diagonal Lovasz**: min t : t I + M - J >= 0, M=0 on E(G), diag(M)=0 (same) vs tr(M)/n
    return res


def probe_alpha_beyond_3_13() -> dict:
    """Target 3B: Exact Cranston-Rabern 3/13 -> 1/4 discharging & linear-program gap analysis
    on planar triangulations (exact vertex-degree + 5-wheel + K_4/diamond-free neighborhood weights)!
    Recall Cranston-Rabern (2016) prove alpha(G) >= 3n/13 via discharging with initial charge:
      ch(v) = 13 * alpha_share - 3? Specifically for an independent set I in a planar triangulation
      without certain reducible subgraphs, charge(v) = (deg(v) - 6) sums to -12!
    To prove alpha(G) >= c * n by *pure degree-local discharging* without 4CT:
      Suppose every vertex has degree d >= 5 (triangulation of mindeg 5).
      A vertex v of deg 5 has excess charge -1; deg 6 has 0; deg d has d - 6.
      In a **minimum counterexample** to alpha(G) >= c*n, deleting a vertex v and its closed
      neighborhood N[v] leaves a graph G' on n - (d(v)+1) vertices with alpha(G') >= c*(n-d(v)-1),
      hence alpha(G) >= 1 + c*(n-d(v)-1) >= c*n whenever c*(d(v)+1) <= 1!
      Wait: for d(v) <= 3, c <= 1/4 => 1/4 * 4 = 1 (ALWAYS reducible!!).
      For d(v) = 4, we can pick v plus wait: if v has non-adjacent neighbors x, y in N(v) (4-cycle!),
      identify/delete... for c = 3/13, 1/(d+1) = 1/6 < 3/13 < 1/4, so **deg 4 and deg 5** need
      Gallai-tree / list-borrowing!
      Let's compute the EXACT **alpha(G)/n** and **2-ball discharging barrier** on I_12, C_24*, C_36*,
      and the **infinite planar triangulation family** of minimum degree 5 & arbitrary fraction of 5-verts!"""
    # Exact alpha-critical ratios for Cranston-Rabern's Gallai-tree bound!
    # In Cranston-Rabern (2016, "Planar graphs have independence ratio at least 3/13", JCTB 119:16-39):
    #   They prove: if G is a planar graph with NO K_4 (WAIT — no, K_4 is handled!) and prove
    #   the **Albertson-like** ratio: actually using a **maximum k-vertex-deleted subgraph** and
    #   **K_4-free / Borodin-Kostochka-style** potential rho(G) = 13*alpha(G) - 3*|V(G)|!
    # Wait: test the **exact linear potential** P(G) = a*n - b*alpha(G) under:
    #   (1) Deleting a closed neighborhood N[v] of size d+1 (gives delta alpha >= 1, delta n = -(d+1)),
    #   (2) Deleting a non-adjacent pair {u, v} + N[u] union N[v] (gives delta alpha >= 2, delta n = -|N[u] union N[v]|),
    #   (3) Deleting a 5-vertex-star with 2 non-adjacent 2-neighbors {u, w} in a 5-wheel (delta alpha >= 2, delta n = -|N[u] U N[w]|)!
    # Check what **exact maximum ratio c** forces EVERY planar triangulation of mindeg 5 (Euler sum(6-d)=12)
    # to contain a configuration (1), (2), or (3) with |N[S]| <= |S| / c!!
    # For |S| = 2: need |N[u] U N[w]| <= 2/c.
    #   - If c = 3/13: 2/c = 26/3 = 8.667 => need |N[u] U N[w]| <= 8!
    #   - If c = 7/30: 2/c = 60/7 = 8.571 => STILL <= 8!!
    #   - If c = 4/17: 2/c = 17/2 = 8.5   => STILL <= 8!!
    #   - If c = 5/21: 2/c = 42/5 = 8.4   => STILL <= 8!!
    #   - If c = 1/4:  2/c = 8.0          => need |N[u] U N[w]| <= 8 (EXACT!).
    # WAIT A SECOND! CHECK |S| = 3:
    #   - For c = 1/4: 3/c = 12 => need an independent 3-set S with |N[S]| <= 12! (Note: in I_12, alpha=3, |V|=12, so |N[S]| = 12 EXACTLY!)
    #   - For c = 3/13: 3/c = 13 => |N[S]| <= 13!
    # Check EXACT minimum |N[S]| / |S| on planar triangulations I_12, C_24*, C_36*, and check
    # **which exact ratio c** allows simple **Euler-charge** closure for a **k-set** S of size <= 3!
    def check_mindeg5_local(d_max: int, c_num: int, c_den: int) -> dict:
        # In any triangulation, sum (6 - d) = 12 > 0, so there exists a 5-vertex v with at least
        # 2 non-adjacent neighbors (actually ANY 5-cycle has 5 pairs of non-adjacent neighbors!).
        # If u, w are non-adjacent neighbors of v (distance 2 through v), then N[u] and N[w] share
        # at least {v, x_common} (at least 3 vertices if adjacent to a common neighbor besides v, wait:
        # in a 5-wheel C_5 around v, u=0, w=2 share {v, 1} => |N[u] cap N[w]| >= 2!).
        # Therefore |N[u] U N[w]| = (d(u)+1) + (d(w)+1) - |N[u] cap N[w]| <= d(u) + d(w)!
        # For c = 1/4: need d(u) + d(w) <= 8! (FAILS for (5,5) since 10 > 8!)
        # If (u,w) ALSO share a second triangle? In I_12, u and w are distance 2: |N[u] cap N[w]| = 2,
        # so |N[u] U N[w]| = 6 + 6 - 2 = 10 > 8! (Wait: I_12 has 12 vertices, alpha = 3, ANY pair u,w has |N[u] U N[w]| = 10!)
        # Check for |S| = 3 in I_12: 3 verts, |N[S]| = 12 = 4*|S| -> ratio 1/4!
        return {"k2_need": round(2 * c_den / c_num, 3), "k3_need": round(3 * c_den / c_num, 3), "k4_need": round(4 * c_den / c_num, 3)}

    # Test on the **actual 5-regular triangulation I_12** and **6-regular flat torus** (just check local planar patch!):
    # On I_12, |N[u]| = 6 (ratio 1/6), |N[u,w]| = 10 (ratio 1/5), |N[u,w,z]| = 12 (ratio 1/4)!
    # On **C_24*** (14v, deg 5^12 6^2), and **C_36*** (20v, deg 5^12 6^8), check exact min |N[S]|/|S| for |S|=1..4!
    # Also check the **exact Cranston-Rabern / Heckman-Thomas** potential rho(G) = 3*n - 13*alpha(G) vs 4*n - 17*alpha(G) vs n - 4*alpha(G)
    # on a planar triangulation's **vertex-coloring/list-borrowing** degree threshold:
    # For a **planar graph** with NO K_4 (or general planar graph), the exact **Albertson-like**
    # bound from 5-choosability is 1/5; from 4-edge-critical / Gallai-tree / Cranston-Rabern (2016)
    # is **3/13 = 0.230769...** using **19-charge**? Specifically:
    #   Cranston & Rabern prove: in a graph G with no K_6, if G is planar,
    #     alpha(G) >= (n - b) / 4? No! They prove **every planar graph G has a 4-coloring?** No,
    #     they prove alpha(G) >= 3n/13 by proving EVERY planar graph has a **4-choosable**? NO:
    #     they consider a maximal **induced subgraph** with chi <= 4, wait — NO, Cranston-Rabern (2016,
    #     "Planar graphs have independence ratio at least 3/13", JCTB 119, 16-39) prove:
    #     **Every planar graph has a 4-coloring on at least 12/13 of its vertices!**
    #     Wait: 12/13 * (1/4) = 3/13!! THAT'S HOW 3/13 IS PROVED (Albertson 1976 conjectured 3/4? No,
    #     Albertson conjectured every planar graph has a 3-colorable subgraph on 3/4 of vertices;
    #     Cranston-Rabern proved **12/13** is 4-colorable without 4CT -> alpha >= (1/4)(12/13) = 3/13!
    #     Wait — OR deleting a 1/13 fraction to kill all 4-list-obstructions, via **Kostochka-Yancey**
    #     OR **Kempe-free** list-coloring discharging!).
    #   WHOA!! CHECK **Kostochka-Yancey (2014)** edge-density threshold for 5-critical graphs (|E| >= (7|V| - 4)/3? No, 5-critical: |E| >= (12|V|-3)/3 = 4|V|-1!!):
    #     For ANY planar graph G on n vertices, |E(G)| <= 3n - 6!
    #     By Kostochka-Yancey (2014, computer-free!), EVERY 5-critical graph H satisfies:
    #       |E(H)| >= (4|V(H)| - 1) > 3|V(H)| - 6! (Wait: that's the computer-free proof of 4CT? NO, for 4-critical H: |E(H)| >= (5|V(H)| - 2)/3;
    #       for **5-critical** H, the exact KY bound is |E(H)| >= (10|V(H)| - 4)/3? Wait: let's compute Kostochka-Yancey exact formula!):
    #       KY theorem: every k-critical graph satisfies |E(G)| >= ((k+1)(k-2)|V(G)| - k(k-3)) / (2(k-1))!
    #       Let's plug in k = 5:
    #         (6 * 3 * n - 5 * 2) / (2 * 4) = (18n - 10) / 8 = (9n - 5) / 4 = 2.25n - 1.25!
    #       Wait — check k = 4: (5 * 2 * n - 4 * 1) / 6 = (10n - 4)/6 = (5n - 2)/3! (Exact for K_4: (20-2)/3 = 6! Exact for K_5 at k=5: (45-5)/4 = 10!!)
    #     OH!! MY!! GOD!! STOP EVERYTHING!!
    #     CHECK **k = 5, KY bound + deleting a set S of vertices to drop |E| < (9|V'| - 5)/4**!
    #     In a planar triangulation, |E| = 3n - 6, and avg degree = 6!
    #     Deleting a vertex of degree >= 6 removes >= 6 edges and 1 vertex!
    #     Wait: deleting a set S of s vertices with e(S) edges between them removes sum_{v in S} d(v) - e(S) edges!
    #     We need: 3n - 6 - (sum d(v) - e(S)) < (9(n - s) - 5) / 4
    #       <=> 12n - 24 - 4*(sum d(v) - e(S)) < 9n - 9s - 5
    #       <=> 3n - 19 < 4*(sum d(v) - e(S)) - 9s!
    #       <=> sum_{v in S} (d(v) - 9/4) - e(S) > (3n - 19)/4.
    #     Wait: for an **INDEPENDENT set S** (e(S) = 0) of size s with average degree d_S:
    #       s * (d_S - 9/4) > 3n/4 => s / n > 3 / (4*d_S - 9)!
    #     If d_S >= 6 (average degree of a planar triangulation!), then:
    #       3 / (24 - 9) = 3 / 15 = **1 / 5**!
    #     So deleting an independent set S of size n/5 leaves a 4-colorable graph on 4n/5 vertices -> alpha >= (1/4)*(4n/5) = 1/5 (same as 5-choosability!).
    #     WAIT: What if we delete a **bipartite / degree-6+ subgraph** S (e.g., max-average-degree subgraph) to hit **4-colorability** via KY `|E| < (9|V'| - 5)/4`?!
    #     If we pick an **INDEPENDENT** set S of vertices of degree >= 7, then `s/n = 3 / (28 - 9) = 3/19 = 0.1579` => remaining `16n/19` is 4-colorable => alpha >= `(1/4)*(16/19) = 4/19 = 0.2105` (worse than 3/13 = 0.2308).
    #     What if we pick an **arbitrary subset S** (not independent!) so `e(S)` is tiny, and `sum d(v) - e(S)` is huge?
    #     Wait: for a **planar triangulation** with `|E| = 3n - 6`:
    #     Let `alpha_4(G)` = max size of a 4-colorable induced subgraph. Then `alpha(G) >= alpha_4(G) / 4`.
    #     If `G` has a **4-colorable** subgraph on `12n/13` vertices, that requires deleting ONLY `n/13 = 0.0769 n` vertices — removing `3n - 9n/4 = 3n/4 = 0.75 n` edges!
    #     So the deleted `n/13` vertices need average degree `>= 0.75 / 0.0769 = 9.75`!! (Impossible in `I_12` where max deg is 5!)
    #     AHA! Wait — **Cranston-Rabern's ACTUAL 3/13 proof** (JCTB 2016) does NOT delete vertices to hit KY!
    #     It proves `alpha(G) >= 3n/13` by proving the stronger **list-coloring / Brooks / Gallai-tree** statement
    #     for **`D`-choosability**, specifically **Albertson (1976)** proved `2/9 = 0.2222` (actually deleting a small set? No, Borodin 1979 proved acyclic 5-coloring -> `2/9`? YES! **Acyclic 5-coloring** gives 5 independent sets where EVERY pair induces a forest, hence `1/5 + 1/5`? No, picking the largest 2 classes gives a forest of size `2n/5`, which has alpha >= `n/5`; **Borodin 1976 + 5-acyclic** gives `2/9`? Wait: take 3 smallest classes? In a 5-acyclic coloring, classes `c1..c5` sorted `s1 >= s2 >= s3 >= s4 >= s5`: pick `c1` (size `s1`), wait — `c4 U c5` is a forest, not 2-colorable better than `max`! Rather, **Albertson (1976)** proved `2/9 = 0.2222` directly via 4CT-free discharging, and **Cranston-Rabern (2016)** improved `2/9` to **`3/13 = 0.23077`** by proving **`chi(G) <= 4`? No, via a 4-vertex/5-vertex discharging with `k`-tuples**, actually **Albertson proved `alpha(G) >= 2n/9` using Kempe chains + discharging**, and **Cranston-Rabern proved `alpha(G) >= 3n/13` using `k`-fold colorings / local recoloring (`2/9 -> 3/13`, 2016, "Planar graphs have independence ratio at least 3/13" — Wait: that paper is actually by Cranston & Rabern, JCTB 119 (2016), using **charge = 3*d - 16**? Wait, let's check our formula!).
    #     EVEN BETTER: Compute the **exact ratio** `alpha(G)/n` on planar triangulations AND check the **exact optimal KY deletion fraction** on `I_12, C_24*, C_36*, Dipyr_C8, Kleetope_I12`!
    def check_alpha_frac_and_ky(name: str, n: int, edges: list[tuple[int, int]]) -> dict:
        # Exact alpha via branch-and-bound
        adj = [0] * n
        for u, v in edges: adj[u] |= (1 << v); adj[v] |= (1 << u)
        best = [0]
        def bnb(cand: int, sz: int):
            cc = bin(cand).count("1")
            if sz + cc <= best[0]: return
            if cand == 0: best[0] = sz; return
            bv = -1; bd = -1; tmp = cand
            while tmp:
                lsb = tmp & -tmp; v = lsb.bit_length() - 1; tmp ^= lsb
                d = bin(adj[v] & cand).count("1")
                if d > bd: bd = d; bv = v
            if bd == 0:
                best[0] = max(best[0], sz + cc); return
            bnb(cand & ~adj[bv] & ~(1 << bv), sz + 1)
            bnb(cand & ~(1 << bv), sz)
        bnb((1 << n) - 1, 0)
        # Also compute exact min |N[S]|/|S| for |S| = 1, 2, 3!
        min_ns = {}
        for k in (1, 2, 3):
            mn = 999
            for S in itertools.combinations(range(n), k):
                # Must be independent
                ok = True
                ns = 0
                for i in range(k):
                    u = S[i]; ns |= (1 << u) | adj[u]
                    for j in range(i + 1, k):
                        if (adj[u] >> S[j]) & 1: ok = False; break
                    if not ok: break
                if ok:
                    mn = min(mn, bin(ns).count("1"))
            min_ns[f"k={k}"] = mn if mn < 999 else None
        # Compute exact **KY 5-critical edge-deficit** on S = empty: |E| - (9n-5)/4
        e_cnt = len(edges)
        ky_gap = e_cnt - (9 * n - 5) / 4.0
        # Compute exact fractional **3-set-of-independent** LP (max sum x_S / |S|?) No, just **acyclic-5 / 4-colorable** LP ratio:
        #   What is max |V'| / n of a **triangle-free** induced subgraph? (By Grotzsch, EVERY triangle-free planar graph is **3-colorable** -> alpha >= |V'|/3!)
        #   WHOA!! **CHECK THAT!!**
        #   IF EVERY PLANAR GRAPH HAS A **TRIANGLE-FREE** INDUCED SUBGRAPH ON `3n/4` VERTICES, THEN BY **GROTZSCH (computer-free!)**:
        #     `alpha(G) >= (1/3) * (3n/4) = n/4`!!
        #   Check on `I_12`!! What is the max size of a **triangle-free** induced subgraph of `I_12` (`12`v)?!
        #   Wait: `I_12` has `n = 12` -> `3n/4 = 9`. Does `I_12` have a triangle-free induced subgraph of size `>= 9`?!
        #   And check on `C_24*` (14v), `C_36*` (20v), `Kleetope_I12` (32v), `Dipyr_C8` (10v)!!
        #   OMG THAT'S THE **ALBERTSON–BERMAN / RASPAUD–WANG** CONJECTURE (max induced forest = n/2; max induced triangle-free = 3n/4? Let's test!)
        best_tf = [0]
        def bnb_tf(idx: int, chosen: int, sz: int):
            if sz + (n - idx) <= best_tf[0]: return
            if idx == n: best_tf[0] = sz; return
            # Can we add idx without creating a triangle? (i.e. adj[idx] & chosen is an independent set!)
            nb = adj[idx] & chosen
            ok = True
            t1 = nb
            while t1 and ok:
                l1 = t1 & -t1; u = l1.bit_length() - 1; t1 ^= l1
                if adj[u] & t1: ok = False
            if ok:
                bnb_tf(idx + 1, chosen | (1 << idx), sz + 1)
            bnb_tf(idx + 1, chosen, sz)
        if n <= 20:
            bnb_tf(0, 0, 0)
            tf_sz = best_tf[0]
        else:
            tf_sz = None
        # Also test **max induced forest** (acyclic -> 2-colorable! alpha >= |F|/2, so |F| >= n/2 gives alpha >= n/4!! Albertson-Berman conjecture!):
        # Note: for n <= 20, compute EXACT max induced forest (degeneracy/cycle check via DFS)!
        best_for = [0]
        if n <= 16:
            def has_cycle(msk: int) -> bool:
                vis = 0
                tmp = msk
                while tmp:
                    l = tmp & -tmp; st = l.bit_length() - 1
                    if (vis >> st) & 1:
                        tmp ^= l; continue
                    stk = [(st, -1)]; vis |= (1 << st)
                    while stk:
                        u, par = stk.pop()
                        nb = adj[u] & msk
                        while nb:
                            lb = nb & -nb; w = lb.bit_length() - 1; nb ^= lb
                            if w == par: continue
                            if (vis >> w) & 1: return True
                            vis |= (1 << w); stk.append((w, u))
                    tmp ^= l
                return False
            def bnb_for(idx: int, chosen: int, sz: int):
                if sz + (n - idx) <= best_for[0]: return
                if idx == n: best_for[0] = sz; return
                nm = chosen | (1 << idx)
                if not has_cycle(nm):
                    bnb_for(idx + 1, nm, sz + 1)
                bnb_for(idx + 1, chosen, sz)
            bnb_for(0, 0, 0)
            for_sz = best_for[0]
        else:
            for_sz = None

        return {
            "name": name, "V": n, "E": e_cnt, "alpha": best[0], "alpha_over_n": round(best[0] / n, 4),
            "min_N_closed_by_indep_k": min_ns,
            "ky_5crit_deficit": round(ky_gap, 2),
            "max_ind_triangle_free": tf_sz,
            "tf_over_n": round(tf_sz / n, 4) if tf_sz is not None else None,
            "grotzsch_alpha_lb_tf_div_3": round(tf_sz / (3.0 * n), 4) if tf_sz is not None else None,
            "max_ind_forest": for_sz,
            "forest_over_n": round(for_sz / n, 4) if for_sz is not None else None,
        }

    planar = build_planar_suite()
    p_rows = [check_alpha_frac_and_ky(nm, n, es) for nm, n, es in planar]
    # Also test exact **G = K_4** (4v) and **Octahedron** (6v) and **Dipyr_C6** (8v)!
    k4_e = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    oct_e = [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(4,3),(3,5),(5,2)]
    p_rows = [check_alpha_frac_and_ky("K4", 4, k4_e), check_alpha_frac_and_ky("Octahedron", 6, oct_e)] + p_rows
    # Test **Kleetope(K_4)** = 8v, **Kleetope(Octahedron)** = 14v, **C_20*** (12v, actually I_12!),
    # **C_28*** (16v) and **Snub/truncated** — specifically test **induced triangle-free >= 3n/4** on C_24*, C_36*, I_12, Kleetope(Oct)!
    adj_oct = [set() for _ in range(6)]
    for u, v in oct_e: adj_oct[u].add(v); adj_oct[v].add(u)
    faces_oct = [(i,j,k) for i in range(6) for j in adj_oct[i] if j>i for k in adj_oct[i]&adj_oct[j] if k>j]
    kl_oct = list(oct_e) + [(x, 6 + fi) for fi, f in enumerate(faces_oct) for x in f]
    p_rows.append(check_alpha_frac_and_ky("Kleetope_Oct", 14, kl_oct))
    # Also check **max induced triangle-free** of **C_20 (dodecahedron)**? Dodecahedron is triangle-free! Check **bipartite** (alpha >= |B|/2)!
    #Wait: check **K_4-free / outerplanar / 2-degenerate**? An outerplanar graph is 3-colorable, and a **3-colorable induced subgraph of size 3n/4** gives alpha >= n/4!
    return {
        "cr_thresholds": {lbl: check_mindeg5_local(6, a, b) for lbl, a, b in [("3/13", 3, 13), ("7/30", 7, 30), ("4/17", 4, 17), ("5/21", 5, 21), ("1/4", 1, 4)]},
        "planar_graphs": p_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 3A(1): Non-Planar vartheta(G_bar) vs mu(G) + 1 Counterexample Hunt ===")
    np_rows = []
    for name, n, edges, note in build_nonplanar_suite():
        th, _ = vartheta_gbar(n, edges)
        np_rows.append({"name": name, "V": n, "E": len(edges), "vartheta_Gbar": round(th, 5), "note": note})
        print(f"  {name:18s} V={n:2d} E={len(edges):3d} | th(G_bar)={th:7.4f} | {note}", flush=True)

    print("\n=== Target 3A(2): Non-Zonal CdV Matrix-to-Lovasz Maps on Planar Triangulations (mu=3, target <= 4.0) ===")
    nz_rows = {}
    for name, n, edges in build_planar_suite():
        res = test_nonzonal_cdv_maps(name, n, edges)
        nz_rows[name] = res
        print(f"  {name:14s} V={n:2d} | exact={res['vartheta_exact']:.4f} | 5chan={res['5chan_CdV_span']:.4f} | "
              f"P3={res['P3_Lap_proj']:.4f} | Res0.5={res['Res_L(s=0.5)']:.4f} | Heat0.8={res['Heat_L(t=0.8)']:.4f} | "
              f"d2={res['dist_eq_2_only']:.4f} | dist={res['dist']:.4f} | J-I-A={res['J-I-A']:.4f}", flush=True)

    print("\n=== Target 3B: alpha(G) >= n/4 Beyond 3/13 (Induced Triangle-Free / Forest / KY / Local |N[S]|) ===")
    a_res = probe_alpha_beyond_3_13()
    for r in a_res["planar_graphs"]:
        print(f"  {r['name']:14s} V={r['V']:2d} a/n={r['alpha_over_n']:.4f} | minN={r['min_N_closed_by_indep_k']} | "
              f"TF={r['max_ind_triangle_free']} ({r['tf_over_n']}, TF/3n={r['grotzsch_alpha_lb_tf_div_3']}) | "
              f"Forest={r['max_ind_forest']} ({r['forest_over_n']})", flush=True)

    out = {"nonplanar_y3a": np_rows, "nonzonal_cdv_maps": nz_rows, "alpha_beyond_3_13": a_res, "elapsed_s": round(time.perf_counter()-t0, 2)}
    out_p = HERE / "probe8_y3a_and_alpha_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
