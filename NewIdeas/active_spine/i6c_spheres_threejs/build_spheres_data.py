#!/usr/bin/env python3
"""
Builds spheres_data.js for the interactive Three.js I6C Spheres Explorer:
  - 8 certified I6C spheres directly from i6c_sphere_bank_v2.json
    (I12, B6_V14, V19_Front3, T30, Pentakis V32, AdvRSST V37, T72, G132)
  - 3 exact Non-I6C counterexample spheres showing each way I6C can fail:
    (1) Separating 3-cycle (V=13, kleetope cap on 1 face of I12)
    (2) Separating 4-cycle (V=13, edge-bisection on I12 -> kappa=4)
    (3) Nontrivial 5-cut (V=19, two I12s glued along a 5-cycle -> kappa=5, NOT I6C!)

Computes symmetric 3D unit-sphere embeddings (Fiedler spectral init + spherical spring/repulsion),
exact vertex degrees, Euler checks, dual polyhedron centroids/edges, and exact proper 4-colorings.
"""
import json
import math
from collections import Counter, deque
from pathlib import Path
import numpy as np

REPO = Path(__file__).resolve().parents[3]
BANK_PATH = REPO / "NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/i6c_sphere_bank_v2.json"
OUT_JS = Path(__file__).resolve().parent / "spheres_data.js"


def faces_to_adj(V, faces):
    adj = [set() for _ in range(V)]
    for a, b, c in faces:
        adj[a].update((b, c))
        adj[b].update((a, c))
        adj[c].update((a, b))
    return [sorted(s) for s in adj]


def orient_faces(V, faces):
    """Orient all triangular faces consistently outward (for clean Three.js Mesh normals)."""
    edge_to_faces = {}
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            key = (min(u, v), max(u, v))
            edge_to_faces.setdefault(key, []).append(fi)
    oriented = [None] * len(faces)
    oriented[0] = tuple(faces[0])
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = oriented[fi]
        for u, v in ((a, b), (b, c), (c, a)):
            key = (min(u, v), max(u, v))
            for fj in edge_to_faces[key]:
                if oriented[fj] is not None:
                    continue
                fa, fb, fc = faces[fj]
                # Neighbor must traverse (v, u) in opposite direction
                cyc = (fa, fb, fc)
                ok = False
                for k in range(3):
                    if cyc[k] == v and cyc[(k + 1) % 3] == u:
                        oriented[fj] = cyc
                        ok = True
                        break
                if not ok:
                    oriented[fj] = (fa, fc, fb)
                q.append(fj)
    return [list(f) for f in oriented]


def embed_on_sphere(V, faces, adj, iters=600):
    """Smooth spherical embedding: 3D spectral init (Fiedler eigenvectors) + spherical relaxation."""
    A = np.zeros((V, V), dtype=np.float64)
    for u in range(V):
        for v in adj[u]:
            A[u, v] = 1.0
    D = np.diag(A.sum(axis=1))
    L = D - A
    eigvals, eigvecs = np.linalg.eigh(L)
    # Use 2nd, 3rd, 4th smallest eigenvectors
    X = eigvecs[:, 1:4].copy()
    # Normalize onto S^2
    norms = np.linalg.norm(X, axis=1, keepdims=True)
    norms[norms < 1e-9] = 1.0
    X = X / norms

    edges = [(u, v) for u in range(V) for v in adj[u] if u < v]
    # Target edge length roughly sqrt(4*pi / (F * sqrt(3)/4)) ~ 2.6 / sqrt(V)
    l0 = 2.4 / math.sqrt(max(V, 12))
    rep_k = 0.08 * (l0 ** 2)
    dt = 0.12 if V <= 40 else (0.08 if V <= 80 else 0.05)

    for step in range(iters):
        F_net = np.zeros_like(X)
        # Edge springs (attract/repel to balanced chord length)
        for u, v in edges:
            diff = X[v] - X[u]
            dist = np.linalg.norm(diff) + 1e-9
            # Pull toward target length with gentle Hooke spring
            f = 0.55 * (dist - l0) * (diff / dist)
            F_net[u] += f
            F_net[v] -= f
        # Vectorized all-pairs Coulomb repulsion on S^2
        diff_mat = X[:, None, :] - X[None, :, :]  # (V, V, 3)
        dist2 = np.sum(diff_mat ** 2, axis=2) + 0.015
        np.fill_diagonal(dist2, 1e9)
        inv = rep_k / (dist2 ** 1.5)
        F_net += np.sum(diff_mat * inv[:, :, None], axis=1)

        # Project force to tangent plane of S^2
        radial = np.sum(F_net * X, axis=1, keepdims=True) * X
        F_tan = F_net - radial
        # Damp step
        step_scale = dt * (0.996 ** step)
        X = X + step_scale * np.clip(F_tan, -0.5, 0.5)
        X = X - X.mean(axis=0, keepdims=True) * 0.15
        X = X / (np.linalg.norm(X, axis=1, keepdims=True) + 1e-12)

    # Ensure outward face orientation via signed volume
    vol = 0.0
    for a, b, c in faces:
        vol += float(np.dot(X[a], np.cross(X[b], X[c])))
    if vol < 0:
        faces = [[a, c, b] for a, b, c in faces]

    return np.round(X, 5).tolist(), faces


def four_color_dsatur(V, adj):
    """Exact DSATUR backtracking 4-coloring."""
    colors = [-1] * V
    nbr_cols = [set() for _ in range(V)]
    degs = [len(adj[u]) for u in range(V)]
    # Fix vertex 0 = 0 and a neighbor = 1
    u0 = max(range(V), key=lambda u: degs[u])
    colors[u0] = 0
    for w in adj[u0]:
        nbr_cols[w].add(0)
    u1 = adj[u0][0]
    colors[u1] = 1
    for w in adj[u1]:
        nbr_cols[w].add(1)

    steps = [0]

    def dfs(colored_count):
        if colored_count == V:
            return True
        steps[0] += 1
        if steps[0] > 400000:
            return False
        # Pick uncolored vertex with max saturation, tie-break max degree
        best = -1
        best_key = (-1, -1)
        for u in range(V):
            if colors[u] == -1:
                k = (len(nbr_cols[u]), degs[u])
                if k > best_key:
                    best_key = k
                    best = u
        used = nbr_cols[best]
        for c in range(4):
            if c not in used:
                colors[best] = c
                added = []
                for w in adj[best]:
                    if colors[w] == -1 and c not in nbr_cols[w]:
                        nbr_cols[w].add(c)
                        added.append(w)
                if dfs(colored_count + 1):
                    return True
                for w in added:
                    nbr_cols[w].remove(c)
                colors[best] = -1
        return False

    ok = dfs(2)
    assert ok, f"4-coloring failed for V={V}"
    for u in range(V):
        for v in adj[u]:
            assert colors[u] != colors[v]
    return colors


def build_non_i6c_sep3(i12_faces):
    """Subdivide face 0 of I12 with a new degree-3 vertex -> separating triangle."""
    faces = [list(f) for f in i12_faces]
    a, b, c = faces.pop(0)
    v_new = 12
    faces.extend([[a, b, v_new], [b, c, v_new], [c, a, v_new]])
    return 13, faces, [a, b, c], [v_new], [u for u in range(12) if u not in (a, b, c)]


def build_non_i6c_sep4(i12_faces):
    """Split an edge (a, b) shared by two faces of I12 with a degree-4 vertex -> separating 4-cycle."""
    faces = [list(f) for f in i12_faces]
    # Find two faces sharing edge (0, u)
    a, b = faces[0][0], faces[0][1]
    shared = []
    for idx, f in enumerate(faces):
        if a in f and b in f:
            shared.append(idx)
    assert len(shared) == 2
    f1, f2 = faces[shared[0]], faces[shared[1]]
    c = [x for x in f1 if x not in (a, b)][0]
    d = [x for x in f2 if x not in (a, b)][0]
    for idx in sorted(shared, reverse=True):
        faces.pop(idx)
    v_new = 12
    faces.extend([[a, c, v_new], [c, b, v_new], [b, d, v_new], [d, a, v_new]])
    return 13, faces, [a, c, b, d], [v_new], [u for u in range(12) if u not in (a, b, c, d)]


def build_non_i6c_nontriv5(i12_faces):
    """
    Glue two icosahedra along a 5-ring (delete vertex 0 from copy A and vertex 0 from copy B,
    identify their 5-ring links in cyclic order):
      V = 11 + 11 - 5 = 17, E = 45, F = 30.
    Every vertex has degree >= 5 (kappa = 5, ZERO sep 3- or 4-cycles!),
    YET fails I6C because the equatorial 5-cycle has 6 vertices on Side A and 6 vertices on Side B!
    """
    facesA = [list(f) for f in i12_faces]
    # Extract cyclic 5-ring around vertex 0 in I12
    ring_edges = []
    remA = []
    for f in facesA:
        if 0 in f:
            other = [x for x in f if x != 0]
            ring_edges.append(tuple(other))
        else:
            remA.append(f)
    # Order ring_edges into a 5-cycle
    adjR = {}
    for u, v in ring_edges:
        adjR.setdefault(u, []).append(v)
        adjR.setdefault(v, []).append(u)
    ring = [ring_edges[0][0]]
    while len(ring) < 5:
        cur = ring[-1]
        nxt = [x for x in adjR[cur] if x not in ring][0]
        ring.append(nxt)
    # Relabel copy A (vertices 1..11 -> 0..10): ring gets indices 0..4, sideA interior gets 5..10
    sideA_orig = [u for u in range(1, 12) if u not in ring]
    mapA = {ring[i]: i for i in range(5)}
    for i, u in enumerate(sideA_orig):
        mapA[u] = 5 + i
    # Copy B uses same ring 0..4 (reversed orientation for outward normals) and interior 11..16
    mapB = {ring[i]: i for i in range(5)}
    for i, u in enumerate(sideA_orig):
        mapB[u] = 11 + i
    new_faces = []
    for a, b, c in remA:
        new_faces.append([mapA[a], mapA[b], mapA[c]])
        new_faces.append([mapB[a], mapB[c], mapB[b]])  # mirrored orientation
    return 17, new_faces, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]


def pack_sphere(sid, title, subtitle, category, is_i6c, kappa, role, V, faces,
                rsst_hits=None, cut_cycle=None, side_a=None, side_b=None, iters=650):
    faces = orient_faces(V, faces)
    adj = faces_to_adj(V, faces)
    pos, faces = embed_on_sphere(V, faces, adj, iters=iters)
    degs = [len(adj[u]) for u in range(V)]
    E = sum(degs) // 2
    F = len(faces)
    assert V - E + F == 2, f"Euler failed for {sid}: {V}-{E}+{F}"
    cnt = Counter(degs)
    deg_sig = " ".join(f"{d}^{cnt[d]}" for d in sorted(cnt))
    colors = four_color_dsatur(V, adj)
    edges = [[u, v] for u in range(V) for v in adj[u] if u < v]

    # Dual polyhedron centroids & dual edges
    pos_np = np.array(pos, dtype=np.float64)
    dual_pos = []
    for a, b, c in faces:
        c3 = pos_np[a] + pos_np[b] + pos_np[c]
        c3 = c3 / (np.linalg.norm(c3) + 1e-12)
        dual_pos.append(np.round(c3, 5).tolist())
    edge_map = {}
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            k = (min(u, v), max(u, v))
            edge_map.setdefault(k, []).append(fi)
    dual_edges = [[pair[0], pair[1]] for pair in edge_map.values() if len(pair) == 2]

    return {
        "id": sid,
        "title": title,
        "subtitle": subtitle,
        "category": category,
        "is_i6c": is_i6c,
        "kappa": kappa,
        "role": role,
        "V": V,
        "E": E,
        "F": F,
        "deg_sig": deg_sig,
        "rsst_hits": rsst_hits,
        "pos": pos,
        "faces": faces,
        "edges": edges,
        "adj": adj,
        "degs": degs,
        "colors": colors,
        "dual_pos": dual_pos,
        "dual_edges": dual_edges,
        "cut_cycle": cut_cycle or [],
        "side_a": side_a or [],
        "side_b": side_b or [],
    }


def main():
    bank = {it["name"]: it for it in json.loads(BANK_PATH.read_text(encoding="utf-8"))}
    i12 = bank["B5_Gyro_V12"]

    entries = []

    # 8 Certified I6C spheres from our actual research bank
    specs = [
        ("I12", "Icosahedron (I12)", "Smallest possible I6C sphere", "B5_Gyro_V12",
         "Minimal I6C triangulation: every vertex has degree 5 (positive curvature +1), zero separating 3/4-cycles, and every 5-cycle is just the trivial link of a single vertex."),
        ("B6_V14", "Gyro-Hexagonal (V14)", "Minimal {5, 6} I6C sphere", "B6_Gyro_V14",
         "Next-smallest I6C sphere: adds two opposite degree-6 poles while keeping all 12 pentagons intact (total Euler curvature remains +12)."),
        ("V19", "V19 Counterexample", "Falsified Law 3C-L1 (Front 3)", "V19_Front3",
         "Our exact 19-vertex strict I6C sphere (5^14 6^3 7^2, 0 nontrivial 5-cuts across all 11,628 5-subsets) that constructively falsified Law 3C-L1 (0/24 1-cycle Tait neighbors reduce k)."),
        ("T30", "Kleetope T30 (V30)", "Degree-8 forcing wall (5^24 8^6)", "Snub_Bip4_V30",
         "Kleetoped Truncated Cube: zero degree-6 or degree-7 vertices! Avoids all 323 max-degree <= 7 RSST configurations, proving degree-8 reducers are unavoidable."),
        ("Pentakis32", "Pentakis Dodecahedron (V32)", "Fullerene dual (5^12 6^20)", "Leap_B5_V32",
         "Dual of the C60-family truncated icosahedron (buckyball): Birkhoff-diamond-free I6C triangulation where pentagons sit isolated inside a flat hexagonal sea."),
        ("Adv37", "Adversarial {5,6,7} (V37)", "Benders Steinitz evader", "AdvRSST_01_V37",
         "Adversarial {5, 6, 7} I6C sphere discovered by our Tabu Benders edge-flip search to push the certified RSST hitting-set lower bound up to N* >= 11."),
        ("T72", "Kleetope T72 (V72)", "Degree-10 forcing wall (5^60 10^12)", "Snub_B5_V72",
         "Kleetoped Truncated Dodecahedron: avoids all 621 max-degree <= 9 RSST configurations, proving reducers with degree >= 10 are unavoidable."),
        ("G132", "Zero-Kempe Wall G132 (V132)", "Paper 2 Lean 4 theorem (5^120 15^12)", "Clust3_B5_V132",
         "Our flagship 132-vertex Lean-verified I6C triangulation (20 T6 tiles glued around 12 degree-15 hubs): NO hub-avoiding disk patch of ANY ring size is Zero-Kempe reducible over R!"),
    ]

    for sid, title, sub, bname, role in specs:
        it = bank[bname]
        iters = 700 if it["V"] <= 40 else (500 if it["V"] <= 80 else 380)
        print(f"Embedding {sid} (V={it['V']})...")
        entries.append(pack_sphere(
            sid, title, sub, "I6C", True, 5, role,
            it["V"], it["faces"], rsst_hits=it["rsst633_hit_count"], iters=iters
        ))

    # 3 Non-I6C counterexample spheres showing every failure mode
    V3, F3, c3, sa3, sb3 = build_non_i6c_sep3(i12["faces"])
    print("Embedding NonI6C_Sep3...")
    entries.append(pack_sphere(
        "NonI6C_Sep3", "NOT I6C: Separating 3-Cycle", "Fails 4-connectivity (kappa = 3)",
        "Non-I6C", False, 3,
        "Placing a degree-3 vertex inside a face of I12 creates a separating triangle (red). Removing those 3 cycle vertices splits the sphere into Side A (1 vertex) and Side B (9 vertices). In 4CT minimal counterexamples, separating 3-cycles are trivially reducible!",
        V3, F3, cut_cycle=c3, side_a=sa3, side_b=sb3, iters=650
    ))

    V4, F4, c4, sa4, sb4 = build_non_i6c_sep4(i12["faces"])
    print("Embedding NonI6C_Sep4...")
    entries.append(pack_sphere(
        "NonI6C_Sep4", "NOT I6C: Separating 4-Cycle", "Fails 5-connectivity (kappa = 4)",
        "Non-I6C", False, 4,
        "Splitting an edge with a degree-4 vertex creates a separating 4-cycle (red). A minimal counterexample to 4CT cannot contain any separating 4-cycle either (Birkhoff 1913: any 4-ring reduces by one Kempe swap).",
        V4, F4, cut_cycle=c4, side_a=sa4, side_b=sb4, iters=650
    ))

    V5, F5, c5, sa5, sb5 = build_non_i6c_nontriv5(i12["faces"])
    print("Embedding NonI6C_NonTriv5...")
    entries.append(pack_sphere(
        "NonI6C_NonTriv5", "NOT I6C: Nontrivial 5-Cut", "kappa = 5, YET NOT I6C!",
        "Non-I6C", False, 5,
        "The subtle heart of 'Internally 6-Connected': gluing two icosahedra along an equatorial 5-cycle gives min-degree 5 and kappa = 5 (NO sep 3- or 4-cycles!), YET the red equatorial 5-cycle has 6 vertices on Side A AND 6 vertices on Side B (both >= 2!). Birkhoff (1913) proved minimal counterexamples cannot have nontrivial 5-cuts either — every 5-cycle must bound a single vertex!",
        V5, F5, cut_cycle=c5, side_a=sa5, side_b=sb5, iters=700
    ))

    OUT_JS.write_text("export const SPHERES = " + json.dumps(entries, separators=(",", ":")) + ";\n", encoding="utf-8")
    print(f"Wrote {OUT_JS} ({OUT_JS.stat().st_size / 1024:.1f} KB, {len(entries)} spheres)")


if __name__ == "__main__":
    main()
