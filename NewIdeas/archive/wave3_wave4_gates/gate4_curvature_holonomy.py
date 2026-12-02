#!/usr/bin/env python3
"""
Gate 4.2: Euler Curvature kappa(K) vs 2-Cone D-Reducibility across all 633 RSST
configurations + Heawood Z_3 Holonomy Defect Pairing on Goldberg Triangulations
G(1,0) (icosahedron, V=12, F=20) and G(2,0) (V=42, F=80).

Reads directly from `FourColor/Discharging/DischargingData633.lean` + `FastTangleData633.lean`.
"""
from collections import Counter
import os, pathlib, random, re, sys
import numpy as np

REPO = pathlib.Path(os.environ.get("REPO_ROOT", str(pathlib.Path(__file__).resolve().parents[2])))
sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp


def audit_curvature_633():
    _, cfgs = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor/Discharging/DischargingData633.lean")
    )
    ftxt = (REPO / "FourColor/Tangles/FastTangleData633.lean").read_text(encoding="utf-8")
    c_ids = set(int(x) for x in re.findall(r"def eqR_(\d+)\b", ftxt))
    if not c_ids:
        m_cs = re.search(r"def cSpecs384[^=]*:=\s*\[(.*?)\n\]", ftxt, re.S)
        c_ids = set(int(x) for x in re.findall(r"^\s*\((\d+),", m_cs.group(1), re.M))
    assert len(cfgs) == 633 and len(c_ids) == 384

    by_k = {}
    d_dens, c_dens = [], []
    for cid, r, m_int, degs, _ in cfgs:
        kappa = sum(6 - d for d in degs)
        is_c = cid in c_ids
        rec = by_k.setdefault(kappa, [0, 0, []])
        rec[1 if is_c else 0] += 1
        rec[2].append(r)
        (c_dens if is_c else d_dens).append(kappa / r)

    print("=== GATE 4.2a: EULER CURVATURE kappa(K) ACROSS ALL 633 RSST CONFIGS ===")
    print(f"{'kappa':>6s} | {'D-red':>5s} | {'C-red':>5s} | {'% D-red':>7s} | {'avg r':>6s}")
    print("-" * 42)
    for k in sorted(by_k):
        nd, nc, rs = by_k[k]
        print(f"{k:6d} | {nd:5d} | {nc:5d} | {100.0*nd/(nd+nc):6.1f}% | {np.mean(rs):6.2f}")
    print(
        f"Curvature density kappa/r: D-red mean={np.mean(d_dens):.4f} (std={np.std(d_dens):.4f}), "
        f"C-red mean={np.mean(c_dens):.4f} (std={np.std(c_dens):.4f})\n"
    )


def build_icosahedron():
    # 12 vertices (all deg 5), 20 oriented triangular faces (CCW outward)
    faces = []
    for i in range(5):
        a, b = 1 + i, 1 + (i + 1) % 5
        c, d = 6 + i, 6 + (i + 1) % 5
        faces.append((0, a, b))
        faces.append((a, c, b))
        faces.append((b, c, d))
        faces.append((11, d, c))
    return 12, faces


def subdivide_g20(n_v, faces):
    """Loop-subdivide each triangle into 4 triangles -> Goldberg dual G(2,0) (V=42, F=80)."""
    edge_mid = {}
    nxt_v = n_v

    def mid(u, v):
        nonlocal nxt_v
        e = (u, v) if u < v else (v, u)
        if e not in edge_mid:
            edge_mid[e] = nxt_v
            nxt_v += 1
        return edge_mid[e]

    new_faces = []
    for a, b, c in faces:
        ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
        new_faces.extend([(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)])
    return nxt_v, new_faces


def audit_icosahedron_exact():
    n_v, faces = build_icosahedron()
    v_faces = [[] for _ in range(n_v)]
    for fi, (a, b, c) in enumerate(faces):
        for v in (a, b, c):
            v_faces[v].append(fi)
    assert all(len(fs) == 5 for fs in v_faces)

    valid = 0
    charge_dist = Counter()
    for mask in range(1 << len(faces)):
        sig = [1 if (mask & (1 << fi)) else -1 for fi in range(len(faces))]
        charges = []
        ok = True
        for v in range(n_v):
            s = sum(sig[fi] for fi in v_faces[v])
            if s % 3 != 0:
                ok = False
                break
            charges.append(s // 3)
        if ok:
            valid += 1
            charge_dist[(charges.count(1), charges.count(-1))] += 1
    print("=== GATE 4.2b: EXACT Z_3 HEAWOOD HOLONOMY ON G(1,0) ICOSAHEDRON (V=12, F=20) ===")
    print(f"Total Heawood Z_3 solutions: {valid} (= 4-colorings / 24)")
    print(f"Defect charge distribution (n_+1, n_-1): {dict(sorted(charge_dist.items()))}\n")


def random_4coloring(n_v, faces, rng):
    adj = [set() for _ in range(n_v)]
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            adj[u].add(v)
            adj[v].add(u)
    adj_l = [list(s) for s in adj]
    # DSATUR randomized backtracking
    col = [-1] * n_v
    order = list(range(n_v))
    rng.shuffle(order)

    def bt(step):
        if step == n_v:
            return True
        # pick uncolored vertex with max saturation
        best_u, best_sat = -1, -1
        for u in order:
            if col[u] != -1:
                continue
            sat = len({col[nb] for nb in adj_l[u] if col[nb] != -1})
            if sat > best_sat:
                best_sat, best_u = sat, u
        used = {col[nb] for nb in adj_l[best_u] if col[nb] != -1}
        avail = [c for c in range(4) if c not in used]
        rng.shuffle(avail)
        for c in avail:
            col[best_u] = c
            if bt(step + 1):
                return True
        col[best_u] = -1
        return False

    assert bt(0)
    return col


def heawood_sign_of_face(col, face):
    """Map oriented triangle (a, b, c) with 3 distinct colors in {0,1,2,3} to its Z_3 parity in {+1, -1}.
    Under the standard Heawood isomorphism (c0, c1, c2) -> parity of permutation relative to cyclic order."""
    a, b, c = col[face[0]], col[face[1]], col[face[2]]
    missing = 6 - (a + b + c)
    # Remove missing color from [0,1,2,3] with sign (-1)^missing to make oriented 3-cycle consistent across edges!
    rem = [x for x in range(4) if x != missing]
    # cyclic parity of (a,b,c) relative to rem
    idx = [rem.index(a), rem.index(b), rem.index(c)]
    cyc = 1 if (idx in ([0, 1, 2], [1, 2, 0], [2, 0, 1])) else -1
    return cyc if (missing % 2 == 0) else -cyc


def audit_g20_holonomy(n_samples=200):
    n_v, faces = subdivide_g20(*build_icosahedron())
    v_faces = [[] for _ in range(n_v)]
    for fi, (a, b, c) in enumerate(faces):
        for v in (a, b, c):
            v_faces[v].append(fi)
    deg5 = [v for v in range(n_v) if len(v_faces[v]) == 5]
    deg6 = [v for v in range(n_v) if len(v_faces[v]) == 6]
    assert len(deg5) == 12 and len(deg6) == 30 and len(faces) == 80

    rng = random.Random(2026)
    deg5_pairs = Counter()
    deg6_zero = 0
    deg6_tot = 0
    for _ in range(n_samples):
        col = random_4coloring(n_v, faces, rng)
        sig = [heawood_sign_of_face(col, f) for f in faces]
        # Verify Heawood Z_3 conservation mod 3 at EVERY vertex!
        for v in range(n_v):
            assert sum(sig[fi] for fi in v_faces[v]) % 3 == 0
        c5 = [sum(sig[fi] for fi in v_faces[v]) // 3 for v in deg5]
        deg5_pairs[(c5.count(1), c5.count(-1))] += 1
        for v in deg6:
            deg6_tot += 1
            if sum(sig[fi] for fi in v_faces[v]) == 0:
                deg6_zero += 1

    print(f"=== GATE 4.2c: Z_3 HOLONOMY DEFECT PAIRING ON G(2,0) (V=42: 12 deg-5 + 30 deg-6, F=80) ===")
    print(f"Sampled {n_samples} proper 4-colorings (100% Heawood mod-3 conservation verified):")
    print(f"  deg-6 zero-holonomy fraction (3+ / 3-): {deg6_zero}/{deg6_tot} ({100.0*deg6_zero/deg6_tot:.1f}%)")
    print(f"  deg-5 vortex charge distribution (n_+1, n_-1): {dict(sorted(deg5_pairs.items()))}")


if __name__ == "__main__":
    audit_curvature_633()
    audit_icosahedron_exact()
    audit_g20_holonomy(200)
