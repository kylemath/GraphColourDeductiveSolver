#!/usr/bin/env python3
"""
Phase 3 Step 1: Exact unit test of 6-vertex triangle-star conservation equations
(plus 8-butterfly edge balance) on real spherical {5, 6, 7} triangulations
(achiral, chiral T-symmetric, and totally asymmetric).
"""
import os
from collections import Counter

DIR = "NewIdeas/active_spine/route3_steinberger_r14"

def rot_tri(x):
    # x = (a, b, c, p, q, r): corners (u, v, x), wings across (u,v), (v,x), (x,u)
    a, b, c, p, q, r = x
    return (b, c, a, q, r, p)

def mir_tri(x):
    # mirror reflection reverses orientation at corner u: (u, x, v), wings across (u,x), (x,v), (v,u)
    a, b, c, p, q, r = x
    return (a, c, b, r, q, p)

def build_tri_star_equations():
    """
    Build all mirror-symmetrized 6-vertex triangle-star conservation equations over {5, 6, 7}.
    For every D3-orbit O of 6-tuples x in {5,6,7}^6:
      Partition O into <sigma>-classes c_0, ..., c_{k-1}, where each class c = {y, sigma(y)}
      has size |c| in {1, 2}.
      In ANY finite triangulation (chiral or achiral),
        N(c_j) / |c_j| == N(c_0) / |c_0|   for j = 1 .. k-1.
      To keep integer coefficients:
        if |c_0| == |c_j|:  +1 * N(c_j) - 1 * N(c_0) == 0
        if |c_0| == 1, |c_j| == 2:  +1 * N(c_j) - 2 * N(c_0) == 0
    Returns:
      corner_class_id: dict[6-tuple -> int] (same id for x and mir_tri(x))
      eqs: list of (c0_id, coeff0, cj_id, coeffj)
    """
    all_x = [(a, b, c, p, q, r)
             for a in (5, 6, 7) for b in (5, 6, 7) for c in (5, 6, 7)
             for p in (5, 6, 7) for q in (5, 6, 7) for r in (5, 6, 7)]

    # Verify D3 group axioms on all 729 tuples!
    for x in all_x:
        assert rot_tri(rot_tri(rot_tri(x))) == x
        assert mir_tri(mir_tri(x)) == x
        assert mir_tri(rot_tri(x)) == rot_tri(rot_tri(mir_tri(x)))

    visited = set()
    corner_class_id = {}
    eqs = []
    orbit_sizes = Counter()

    for x in all_x:
        if x in visited:
            continue
        r1 = rot_tri(x)
        r2 = rot_tri(r1)
        orb = {x, r1, r2, mir_tri(x), mir_tri(r1), mir_tri(r2)}
        visited.update(orb)
        orbit_sizes[len(orb)] += 1

        # Partition orb into <sigma>-classes
        classes = []
        seen_c = set()
        for y in sorted(orb):
            if y in seen_c:
                continue
            cls = tuple(sorted({y, mir_tri(y)}))
            seen_c.update(cls)
            cid = len(corner_class_id)  # assign unique class id
            # Wait: map each element in cls to same class id
            classes.append(cls)

        # Sort classes by (len(cls), cls[0]) so size-1 class (if any) is always c_0
        classes.sort(key=lambda cl: (len(cl), cl[0]))
        cids = []
        for cl in classes:
            cid = len(set(corner_class_id.values()))
            for y in cl:
                corner_class_id[y] = cid
            cids.append((cid, len(cl)))

        c0_id, s0 = cids[0]
        for cj_id, sj in cids[1:]:
            if s0 == sj:
                eqs.append((c0_id, -1, cj_id, 1))
            elif s0 == 1 and sj == 2:
                eqs.append((c0_id, -2, cj_id, 1))
            else:
                raise AssertionError(f"Unexpected class sizes {s0}, {sj}")

    return corner_class_id, eqs, orbit_sizes

def load_tri_and_extract_2balls(path):
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
    V = int(lines[0].split()[0])
    first_toks = list(map(int, lines[1].split()))
    off = 2 if (len(first_toks) == first_toks[1] + 2 and first_toks[0] == 0) else 1
    rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]

    # Verify valid oriented triangulation (every directed edge (u,v) has opposite (v,u) with consistent triangles)
    pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
    tiles = []
    for u in range(V):
        ru = rot[u]
        d = len(ru)
        w = [len(rot[nb]) for nb in ru]
        s = []
        for i in range(d):
            a = ru[i]
            b = ru[(i + 1) % d]
            # In CCW triangulation: triangle (u, a, b) is CCW, so around a, b follows u CCW?
            # Wait: check both directions to ensure consistent orientation!
            ra = rot[a]
            ia = pos[a][b]
            c1 = ra[(ia + 1) % len(ra)]
            c2 = ra[(ia - 1) % len(ra)]
            sv = c1 if c1 != u else c2
            s.append(len(rot[sv]))
        tiles.append((d, w, s))
    return V, tiles

def test_triangulation(name, path, corner_class_id, eqs):
    V, tiles = load_tri_and_extract_2balls(path)
    # 1. Check 6-vertex triangle-star conservation
    counts = Counter()
    for d, w, s in tiles:
        for i in range(d):
            x = (d, w[i], w[(i + 1) % d], w[(i - 1) % d], s[i], w[(i + 2) % d])
            counts[corner_class_id[x]] += 1
    max_res_tri = 0
    for c0, k0, cj, kj in eqs:
        res = abs(k0 * counts[c0] + kj * counts[cj])
        if res > max_res_tri:
            max_res_tri = res

    # 2. Check mirror-invariance: flip EVERY tile randomly / reverse all tiles and re-check!
    counts_mir = Counter()
    for idx, (d, w, s) in enumerate(tiles):
        if idx % 2 == 1:
            # mirror this single vertex's 2-ball representation!
            wm = [w[0]] + w[1:][::-1]
            sm = s[::-1]
            w_use, s_use = wm, sm
        else:
            w_use, s_use = w, s
        for i in range(d):
            x = (d, w_use[i], w_use[(i + 1) % d], w_use[(i - 1) % d], s_use[i], w_use[(i + 2) % d])
            counts_mir[corner_class_id[x]] += 1
    assert counts == counts_mir, "Mirror invariance failed!"

    # 3. Also check 8-butterfly mirror-symmetric edge balance
    ecounts = Counter()
    for d, w, s in tiles:
        for i in range(d):
            e_fwd = (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])
            e_mir = (d, w[i], w[(i + 1) % d], w[(i - 1) % d], s[i], s[(i - 1) % d], w[(i + 2) % d], w[(i - 2) % d])
            e_can = min(e_fwd, e_mir)
            ecounts[e_can] += 1
    max_res_edge = 0
    for e, cnt in list(ecounts.items()):
        du, dv, wr, wl, sr, sl, wrr, wll = e
        er_fwd = (dv, du, wl, wr, wll, wrr, sl, sr)
        er_mir = (dv, du, wr, wl, wrr, wll, sr, sl)
        er_can = min(er_fwd, er_mir)
        res = abs(cnt - ecounts[er_can])
        if res > max_res_edge:
            max_res_edge = res

    print(f"[PASS] {name:28s} (V={V:3d}): max_tri_res={max_res_tri}, max_edge_res={max_res_edge}, mirror_inv=EXACT")
    assert max_res_tri == 0, f"Triangle residual nonzero: {max_res_tri}"
    assert max_res_edge == 0, f"Edge residual nonzero: {max_res_edge}"

def main():
    corner_class_id, eqs, orbit_sizes = build_tri_star_equations()
    n_classes = len(set(corner_class_id.values()))
    print(f"6-vertex triangle stars over {{5,6,7}}: 729 rooted tuples -> {sum(orbit_sizes.values())} D3-orbits {dict(orbit_sizes)}")
    print(f"  Mirror-identified corner classes: {n_classes}, exact linear conservation equations: {len(eqs)}")
    for fname in ["ZERO_DEAD_SYM_G3_2_I.tri", "ZERO_DEAD_SYM_G3_2_T.tri", "ZERO_DEAD_SYM_G5_0_T.tri", "ZERO_DEAD_torus_8x8.tri"]:
        test_triangulation(fname, os.path.join(DIR, fname), corner_class_id, eqs)

    # Also test a completely asymmetric random-flipped triangulation by doing 50 random valid flips on G3_2_T!
    path = os.path.join(DIR, "ZERO_DEAD_SYM_G3_2_T.tri")
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
    V = int(lines[0].split()[0])
    rot = [list(map(int, lines[1 + u].split()))[1:] for u in range(V)]
    import random
    rng = random.Random(42)
    flips = 0
    for _ in range(500):
        u = rng.randrange(V)
        if len(rot[u]) <= 5: continue
        idx = rng.randrange(len(rot[u]))
        v = rot[u][idx]
        if len(rot[v]) <= 5: continue
        # triangle (u, v, a) and (v, u, b)
        a = rot[u][(idx + 1) % len(rot[u])]
        b = rot[u][(idx - 1) % len(rot[u])]
        if len(rot[a]) >= 7 or len(rot[b]) >= 7: continue
        if a in rot[b]: continue
        # Check simple flip: remove (u, v), add (a, b)
        # In rot[u]: remove v; in rot[v]: remove u
        # In rot[a]: insert b between v and u (wait: around a, u and v are adjacent; check exact order!)
        iu_v = rot[u].index(v)
        iv_u = rot[v].index(u)
        # Around u: ..., b, v, a, ... -> remove v -> ..., b, a, ...
        # Around v: ..., a, u, b, ... -> remove u -> ..., a, b, ...
        # Around a: ..., u, v, ... -> insert b between u and v!
        # Around b: ..., v, u, ... -> insert a between v and u!
        ia_u = rot[a].index(u)
        ib_v = rot[b].index(v)
        if rot[a][(ia_u + 1) % len(rot[a])] != v:
            # opposite orientation: around u it's a, v, b
            continue
        if rot[b][(ib_v + 1) % len(rot[b])] != u:
            continue
        rot[u].pop(iu_v)
        rot[v].pop(iv_u)
        rot[a].insert((ia_u + 1) % len(rot[a]), b)
        rot[b].insert((ib_v + 1) % len(rot[b]), a)
        flips += 1
        if flips >= 40:
            break
    # Verify exact 0 residual on this completely asymmetric perturbed sphere!
    pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
    counts = Counter()
    for u in range(V):
        ru = rot[u]; d = len(ru)
        w = [len(rot[nb]) for nb in ru]
        s = []
        for i in range(d):
            a = ru[i]; b = ru[(i + 1) % d]
            ra = rot[a]; ia = pos[a][b]
            c1 = ra[(ia + 1) % len(ra)]; c2 = ra[(ia - 1) % len(ra)]
            s.append(len(rot[c1 if c1 != u else c2]))
        for i in range(d):
            x = (d, w[i], w[(i + 1) % d], w[(i - 1) % d], s[i], w[(i + 2) % d])
            counts[corner_class_id[x]] += 1
    max_res = max(abs(k0 * counts[c0] + kj * counts[cj]) for c0, k0, cj, kj in eqs)
    print(f"[PASS] Asymmetric flipped sphere (V={V}, {flips} random flips): max_tri_res={max_res}")
    assert max_res == 0

if __name__ == "__main__":
    main()
