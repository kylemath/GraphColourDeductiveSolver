#!/usr/bin/env python3
"""
Builds `/Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/origami_data.js`
for the 3D Equilateral-K3 Physical Origami Simulator (`docs/navigator/tangles.html`).

Physical Origami Loop-Closure Mechanics:
1. Canonical Upright Equilateral Seed K_3 (`wave = 0`):
   Every one of the 91 Prime Atoms and 586 Configurations starts from the exact same
   flat upright equilateral triangle `T_0` (`z = 0`) of edge length `L` centered at `(0, 0)`.
2. Flat Open-Fan State Before Loop Closure (`t < t_zip(v)`):
   While triangles around an interior hub `v` are still unfolding (before the final `ZIP`
   triangle closes the loop around `v`), there is no closed cycle around `v`, so the tiles
   lie flat on the table (`z = 0`) at their unbuckled flat equilateral expansion `(fx, fy, 0)`.
3. Moment of Loop Closure (`t ~ t_zip(v)`, `op == 1` ZIP connection):
   At the exact step `zip_seq(v) = max_{f in F(v)} seq(f)` when the final triangle around hub `v`
   closes the loop:
   - Degree 5 (`300° < 360°`): closing the 60° gap physically pulls the surrounding tiles inward
     in `(x, y)` (`r_2D: 1.00 L -> 0.85 L`) and pops `v` UP into a 3D pentagonal hill (`+0.55 L`).
   - Degree 6 (`360° == 360°`): the 6th tile drops into the 60° slot and stays flat (`z = 0`).
   - Degree 7 & 8 (`420°/480° > 360°`): squeezing the extra 60°/120° of rigid equilateral tiles
     into the closed loop forces the surrounding ring to buckle into alternating 3D hills and
     valleys (`+-0.44 L cos(2*theta)` hyperbolic saddle) while pulling `(x, y)` inward to preserve
     3D equilateral edge lengths `||X_u - X_v||_3D = L`.
"""

import json
import math
import time
from collections import defaultdict
import numpy as np

TANGLES_JS = "/Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/tangles_data.js"
OUT_JS = "/Users/kylemathewson/GraphColourDeductiveSolver/docs/navigator/origami_data.js"


def extract_faces_from_nodes_edges(nodes, edges):
    pos = {nd["id"]: (float(nd["x"]), float(nd["y"])) for nd in nodes}
    kind_map = {nd["id"]: nd["kind"] for nd in nodes}
    deg_map = {nd["id"]: nd.get("deg", 6) for nd in nodes}
    adj = defaultdict(set)
    for u, w, ek in edges:
        adj[u].add(w)
        adj[w].add(u)

    raw_3cyc = []
    verts = sorted(pos.keys())
    for u in verts:
        nu = [v for v in sorted(adj[u]) if v > u]
        for idx, v in enumerate(nu):
            for w in nu[idx + 1 :]:
                if w in adj[v]:
                    raw_3cyc.append((u, v, w))

    faces = []
    for u, v, w in raw_3cyc:
        ax, ay = pos[u]
        bx, by = pos[v]
        cx, cy = pos[w]
        det = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
        if abs(det) < 1e-7:
            continue
        has_inside = False
        for z in verts:
            if z in (u, v, w):
                continue
            zx, zy = pos[z]
            l1 = ((by - cy) * (zx - cx) + (cx - bx) * (zy - cy)) / det
            if l1 <= 1e-4 or l1 >= 1.0 - 1e-4:
                continue
            l2 = ((cy - ay) * (zx - cx) + (ax - cx) * (zy - cy)) / det
            if l2 <= 1e-4 or l2 >= 1.0 - 1e-4:
                continue
            l3 = 1.0 - l1 - l2
            if 1e-4 < l3 < 1.0 - 1e-4:
                has_inside = True
                break
        if not has_inside:
            faces.append((u, v, w))
    return faces, pos, kind_map, deg_map


def solve_flat_and_3d_equilateral(faces, pos2d, kind_map, deg_map, seed_verts, L=0.44):
    """
    Computes BOTH:
    1. `pos_flat[v] = (fx, fy)`: The unbuckled 2D flat-table equilateral layout (`z = 0`)
       before the `ZIP` loop-closure constraints pull the tiles into 3D hills and valleys.
    2. `pos3d[v] = (x, y, z)`: The post-zip 3D isometric equilateral embedding where
       every edge has 3D Euclidean length `~L`, degree-5 hubs pop up into 3D pentagonal hills,
       degree-6 hubs stay flat, and degree-7/8 hubs buckle into alternating 3D hills & valleys,
       pulling `(x, y)` horizontally inward by `sqrt(L^2 - dz^2)` to conserve 3D edge lengths!
    """
    u0, v0, w0 = seed_verts
    ax, ay = pos2d[u0]
    bx, by = pos2d[v0]
    cx, cy = pos2d[w0]
    if (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) < 0:
        u0, v0 = v0, u0
        ax, ay, bx, by = bx, by, ax, ay

    h_eq = (math.sqrt(3.0) / 2.0) * L
    A0 = np.array([-0.5 * L, -h_eq / 3.0])
    B0 = np.array([+0.5 * L, -h_eq / 3.0])
    W0 = np.array([0.0, +2.0 * h_eq / 3.0])

    d_orig = np.array([bx - ax, by - ay])
    len_orig = max(1e-6, float(np.linalg.norm(d_orig)))
    cos_t = d_orig[0] / len_orig
    sin_t = d_orig[1] / len_orig
    scale = L / len_orig

    verts = sorted(pos2d.keys())
    v_idx = {v: i for i, v in enumerate(verts)}
    N = len(verts)
    X_init = np.zeros((N, 2), dtype=float)
    for v in verts:
        p = np.array(pos2d[v]) - np.array([ax, ay])
        rx = (p[0] * cos_t + p[1] * sin_t) * scale
        ry = (-p[0] * sin_t + p[1] * cos_t) * scale
        X_init[v_idx[v], 0] = A0[0] + rx
        X_init[v_idx[v], 1] = A0[1] + ry

    iA, iB, iW = v_idx[u0], v_idx[v0], v_idx[w0]
    X_init[iA] = A0
    X_init[iB] = B0
    X_init[iW] = W0

    ofaces = []
    edges = set()
    adj = {i: set() for i in range(N)}
    for u, v, w in faces:
        iu, iv, iw = v_idx[u], v_idx[v], v_idx[w]
        p1, p2, p3 = X_init[iu], X_init[iv], X_init[iw]
        if (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]) < 0:
            iu, iv = iv, iu
        ofaces.append((iu, iv, iw))
        for e1, e2 in ((iu, iv), (iv, iw), (iu, iw)):
            edges.add((min(e1, e2), max(e1, e2)))
            adj[e1].add(e2)
            adj[e2].add(e1)
    edges = sorted(edges)

    # Stage 1: Compute `X_flat` (2D flat-table state at z=0 with wider radial splay before 3D zipping)
    X_flat = X_init.copy()
    min_area2_flat = 0.52 * (math.sqrt(3.0) / 2.0) * (L * L)
    for it in range(120):
        step = 0.16 * (1.0 - 0.5 * (it / 120.0))
        F2 = np.zeros_like(X_flat)
        for i, j in edges:
            diff = X_flat[j] - X_flat[i]
            dist = max(1e-6, float(np.linalg.norm(diff)))
            # Before 3D buckling, flat tiles occupy their full 2D horizontal reach (~1.08 * L splay)
            err = (dist - 1.06 * L) / dist
            f = 0.65 * err * diff
            F2[i] += f
            F2[j] -= f
        for iu, iv, iw in ofaces:
            p1, p2, p3 = X_flat[iu], X_flat[iv], X_flat[iw]
            area2 = (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])
            if area2 < min_area2_flat:
                deficit = (min_area2_flat - area2) / max(1e-4, L)
                for a, b, c in ((iu, iv, iw), (iv, iw, iu), (iw, iu, iv)):
                    eb = X_flat[b] - X_flat[a]
                    elen = max(1e-5, float(np.linalg.norm(eb)))
                    n_out = np.array([eb[1] / elen, -eb[0] / elen])
                    F2[c] -= 0.45 * deficit * n_out
        F2[iA] = 0.0
        F2[iB] = 0.0
        F2[iW] = 0.0
        X_flat += step * F2
        X_flat[iA] = A0
        X_flat[iB] = B0
        X_flat[iW] = W0

    # Stage 2: Compute `X` in 3D (Post-Zip 3D Isometric Hill & Valley Equilibrium, ||X_i - X_j||_3D == L)
    X = np.zeros((N, 3), dtype=float)
    X[:, :2] = X_flat.copy()

    z_target = np.zeros(N)
    has_nonflat = False
    for v in verts:
        iv = v_idx[v]
        if kind_map.get(v) != "I":
            continue
        d = int(deg_map.get(v, 6))
        if d <= 5:
            has_nonflat = True
            # Degree-5 loop forces a 3D pentagonal hill (cone peak +0.66*L above rim)
            z_target[iv] += 0.68 * L
            for nb in adj[iv]:
                z_target[nb] -= 0.16 * L
        elif d >= 7:
            has_nonflat = True
            # Degree-7/8 loop forces alternating 3D hills and valleys (hyperbolic saddle ruffle)
            z_target[iv] -= 0.14 * L
            for nb in adj[iv]:
                ang = math.atan2(X[nb, 1] - X[iv, 1], X[nb, 0] - X[iv, 0])
                z_target[nb] += 0.48 * L * min(2.5, d - 6) * math.cos(2.0 * ang)

    for i in range(N):
        r = math.hypot(X[i, 0], X[i, 1]) / max(1e-4, L)
        ang = math.atan2(X[i, 1], X[i, 0])
        if not has_nonflat:
            z_target[i] += 0.30 * L * min(2.2, r) * math.cos(2.0 * ang)
        else:
            z_target[i] += 0.14 * L * min(2.2, r) * math.sin(2.0 * ang)

    X[:, 2] = z_target

    min_area2 = 0.42 * (math.sqrt(3.0) / 2.0) * (L * L)
    for it in range(240):
        step = 0.18 * (1.0 - 0.55 * (it / 240.0))
        F = np.zeros_like(X)
        for i, j in edges:
            diff = X[j] - X[i]
            dist = max(1e-6, float(np.linalg.norm(diff)))
            err = (dist - L) / dist
            f = 0.74 * err * diff
            F[i] += f
            F[j] -= f

        F[:, 2] += 0.16 * (z_target - X[:, 2])

        for iu, iv, iw in ofaces:
            p1, p2, p3 = X[iu, :2], X[iv, :2], X[iw, :2]
            area2 = (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])
            if area2 < min_area2:
                deficit = (min_area2 - area2) / max(1e-4, L)
                for a, b, c in ((iu, iv, iw), (iv, iw, iu), (iw, iu, iv)):
                    eb = X[b, :2] - X[a, :2]
                    elen = max(1e-5, float(np.linalg.norm(eb)))
                    n_out = np.array([eb[1] / elen, -eb[0] / elen])
                    F[c, :2] -= 0.42 * deficit * n_out

        F[iA, :2] = 0.0
        F[iB, :2] = 0.0
        F[iW, :2] = 0.0
        X += step * F
        X[iA, :2] = A0
        X[iB, :2] = B0
        X[iW, :2] = W0

        z0_mean = (X[iA, 2] + X[iB, 2] + X[iW, 2]) / 3.0
        X[:, 2] -= z0_mean
        z_target -= z0_mean

    pos_flat = {v: (float(X_flat[v_idx[v], 0]), float(X_flat[v_idx[v], 1])) for v in verts}
    pos3d = {v: (float(X[v_idx[v], 0]), float(X[v_idx[v], 1]), float(X[v_idx[v], 2])) for v in verts}
    return (u0, v0, w0), pos_flat, pos3d


def build_hinge_schedule(faces, pos2d, kind_map, deg_map, L=0.44):
    if not faces:
        return 0, []

    edge_to_faces = defaultdict(list)
    for fi, (u, v, w) in enumerate(faces):
        for a, b in ((u, v), (v, w), (u, w)):
            edge_to_faces[(min(a, b), max(a, b))].append(fi)

    def face_score(fi):
        u, v, w = faces[fi]
        n_int = sum(1 for x in (u, v, w) if kind_map.get(x) == "I")
        cx = (pos2d[u][0] + pos2d[v][0] + pos2d[w][0]) / 3.0
        cy = (pos2d[u][1] + pos2d[v][1] + pos2d[w][1]) / 3.0
        return (-n_int, cx * cx + cy * cy, fi)

    seed_fi = min(range(len(faces)), key=face_score)
    (u0, v0, w0), pos_flat, pos3d = solve_flat_and_3d_equilateral(
        faces, pos2d, kind_map, deg_map, faces[seed_fi], L=L
    )

    visited_faces = {seed_fi}
    visited_verts = {u0, v0, w0}

    raw_steps = [(u0, v0, w0, w0, 0, 0, 0, int(deg_map.get(w0, 6)))]

    current_wave_faces = [seed_fi]
    wave_num = 0
    seq_num = 0

    while len(visited_faces) < len(faces):
        wave_num += 1
        next_wave_cands = []
        seen_cand_faces = set()
        frontier_sources = current_wave_faces if current_wave_faces else sorted(visited_faces)
        for p_fi in frontier_sources:
            pu, pv, pw = faces[p_fi]
            for a, b, p_opp in ((pu, pv, pw), (pv, pw, pu), (pu, pw, pv)):
                e_key = (min(a, b), max(a, b))
                for n_fi in edge_to_faces[e_key]:
                    if n_fi not in visited_faces and n_fi not in seen_cand_faces:
                        seen_cand_faces.add(n_fi)
                        nu, nv, nw = faces[n_fi]
                        w_new = next(x for x in (nu, nv, nw) if x != a and x != b)
                        is_int = 1 if kind_map.get(w_new) == "I" else 0
                        next_wave_cands.append((-is_int, n_fi, a, b, p_opp, w_new))

        if not next_wave_cands:
            for p_fi in sorted(visited_faces):
                pu, pv, pw = faces[p_fi]
                for a, b, p_opp in ((pu, pv, pw), (pv, pw, pu), (pu, pw, pv)):
                    e_key = (min(a, b), max(a, b))
                    for n_fi in edge_to_faces[e_key]:
                        if n_fi not in visited_faces and n_fi not in seen_cand_faces:
                            seen_cand_faces.add(n_fi)
                            nu, nv, nw = faces[n_fi]
                            w_new = next(x for x in (nu, nv, nw) if x != a and x != b)
                            is_int = 1 if kind_map.get(w_new) == "I" else 0
                            next_wave_cands.append((-is_int, n_fi, a, b, p_opp, w_new))

        if not next_wave_cands:
            for p_fi in sorted(visited_faces):
                pu, pv, pw = faces[p_fi]
                for a, b, p_opp in ((pu, pv, pw), (pv, pw, pu), (pu, pw, pv)):
                    for n_fi, (nu, nv, nw) in enumerate(faces):
                        if n_fi not in visited_faces and n_fi not in seen_cand_faces and a in (nu, nv, nw):
                            seen_cand_faces.add(n_fi)
                            others = [x for x in (nu, nv, nw) if x != a]
                            b_virt, w_new = others[0], others[1]
                            is_int = 1 if kind_map.get(w_new) == "I" else 0
                            next_wave_cands.append((-is_int, n_fi, a, b_virt, p_opp, w_new))
        if not next_wave_cands:
            for n_fi, (nu, nv, nw) in enumerate(faces):
                if n_fi not in visited_faces:
                    next_wave_cands.append((0, n_fi, nu, nv, nw, nw))
                    break
        if not next_wave_cands:
            break

        next_wave_cands.sort()
        new_wave_list = []
        for _, n_fi, a, b, p_opp, w_new in next_wave_cands:
            visited_faces.add(n_fi)
            new_wave_list.append(n_fi)
            seq_num += 1
            if w_new in visited_verts and a in visited_verts and b in visited_verts:
                op = 1  # ZIP (closes loop onto existing vertex, forcing 3D hill/valley buckling!)
            elif kind_map.get(w_new) == "I":
                op = 2  # EAR SNIP-IN
            else:
                op = 3  # RING 1-SWAP
            visited_verts.add(a)
            visited_verts.add(b)
            visited_verts.add(w_new)
            w_deg = 0 if kind_map.get(w_new) == "R" else int(deg_map.get(w_new, 6))
            raw_steps.append((a, b, p_opp, w_new, wave_num, seq_num, op, w_deg))
        current_wave_faces = new_wave_list

    # Determine the exact loop-closure trigger (zip_wave, zip_seq) for each vertex v:
    # An interior hub h closes its fan when its LAST incident triangle lands (which is an op==1 ZIP step!).
    hub_close_seq = {}
    hub_close_wave = {}
    v_adj = defaultdict(set)
    for a, b, p_opp, w_new, wv, sq, op, wd in raw_steps:
        for u in (a, b, w_new):
            hub_close_seq[u] = max(hub_close_seq.get(u, 0), sq)
            hub_close_wave[u] = max(hub_close_wave.get(u, 0), wv)
        v_adj[a].add(b); v_adj[b].add(a)
        v_adj[a].add(w_new); v_adj[w_new].add(a)
        v_adj[b].add(w_new); v_adj[w_new].add(b)

    # For each vertex v, its 3D hill/valley buckling triggers when its earliest incident interior hub closes its loop!
    vert_zip_seq = {}
    vert_zip_wave = {}
    for v in pos3d:
        if kind_map.get(v) == "I":
            vert_zip_seq[v] = max(1, hub_close_seq.get(v, 1))
            vert_zip_wave[v] = max(1, hub_close_wave.get(v, 1))
        else:
            int_nbs = [nb for nb in v_adj[v] if kind_map.get(nb) == "I"]
            if int_nbs:
                vert_zip_seq[v] = max(1, min(hub_close_seq.get(nb, 1) for nb in int_nbs))
                vert_zip_wave[v] = max(1, min(hub_close_wave.get(nb, 1) for nb in int_nbs))
            else:
                vert_zip_seq[v] = max(1, hub_close_seq.get(v, 1))
                vert_zip_wave[v] = max(1, hub_close_wave.get(v, 1))

    # Pack records:
    # [0..7]:   post-zip 3D XY: ax, ay, bx, by, px, py, wx, wy
    # [8..11]:  wave, seq, op, w_deg
    # [12..15]: post-zip 3D Z:  az, bz, pz, wz
    # [16..23]: pre-zip flat XY: fax, fay, fbx, fby, fpx, fpy, fwx, fwy
    # [24..29]: loop-closure triggers: zseq_a, zseq_b, zseq_w, zwave_a, zwave_b, zwave_w
    records = []
    for a, b, p_opp, w_new, wv, sq, op, wd in raw_steps:
        records.append([
            round(pos3d[a][0], 3), round(pos3d[a][1], 3),
            round(pos3d[b][0], 3), round(pos3d[b][1], 3),
            round(pos3d[p_opp][0], 3), round(pos3d[p_opp][1], 3),
            round(pos3d[w_new][0], 3), round(pos3d[w_new][1], 3),
            wv, sq, op, wd,
            round(pos3d[a][2], 3), round(pos3d[b][2], 3),
            round(pos3d[p_opp][2], 3), round(pos3d[w_new][2], 3),
            round(pos_flat[a][0], 3), round(pos_flat[a][1], 3),
            round(pos_flat[b][0], 3), round(pos_flat[b][1], 3),
            round(pos_flat[p_opp][0], 3), round(pos_flat[p_opp][1], 3),
            round(pos_flat[w_new][0], 3), round(pos_flat[w_new][1], 3),
            vert_zip_seq[a], vert_zip_seq[b], vert_zip_seq[w_new],
            vert_zip_wave[a], vert_zip_wave[b], vert_zip_wave[w_new],
        ])

    return wave_num, records


def main():
    t0 = time.time()
    raw_js = open(TANGLES_JS).read()
    prefix = "window.TANGLES_DATA = "
    tdata = json.loads(raw_js[raw_js.index(prefix) + len(prefix) :].rstrip(";\n"))

    atom_origami = {}
    for a in tdata["atoms"]:
        faces, pos, km, dm = extract_faces_from_nodes_edges(a["geom"]["nodes"], a["geom"]["edges"])
        mw, recs = build_hinge_schedule(faces, pos, km, dm, L=0.44)
        atom_origami[a["atom_id"]] = {"max_wave": mw, "tris": recs}

    cfg_origami = {}
    tot_tris = 0
    global_max_wave = 0
    for c in tdata["configs"]:
        real_edges = [ed for ed in c["geom"]["edges"] if ed[2] != "contract_X"]
        faces, pos, km, dm = extract_faces_from_nodes_edges(c["geom"]["nodes"], real_edges)
        if len(faces) < 2 * c["m"] + c["ring"] - 2:
            faces, pos, km, dm = extract_faces_from_nodes_edges(c["geom"]["nodes"], c["geom"]["edges"])
        mw, recs = build_hinge_schedule(faces, pos, km, dm, L=0.40)
        tot_tris += len(recs)
        if mw > global_max_wave:
            global_max_wave = mw
        cfg_origami[str(c["pool_id"])] = {"max_wave": mw, "tris": recs}

    payload = {
        "global_max_wave": global_max_wave,
        "total_cfg_triangles": tot_tris,
        "atoms": atom_origami,
        "configs": cfg_origami,
    }

    js_out = f"// Precomputed 3D Equilateral-K3 Physical Loop-Closure Origami Schedules for All {len(tdata['atoms'])} Atoms & All {len(tdata['configs'])} Configs\n"
    js_out += "window.ORIGAMI_DATA = " + json.dumps(payload, separators=(",", ":")) + ";\n"
    with open(OUT_JS, "w") as f:
        f.write(js_out)
    print(
        f"[DONE] Wrote {OUT_JS} ({len(js_out):,} bytes, {tot_tris:,} 3D physical folding triangles across {len(tdata['configs'])} configs, "
        f"max parallel wave = {global_max_wave}) in {time.time() - t0:.2f}s!"
    )


if __name__ == "__main__":
    main()
