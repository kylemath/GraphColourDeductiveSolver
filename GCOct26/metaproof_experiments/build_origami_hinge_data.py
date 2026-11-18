#!/usr/bin/env python3
"""
Builds `/Users/fulkanjou/GraphColour/docs/navigator/origami_data.js` for the 3D Origami
Triangle Duplication & 180-Degree Hinge-Fold Animation (`http://localhost:8787/tangles.html`).

For EVERY ONE of the 586 configurations in Verified C = 586 (15,857 total triangles) AND
for EVERY ONE of the 91 Prime Atoms:
  - Starts from ONE single seed triangle `T_0 = (a0, b0, c0)` at wave = 0, step = 0.
  - Every subsequent triangle `T_k = (a, b, w)` identifies its EXACT parent triangle `T_par = (a, b, p)`
    across shared hinge edge `(a, b)`, recording:
      * `(ax, ay), (bx, by)` : shared hinge edge endpoints
      * `(px, py)`           : parent opposite vertex `p` (where the duplicated triangle starts at u=0!)
      * `(wx, wy)`           : target vertex `w` (where the 180-deg hinge fold lands at u=1!)
      * `wave`               : parallel BFS frontier wave index `1, 2, ...` (simultaneous non-conflicting folds!)
      * `seq`                : sequential step index `1 .. n_tris-1` (for one-by-one "In Turn" mode!)
      * `op`                 : `0` = Seed K_3, `1` = Interior/Core Zip, `2` = Interior Ear Snip, `3` = Ring 1-Swap
"""

import json
import time
from collections import defaultdict

TANGLES_JS = "/Users/fulkanjou/GraphColour/docs/navigator/tangles_data.js"
OUT_JS = "/Users/fulkanjou/GraphColour/docs/navigator/origami_data.js"


def extract_faces_from_nodes_edges(nodes, edges):
    """
    Given planar embedded `nodes` (`id, x, y, kind`) and undirected `edges` (`[u, w, ekind]`),
    extract all triangular faces `(u, v, w)` whose cyclic angle order is small/facial!
    Wait: in planar triangulations (configs & closed skeletons), every 3-cycle `[u, v, w]` that contains
    no other vertex inside its 2D triangle `(x, y)` IS an exact facial triangle!
    """
    pos = {nd["id"]: (float(nd["x"]), float(nd["y"])) for nd in nodes}
    kind_map = {nd["id"]: nd["kind"] for nd in nodes}
    deg_map = {nd["id"]: nd.get("deg", 6) for nd in nodes}
    adj = defaultdict(set)
    for u, w, ek in edges:
        if ek == "contract_X" and False:
            continue
        adj[u].add(w)
        adj[w].add(u)

    # Enumerate all 3-cliques (u < v < w) and filter out any separating 3-cycle that encloses another vertex!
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
        # Check if any other vertex lies strictly inside triangle (u, v, w)
        has_inside = False
        for z in verts:
            if z in (u, v, w):
                continue
            zx, zy = pos[z]
            # Barycentric coordinates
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


def build_hinge_schedule(faces, pos, kind_map, deg_map):
    """
    Build a breadth-first wave + sequential schedule of 180-deg triangle hinge folds starting
    from the central-most interior triangle `T_0`!
    Returns `[max_wave, [[ax, ay, bx, by, px, py, wx, wy, wave, seq, op, w_deg], ...]]`.
    """
    if not faces:
        return 0, []

    # Map each undirected edge -> incident faces (at most 2 in a planar triangulation!)
    edge_to_faces = defaultdict(list)
    for fi, (u, v, w) in enumerate(faces):
        for a, b in ((u, v), (v, w), (u, w)):
            edge_to_faces[(min(a, b), max(a, b))].append(fi)

    # Pick seed face closest to centroid (0, 0) with maximum interior vertices
    def face_score(fi):
        u, v, w = faces[fi]
        n_int = sum(1 for x in (u, v, w) if kind_map.get(x) == "I")
        cx = (pos[u][0] + pos[v][0] + pos[w][0]) / 3.0
        cy = (pos[u][1] + pos[v][1] + pos[w][1]) / 3.0
        return (-n_int, cx * cx + cy * cy, fi)

    seed_fi = min(range(len(faces)), key=face_score)
    u0, v0, w0 = faces[seed_fi]

    visited_faces = {seed_fi}
    visited_verts = {u0, v0, w0}
    face_wave = {seed_fi: 0}

    # Record format: `[ax, ay, bx, by, px, py, wx, wy, wave, seq, op, w_deg]`
    # For `seed_fi` (`wave=0, seq=0, op=0`), store its 3 vertices `(u0, v0, w0)` with `px,py = wx,wy = pos[w0]`
    records = [[
        round(pos[u0][0], 3), round(pos[u0][1], 3),
        round(pos[v0][0], 3), round(pos[v0][1], 3),
        round(pos[w0][0], 3), round(pos[w0][1], 3),
        round(pos[w0][0], 3), round(pos[w0][1], 3),
        0, 0, 0, int(deg_map.get(w0, 6)),
    ]]

    current_wave_faces = [seed_fi]
    wave_num = 0
    seq_num = 0

    while len(visited_faces) < len(faces):
        wave_num += 1
        next_wave_cands = []
        # Collect all unvisited faces sharing an edge `(a, b)` with a face in `visited_faces`
        # Prefer faces touching `current_wave_faces` so waves ripple outward smoothly!
        seen_cand_faces = set()
        # Priority 1: adjacent to `current_wave_faces`; fallback: any `visited_faces`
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
            # Fallback across all visited faces if a pocket remained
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
            break

        next_wave_cands.sort()
        new_wave_list = []
        for _, n_fi, a, b, p_opp, w_new in next_wave_cands:
            visited_faces.add(n_fi)
            new_wave_list.append(n_fi)
            seq_num += 1
            if w_new in visited_verts:
                op = 1  # ZIP (closes onto existing vertex!)
            elif kind_map.get(w_new) == "I":
                op = 2  # EAR SNIP-IN (adds interior vertex!)
            else:
                op = 3  # RING 1-SWAP (adds outer ring vertex!)
            visited_verts.add(w_new)
            w_deg = 0 if kind_map.get(w_new) == "R" else int(deg_map.get(w_new, 6))
            records.append([
                round(pos[a][0], 3), round(pos[a][1], 3),
                round(pos[b][0], 3), round(pos[b][1], 3),
                round(pos[p_opp][0], 3), round(pos[p_opp][1], 3),
                round(pos[w_new][0], 3), round(pos[w_new][1], 3),
                wave_num, seq_num, op, w_deg,
            ])
        current_wave_faces = new_wave_list

    return wave_num, records


def main():
    t0 = time.time()
    raw_js = open(TANGLES_JS).read()
    prefix = "window.TANGLES_DATA = "
    tdata = json.loads(raw_js[raw_js.index(prefix) + len(prefix) :].rstrip(";\n"))

    atom_origami = {}
    for a in tdata["atoms"]:
        faces, pos, km, dm = extract_faces_from_nodes_edges(a["geom"]["nodes"], a["geom"]["edges"])
        mw, recs = build_hinge_schedule(faces, pos, km, dm)
        atom_origami[a["atom_id"]] = {"max_wave": mw, "tris": recs}

    cfg_origami = {}
    tot_tris = 0
    global_max_wave = 0
    for c in tdata["configs"]:
        # Filter out non-triangulation `contract_X` diagonals when extracting facial triangles
        real_edges = [ed for ed in c["geom"]["edges"] if ed[2] != "contract_X"]
        # Wait: some C-configs have contract_X on real edges! Keep edge if `u` and `w` are adjacent in triangulation:
        # Actually `extract_faces_from_nodes_edges` already filters out any 3-cycle enclosing a vertex, so keeping all edges is safe unless `contract_X` is a non-edge pair!
        # In `c['rot']` / `m + r`, a planar config with `m` interior and `r` ring has `2m + r - 2` facial triangles.
        faces, pos, km, dm = extract_faces_from_nodes_edges(c["geom"]["nodes"], real_edges)
        if len(faces) < 2 * c["m"] + c["ring"] - 2:
            faces, pos, km, dm = extract_faces_from_nodes_edges(c["geom"]["nodes"], c["geom"]["edges"])
        mw, recs = build_hinge_schedule(faces, pos, km, dm)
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

    js_out = "// Precomputed 3D Origami 180-Deg Hinge-Fold Schedules for All 91 Atoms & All 586 Configs\n"
    js_out += "window.ORIGAMI_DATA = " + json.dumps(payload, separators=(",", ":")) + ";\n"
    with open(OUT_JS, "w") as f:
        f.write(js_out)
    print(
        f"[DONE] Wrote {OUT_JS} ({len(js_out):,} bytes, {tot_tris:,} folding triangles across 586 configs, "
        f"max parallel wave = {global_max_wave}) in {time.time() - t0:.2f}s!"
    )


if __name__ == "__main__":
    main()
