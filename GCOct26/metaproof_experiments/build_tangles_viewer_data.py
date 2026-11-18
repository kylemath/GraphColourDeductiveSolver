#!/usr/bin/env python3
"""
Builds `/Users/fulkanjou/GraphColour/docs/navigator/tangles_data.js` for the interactive
Three.js 3D Atomic Tangle & Gluing Explorer (`http://localhost:8787/tangles.html`).

Computes exact planar embeddings & 4-strand boundary geometry for:
  - All 6 Left Caps (`L_00 .. L_05`)
  - All 37 (4,4)-Strand Bimodules (`M_00 .. M_36`)
  - All 29 Right Caps (`R_00 .. R_28`)
  - All 19 Prime / Degenerate-Cut Configs (`P_00 .. P_18`), decomposed into:
      * 10 Coalesced 1-Vertex "Bowtie" Pinch Configs (`id = 324..567`, the `#73 & #74` Diagonal-Pole Tangles!)
      * 9 Buried-Hub Radial Wheel Configs (`id = 7..240`)
  - All 586 configurations of Verified `C = 586` with their exactTutte planar coordinates,
    interior/ring edges, contractible `X` edges, and per-slice `[L, M_1..M_k, R]` vertex assignments!
"""

import json
import math
import os
import sys
from collections import Counter, defaultdict
import numpy as np

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction")
sys.path.insert(1, "/Users/fulkanjou/GraphColour/dissipation/families/code")
import analyze_tangle_induction as ati  # noqa: E402
from canon import cfg_from_pool  # noqa: E402

POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
AST_JSON = "/Users/fulkanjou/GCOct26/metaproof_experiments/lean_tangle_metatheorem/c586_atomic_ast.json"
EXP1_JSON = "/Users/fulkanjou/GCOct26/metaproof_experiments/exp1_c586_prime_tangle_dictionary.json"
OUT_JS = "/Users/fulkanjou/GraphColour/docs/navigator/tangles_data.js"


def solve_tutte_layout(n_total, boundary_pos, adj_sets):
    """
    Solve exact Tutte barycentric coordinates for `0 .. n_total-1` where `boundary_pos`
    maps fixed boundary vertex indices -> `(x, y)`.
    """
    xs = np.zeros(n_total, dtype=float)
    ys = np.zeros(n_total, dtype=float)
    for b_idx, (bx, by) in boundary_pos.items():
        xs[b_idx] = bx
        ys[b_idx] = by

    free = [u for u in range(n_total) if u not in boundary_pos]
    if not free:
        return [(round(float(xs[i]), 4), round(float(ys[i]), 4)) for i in range(n_total)]

    f_idx = {u: idx for idx, u in enumerate(free)}
    nf = len(free)
    A = np.eye(nf, dtype=float)
    bx_vec = np.zeros(nf, dtype=float)
    by_vec = np.zeros(nf, dtype=float)

    for row, u in enumerate(free):
        nbrs = list(adj_sets[u])
        deg = max(1, len(nbrs))
        for w in nbrs:
            if w in boundary_pos:
                bx_vec[row] += boundary_pos[w][0] / deg
                by_vec[row] += boundary_pos[w][1] / deg
            elif w in f_idx:
                A[row, f_idx[w]] -= 1.0 / deg

    try:
        sol_x = np.linalg.solve(A, bx_vec)
        sol_y = np.linalg.solve(A, by_vec)
    except np.linalg.LinAlgError:
        sol_x, _, _, _ = np.linalg.lstsq(A, bx_vec, rcond=None)
        sol_y, _, _, _ = np.linalg.lstsq(A, by_vec, rcond=None)

    for row, u in enumerate(free):
        xs[u] = sol_x[row]
        ys[u] = sol_y[row]

    # Gentle repulsion relaxation if any two interior vertices overlap closely
    for _ in range(25):
        for i_Idx, u in enumerate(free):
            for w in free[i_Idx + 1 :]:
                dx = xs[u] - xs[w]
                dy = ys[u] - ys[w]
                d2 = dx * dx + dy * dy
                if d2 < 0.04:
                    dist = max(1e-4, math.sqrt(d2))
                    push = 0.02 * (0.2 - dist) / dist
                    xs[u] += dx * push
                    ys[u] += dy * push
                    xs[w] -= dx * push
                    ys[w] -= dy * push

    return [(round(float(xs[i]), 4), round(float(ys[i]), 4)) for i in range(n_total)]


def build_atom_geometry_L(entry):
    """Build planar layout + edges + 4 outgoing ports `(t, u, v, b)` for a Left Cap `L_xx`."""
    m = entry["m_local"]
    nr = entry["n_ring_arc"]
    lrot = entry["local_rot"]
    # Vertices: `0 .. m-1` interior (`I`), `m .. m+nr-1` ring arc (`R 0 .. R nr-1`)
    ntot = m + nr
    adj = [set() for _ in range(ntot)]
    for i in range(nr - 1):
        adj[m + i].add(m + i + 1)
        adj[m + i + 1].add(m + i)

    for u in range(m):
        ru = lrot[u]
        nodes = [ (v if kd == "I" else m + v) for kd, v in ru ]
        for idx, nb in enumerate(nodes):
            adj[u].add(nb)
            adj[nb].add(u)

    # Place ring arc `R 0 .. R nr-1` along left semicircle from bottom-right `(0.55, -0.95)` around left `(-1.0, 0)` to top-right `(0.55, +0.95)`
    # Note: in Left Cap, `b = R 0` (bottom-right), `t = R (nr-1)` (top-right), and poles `u = I 0` (top-right inner), `v = I 1` (bottom-right inner)!
    bpos = {}
    for i in range(nr):
        frac = i / max(1, nr - 1)
        # Angle from `-0.38*pi` (bottom-right) through `-pi` (left) to `-1.62*pi = +0.38*pi` (top-right)
        ang = -0.36 * math.pi - frac * (1.28 * math.pi)
        bpos[m + i] = (math.cos(ang), math.sin(ang))

    # Pin cut poles `I 0` (`u`) and `I 1` (`v`) on the right cut chord `x = 0.62`
    bpos[0] = (0.62, 0.36)
    if m >= 2:
        bpos[1] = (0.62, -0.36)

    coords = solve_tutte_layout(ntot, bpos, adj)
    nodes_out = []
    for u in range(m):
        role = "pole_u" if u == 0 else ("pole_v" if u == 1 else "interior")
        nodes_out.append({"id": u, "label": f"I{u}", "kind": "I", "role": role, "deg": len(lrot[u]) + (1 if u in (0, 1) else 0), "x": coords[u][0], "y": coords[u][1]})
    for i in range(nr):
        role = "port_b" if i == 0 else ("port_t" if i == nr - 1 else "ring")
        nodes_out.append({"id": m + i, "label": f"R{i}", "kind": "R", "role": role, "deg": len(adj[m + i]), "x": coords[m + i][0], "y": coords[m + i][1]})

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                ekind = "ring" if (u >= m and w >= m) else ("cut_pole" if (u == 0 and w == 1) else ("spoke" if (u < m and w >= m) else "interior"))
                edges_out.append([u, w, ekind])

    ports_out = {
        "t": m + nr - 1,
        "u": 0,
        "v": 1 if m >= 2 else 0,
        "b": m + 0,
    }
    return {"nodes": nodes_out, "edges": edges_out, "ports_in": None, "ports_out": ports_out}


def build_atom_geometry_R(entry):
    """Build planar layout + edges + 4 incoming ports `(t, u, v, b)` for a Right Cap `R_xx`."""
    m = entry["m_local"]
    nr = entry["n_ring_arc"]
    lrot = entry["local_rot"]
    ntot = m + nr
    adj = [set() for _ in range(ntot)]
    for i in range(nr - 1):
        adj[m + i].add(m + i + 1)
        adj[m + i + 1].add(m + i)

    for u in range(m):
        ru = lrot[u]
        nodes = [(v if kd == "I" else m + v) for kd, v in ru]
        for nb in nodes:
            adj[u].add(nb)
            adj[nb].add(u)

    # In Right Cap, `t = R 0` (top-left) clockwise around right semicircle `(+1.0, 0)` to `b = R (nr-1)` (bottom-left)
    bpos = {}
    for i in range(nr):
        frac = i / max(1, nr - 1)
        ang = 0.64 * math.pi - frac * (1.28 * math.pi)
        bpos[m + i] = (math.cos(ang), math.sin(ang))

    bpos[0] = (-0.62, 0.36)
    if m >= 2:
        bpos[1] = (-0.62, -0.36)

    coords = solve_tutte_layout(ntot, bpos, adj)
    nodes_out = []
    for u in range(m):
        role = "pole_u" if u == 0 else ("pole_v" if u == 1 else "interior")
        nodes_out.append({"id": u, "label": f"I{u}", "kind": "I", "role": role, "deg": len(lrot[u]) + 2, "x": coords[u][0], "y": coords[u][1]})
    for i in range(nr):
        role = "port_t" if i == 0 else ("port_b" if i == nr - 1 else "ring")
        nodes_out.append({"id": m + i, "label": f"R{i}", "kind": "R", "role": role, "deg": len(adj[m + i]), "x": coords[m + i][0], "y": coords[m + i][1]})

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                ekind = "ring" if (u >= m and w >= m) else ("cut_pole" if (u == 0 and w == 1) else ("spoke" if (u < m and w >= m) else "interior"))
                edges_out.append([u, w, ekind])

    ports_in = {
        "t": m + 0,
        "u": 0,
        "v": 1 if m >= 2 else 0,
        "b": m + nr - 1,
    }
    return {"nodes": nodes_out, "edges": edges_out, "ports_in": ports_in, "ports_out": None}


def build_atom_geometry_M(entry):
    """Build planar layout + edges + 4 incoming & 4 outgoing ports for a (4,4)-Strand Bimodule `M_xx`."""
    m = entry["m_local"]
    ntop = entry["n_top"]
    nbot = entry["n_bot"]
    lrot = entry["local_rot"]
    # Vertices: `0 .. m-1` interior (`I`), `m .. m+ntop-1` top ring (`RT 0..ntop-1`), `m+ntop .. m+ntop+nbot-1` bot ring (`RB 0..nbot-1`)
    ntot = m + ntop + nbot
    adj = [set() for _ in range(ntot)]
    for i in range(ntop - 1):
        adj[m + i].add(m + i + 1)
        adj[m + i + 1].add(m + i)
    for i in range(nbot - 1):
        adj[m + ntop + i].add(m + ntop + i + 1)
        adj[m + ntop + i + 1].add(m + ntop + i)

    def map_v(kd, v):
        if kd == "I":
            return v
        if kd == "RT":
            return m + v
        return m + ntop + v

    for u in range(m):
        for kd, v in lrot[u]:
            nb = map_v(kd, v)
            adj[u].add(nb)
            adj[nb].add(u)

    b_in = entry["boundary_strands_in"]
    b_out = entry["boundary_strands_out"]
    u1 = map_v(*b_in["u1"])
    v1 = map_v(*b_in["v1"])
    u2 = map_v(*b_out["u2"])
    v2 = map_v(*b_out["v2"])

    bpos = {}
    # Top arc `RT 0 .. RT ntop-1` runs left-to-right at `y = +0.92`
    for i in range(ntop):
        x = 0.0 if ntop == 1 else (-0.75 + 1.50 * (i / (ntop - 1)))
        bpos[m + i] = (x, 0.92)
    # Bottom arc `RB 0 .. RB nbot-1` runs right-to-left (`RB 0` is right `b2`, `RB nbot-1` is left `b1`!) at `y = -0.92`
    for i in range(nbot):
        x = 0.0 if nbot == 1 else (0.75 - 1.50 * (i / (nbot - 1)))
        bpos[m + ntop + i] = (x, -0.92)

    # Pin `u1, v1` on left (`x = -0.75`) and `u2, v2` on right (`x = +0.75`), or `x = 0.0` if hinged (`u1 == u2` or `v1 == v2`)
    bpos[u1] = (0.0 if u1 == u2 else -0.75, 0.36)
    bpos[u2] = (0.0 if u1 == u2 else 0.75, 0.36)
    bpos[v1] = (0.0 if v1 == v2 else -0.75, -0.36)
    bpos[v2] = (0.0 if v1 == v2 else 0.75, -0.36)

    coords = solve_tutte_layout(ntot, bpos, adj)
    nodes_out = []
    for u in range(m):
        if u == u1 and u == u2:
            role = "hinge_u"
        elif u == v1 and u == v2:
            role = "hinge_v"
        elif u in (u1, u2):
            role = "pole_u"
        elif u in (v1, v2):
            role = "pole_v"
        else:
            role = "interior"
        nodes_out.append({"id": u, "label": f"I{u}", "kind": "I", "role": role, "deg": len(lrot[u]) + 1, "x": coords[u][0], "y": coords[u][1]})
    for i in range(ntop):
        uid = m + i
        nodes_out.append({"id": uid, "label": f"RT{i}", "kind": "R", "role": "port_t", "deg": len(adj[uid]), "x": coords[uid][0], "y": coords[uid][1]})
    for i in range(nbot):
        uid = m + ntop + i
        nodes_out.append({"id": uid, "label": f"RB{i}", "kind": "R", "role": "port_b", "deg": len(adj[uid]), "x": coords[uid][0], "y": coords[uid][1]})

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                ekind = "ring" if (u >= m and w >= m) else ("cut_pole" if ({u, w} in ({u1, v1}, {u2, v2})) else ("spoke" if (u < m and w >= m) else "interior"))
                edges_out.append([u, w, ekind])

    ports_in = {
        "t": map_v(*b_in["t1"]),
        "u": u1,
        "v": v1,
        "b": map_v(*b_in["b1"]),
    }
    ports_out = {
        "t": map_v(*b_out["t2"]),
        "u": u2,
        "v": v2,
        "b": map_v(*b_out["b2"]),
    }
    return {"nodes": nodes_out, "edges": edges_out, "ports_in": ports_in, "ports_out": ports_out}


def parse_x_edges(x_str, m):
    """Parse contractible edge string `X` into vertex pairs on `0..m+r-1` (`I u -> u`, `R i -> m + i`)."""
    if not x_str or x_str == "-":
        return []
    import re
    out = []
    for tok in re.split(r"[;,]", x_str):
        tok = tok.strip()
        if not tok or "-" not in tok:
            continue
        a, b = tok.split("-", 1)
        ua = int(a[1:]) if a[0] == "I" else (m + int(a[1:]))
        ub = int(b[1:]) if b[0] == "I" else (m + int(b[1:]))
        out.append([ua, ub])
    return out


def build_whole_config_geometry(c, slices_info=None):
    """Build planar Tutte layout + edges + slice assignment for a whole configuration `c`."""
    m = c["m"]
    rlen = c["ring"]
    rot = c["rot"]
    ntot = m + rlen
    adj = [set() for _ in range(ntot)]
    for i in range(rlen):
        adj[m + i].add(m + ((i + 1) % rlen))
        adj[m + ((i + 1) % rlen)].add(m + i)
    for u in range(m):
        for kd, val in rot[u]:
            nb = val if kd == "I" else (m + val)
            adj[u].add(nb)
            adj[nb].add(u)

    bpos = {}
    for i in range(rlen):
        ang = 2.0 * math.pi * (i / rlen)
        bpos[m + i] = (math.cos(ang), math.sin(ang))

    coords = solve_tutte_layout(ntot, bpos, adj)
    ring_cnt = [sum(1 for kd, _ in rot[u] if kd == "R") for u in range(m)]

    nodes_out = []
    for u in range(m):
        role = "buried_hub" if ring_cnt[u] == 0 else ("pinch_bowtie" if (c["id"] in {324, 329, 348, 349, 370, 371, 390, 391, 392, 567} and u == 0) else "interior")
        s_idx = slices_info["int_slice"].get(u, 0) if slices_info else 0
        nodes_out.append({
            "id": u,
            "label": f"I{u}",
            "kind": "I",
            "role": role,
            "deg": c["deg"][u],
            "x": coords[u][0],
            "y": coords[u][1],
            "slice": s_idx,
        })
    for i in range(rlen):
        uid = m + i
        s_idx = slices_info["ring_slice"].get(i, 0) if slices_info else 0
        nodes_out.append({
            "id": uid,
            "label": f"R{i}",
            "kind": "R",
            "role": "ring",
            "deg": len(adj[uid]),
            "x": coords[uid][0],
            "y": coords[uid][1],
            "slice": s_idx,
        })

    x_edges = parse_x_edges(c.get("X", "-"), m)
    x_set = { (min(a, b), max(a, b)) for a, b in x_edges }

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                if (u, w) in x_set:
                    ekind = "contract_X"
                elif u >= m and w >= m:
                    ekind = "ring"
                elif u < m and w >= m:
                    ekind = "spoke"
                else:
                    ekind = "interior"
                edges_out.append([u, w, ekind])
    for a, b in x_edges:
        pair = (min(a, b), max(a, b))
        if b not in adj[a]:
            edges_out.append([pair[0], pair[1], "contract_X"])

    return {
        "nodes": nodes_out,
        "edges": edges_out,
        "cuts": slices_info["cuts"] if slices_info else [],
    }


def extract_composite_slices_for_config(c, ast_entry, L_sigs, M_sigs, R_sigs):
    """
    Find the exact non-crossing 2-cut spine `d_0 < ... < d_k` of `c` (or `mirror_config(c)`)
    matching `ast_entry['ast_word']` so we can explode `c` in 3D along its real 2-cuts!
    """
    m = c["m"]
    rlen = c["ring"]
    is_mir = bool(ast_entry.get("global_mirror_flag", 0))
    cm = ati.mirror_config(c) if is_mir else c
    rm = cfg_from_pool(cm)
    dcuts = ati.get_dir_cuts(cm, rm)
    if not dcuts:
        return None

    # Build Hasse chains
    n_d = len(dcuts)
    lt = [[False] * n_d for _ in range(n_d)]
    for a in range(n_d):
        da = dcuts[a]
        for b in range(n_d):
            db = dcuts[b]
            if {da["u"], da["v"]} != {db["u"], db["v"]} and da["L_int"] < db["L_int"] and db["R_int"] < da["R_int"]:
                lt[a][b] = True

    hasse = [[] for _ in range(n_d)]
    has_pred = [False] * n_d
    has_succ = [False] * n_d
    for a in range(n_d):
        for b in range(n_d):
            if lt[a][b]:
                has_succ[a] = True
                has_pred[b] = True
                if not any(lt[a][x] and lt[x][b] for x in range(n_d)):
                    hasse[a].append(b)

    chains = []
    def dfs(u, path):
        if len(chains) >= 64:
            return
        if not has_succ[u]:
            chains.append(list(path))
            return
        for v in hasse[u]:
            path.append(v)
            dfs(v, path)
            path.pop()

    for s in [a for a in range(n_d) if not has_pred[a]]:
        dfs(s, [s])

    target_k = ast_entry["k_bimodules"]
    best_ch = None
    for ch in chains:
        if len(ch) == target_k + 1:
            best_ch = ch
            break
    if best_ch is None and chains:
        best_ch = chains[0]
    if best_ch is None:
        return None

    cuts_seq = [dcuts[idx] for idx in best_ch]
    # Note: `mirror_config(c)` keeps interior vertex IDs `0..m-1` identical and maps ring vertex `i -> (rlen - 1 - i) % rlen` (or `rlen - 1 - i`)!
    # Wait: let's check how `ati.mirror_config` maps ring indices!
    # In `ati.mirror_config(c)`, ring index `rv` becomes `(rlen - 1 - rv)`.
    def unmirror_r(rv):
        return (rlen - 1 - rv) if is_mir else rv

    n_slices = len(cuts_seq) + 1
    int_slice = {}
    for u in range(m):
        # Assign to first cut whose `L_int` contains `u`, else last slice `n_slices - 1`
        assigned = n_slices - 1
        for s_idx, dc in enumerate(cuts_seq):
            if u in dc["L_int"]:
                assigned = s_idx
                break
        int_slice[u] = assigned

    ring_slice = {}
    for r_cm in range(rlen):
        r_orig = unmirror_r(r_cm)
        assigned = n_slices - 1
        for s_idx, dc in enumerate(cuts_seq):
            if r_cm in dc["L_ring"]:
                assigned = s_idx
                break
        ring_slice[r_orig] = assigned

    cuts_out = []
    for s_idx, dc in enumerate(cuts_seq):
        cuts_out.append({
            "step": s_idx,
            "u": dc["u"],
            "v": dc["v"],
            "t": unmirror_r(dc["t"]),
            "b": unmirror_r(dc["b"]),
        })

    return {"int_slice": int_slice, "ring_slice": ring_slice, "cuts": cuts_out}


def main():
    pool = json.load(open(POOL_JSON))["configs"]
    by_id = {c["id"]: c for c in pool}
    ast = json.load(open(AST_JSON))

    print("[1] Building 3D/planar geometry for all 91 Prime Atoms (6 L + 37 M + 29 R + 19 P)...")
    atoms_out = []

    # 1. 6 Left Caps
    for e in ast["left_caps"]:
        geom = build_atom_geometry_L(e)
        atoms_out.append({
            "atom_id": e["atom_id"],
            "category": "L",
            "category_name": "Closed-Pole Left Cap",
            "usage": e["usage_in_c586"],
            "is_achiral": e["is_achiral"],
            "m_local": e["m_local"],
            "n_ring": e["n_ring_arc"],
            "canon_entries": e["canonical_arc_entries"],
            "labeled_entries": e["labeled_arc_entries"],
            "orb86_support": e["nonzero_86orb_support"],
            "geom": geom,
        })

    # 2. 37 Bimodules
    for e in ast["bimodules"]:
        geom = build_atom_geometry_M(e)
        auto = e["s4_86orb_automaton"]
        atoms_out.append({
            "atom_id": e["atom_id"],
            "category": "M",
            "category_name": f"Bimodule ({e['btype']})",
            "btype": e["btype"],
            "usage": e["usage_in_c586"],
            "is_achiral": e["is_achiral"],
            "m_local": e["m_local"],
            "n_top": e["n_top"],
            "n_bot": e["n_bot"],
            "delta_r": e["delta_r"],
            "delta_m": e["delta_m"],
            "delta_beta": e["delta_beta_curvature"],
            "period_p": auto["period_p"],
            "burn_in_k0": auto["burn_in_k0"],
            "spectral_rho": round(float(auto["spectral_radius_rho"]), 3),
            "canon_entries": e["canonical_arc_entries"],
            "labeled_entries": e["labeled_arc_entries"],
            "geom": geom,
        })

    # 3. 29 Right Caps
    for e in ast["right_caps"]:
        geom = build_atom_geometry_R(e)
        atoms_out.append({
            "atom_id": e["atom_id"],
            "category": "R",
            "category_name": "Open-Pole Right Cap",
            "usage": e["usage_in_c586"],
            "is_achiral": e["is_achiral"],
            "m_local": e["m_local"],
            "n_ring": e["n_ring_arc"],
            "canon_entries": e["canonical_arc_entries"],
            "labeled_entries": e["labeled_arc_entries"],
            "orb86_support": e["nonzero_86orb_support"],
            "geom": geom,
        })

    # 4. 19 Prime / Degenerate-Cut Configs (`10` Bowtie-Pinch `#73/#74` + `9` Buried-Hub Radial Wheels)
    bowtie_ids = {324, 329, 348, 349, 370, 371, 390, 391, 392, 567}
    for e in ast["prime_configs"]:
        cid = e["pool_id"]
        c = by_id[cid]
        pref, suf = c["name"].split(".")
        is_bowtie = cid in bowtie_ids
        # For bowtie configs (`id in bowtie_ids`), slice 0 is the left lobe `{0, 1, 2, 3}` (or `{0, 1, 2, 3, 7, 8}`) and slice 1 is the right lobe!
        slices_info = None
        if is_bowtie:
            r = cfg_from_pool(c)
            adj_i = [set(x) for x in r["irot"]]
            rem = [w for w in range(c["m"]) if w != 0]
            q = [1]; comp1 = {1}
            while q:
                x = q.pop()
                for y in adj_i[x]:
                    if y != 0 and y not in comp1:
                        comp1.add(y); q.append(y)
            int_slice = {u: (0 if (u == 0 or u in comp1) else 1) for u in range(c["m"])}
            r_fans_0 = [val for kd, val in c["rot"][0] if kd == "R"]
            t_pinch, b_pinch = r_fans_0[0], r_fans_0[-1]
            slices_info = {
                "int_slice": int_slice,
                "ring_slice": {ri: (0 if ri <= max(t_pinch, b_pinch) and ri >= min(t_pinch, b_pinch) else 1) for ri in range(c["ring"])},
                "cuts": [{"step": 0, "u": 0, "v": 0, "t": t_pinch, "b": b_pinch, "is_bowtie": True}],
            }
        else:
            # Buried-hub radial wheel: slice 0 = buried interior hub(s), slice 1 = outer wheel rim!
            ring_cnt = [sum(1 for kd, _ in c["rot"][u] if kd == "R") for u in range(c["m"])]
            int_slice = {u: (0 if ring_cnt[u] == 0 else 1) for u in range(c["m"])}
            slices_info = {
                "int_slice": int_slice,
                "ring_slice": {ri: 1 for ri in range(c["ring"])},
                "cuts": [],
            }

        geom = build_whole_config_geometry(c, slices_info)
        atoms_out.append({
            "atom_id": e["atom_id"],
            "pool_id": cid,
            "name": c["name"],
            "prefix_code": pref,
            "suffix_code": suf,
            "category": "P_bowtie" if is_bowtie else "P_wheel",
            "category_name": "Bowtie 1-Vertex Pinch (#73/#74 Diagonal Cut)" if is_bowtie else "Buried-Hub Radial Wheel",
            "kind": c["kind"],
            "stratum": e["stratum"],
            "usage": 1,
            "is_achiral": True,
            "m_local": c["m"],
            "n_ring": c["ring"],
            "deg": c["deg"],
            "X": c.get("X", "-"),
            "geom": geom,
        })

    print("[2] Building 3D exploded slice geometry for all 586 configurations in Verified C = 586...")
    configs_out = []
    atom_to_configs = defaultdict(list)

    # First add the 567 composite configs
    for w_entry in ast["composite_gluing_words"]:
        cid = w_entry["pool_id"]
        c = by_id[cid]
        s_info = extract_composite_slices_for_config(c, w_entry, None, None, None)
        geom = build_whole_config_geometry(c, s_info)
        used_atoms = []
        for slot_kind, aid, tau in w_entry["ast_word"]:
            if aid not in used_atoms:
                used_atoms.append(aid)
        for aid in used_atoms:
            atom_to_configs[aid].append(cid)

        configs_out.append({
            "pool_id": cid,
            "name": c["name"],
            "kind": c["kind"],
            "stratum": w_entry["stratum"],
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "X": c.get("X", "-"),
            "is_composite": True,
            "k_bimodules": w_entry["k_bimodules"],
            "global_mirror": w_entry["global_mirror_flag"],
            "ext": w_entry["ext"],
            "reached": w_entry["reached"],
            "bad": w_entry["bad"],
            "depth": w_entry["depth"],
            "ast_word": w_entry["ast_word"],
            "geom": geom,
        })

    # Also add the 19 prime/degenerate configs to `configs_out` so all 586 are searchable & inspectable!
    for e in ast["prime_configs"]:
        cid = e["pool_id"]
        c = by_id[cid]
        aid = e["atom_id"]
        atom_to_configs[aid].append(cid)
        p_atom = next(a for a in atoms_out if a["atom_id"] == aid)
        configs_out.append({
            "pool_id": cid,
            "name": c["name"],
            "kind": c["kind"],
            "stratum": e["stratum"],
            "ring": c["ring"],
            "m": c["m"],
            "deg": c["deg"],
            "X": c.get("X", "-"),
            "is_composite": False,
            "k_bimodules": 0,
            "global_mirror": 0,
            "ext": 0,
            "reached": 0,
            "bad": 0,
            "depth": 0,
            "ast_word": [["P", aid, 0]],
            "geom": p_atom["geom"],
        })

    configs_out.sort(key=lambda x: x["pool_id"])
    for a in atoms_out:
        a["config_ids"] = sorted(atom_to_configs.get(a["atom_id"], []))

    # Compute Exact Super-Collapse Hierarchy (91 Atoms -> 25 Skeletons -> 9 Wheel Cores -> 1 Seed K_3)
    raw_entry_by_aid = {}
    for e in ast["left_caps"]:
        raw_entry_by_aid[e["atom_id"]] = ("L", e)
    for e in ast["bimodules"]:
        raw_entry_by_aid[e["atom_id"]] = ("M", e)
    for e in ast["right_caps"]:
        raw_entry_by_aid[e["atom_id"]] = ("R", e)
    for e in ast["prime_configs"]:
        raw_entry_by_aid[e["atom_id"]] = ("P", e)

    def build_planar_skel_geom(m_v, adj_v, ear_set=frozenset(), buried_set=frozenset()):
        """Compute clean 2D/3D planar spring/circle layout for an interior skeleton or wheel core."""
        if m_v == 3:
            coords = [(0.0, 0.85), (-0.78, -0.52), (0.78, -0.52)]
        else:
            rim = [u for u in range(m_v) if u not in buried_set]
            # Order rim vertices along a greedy cycle/Hamiltonian walk
            if rim:
                ordered_rim = [rim[0]]
                rem_r = set(rim[1:])
                while rem_r:
                    cur = ordered_rim[-1]
                    nxt = next((w for w in sorted(rem_r) if w in adj_v[cur]), None)
                    if nxt is None:
                        nxt = min(rem_r)
                    ordered_rim.append(nxt)
                    rem_r.remove(nxt)
            else:
                ordered_rim = list(range(m_v))
            bpos = {}
            for idx_r, u in enumerate(ordered_rim):
                ang = 2.0 * math.pi * (idx_r / len(ordered_rim))
                rad = 1.05 if u in ear_set else 0.88
                bpos[u] = (rad * math.cos(ang), rad * math.sin(ang))
            coords = solve_tutte_layout(m_v, bpos, adj_v)

        nodes_g = []
        for u in range(m_v):
            role = "buried_hub" if u in buried_set else ("ear_snip" if u in ear_set else "core_rim")
            deg_vis = 5 if u not in buried_set and u in ear_set else (len(adj_v[u]) if u in buried_set else 6)
            nodes_g.append({
                "id": u,
                "label": f"V{u}",
                "kind": "I",
                "role": role,
                "deg": max(5, deg_vis),
                "x": coords[u][0],
                "y": coords[u][1],
            })
        edges_g = []
        for u in range(m_v):
            for w in sorted(adj_v[u]):
                if w > u:
                    ek = "ear_edge" if (u in ear_set or w in ear_set) else ("hub_spoke" if (u in buried_set or w in buried_set) else "core_rim")
                    edges_g.append([u, w, ek])
        return {"nodes": nodes_g, "edges": edges_g}

    def get_closed_adj_and_core(aid):
        cat, e = raw_entry_by_aid[aid]
        m = e["m_local"] if "m_local" in e else e["m"]
        lrot = e["local_rot"] if "local_rot" in e else e["rot"]
        adj = [set() for _ in range(m)]
        ring_touch = [False] * m
        for u in range(m):
            for kd, v in lrot[u]:
                if kd == "I":
                    adj[u].add(v)
                    adj[v].add(u)
                else:
                    ring_touch[u] = True
        if cat == "R":
            adj[0].add(1); adj[1].add(0)
        elif cat == "M":
            u1, v1 = e["boundary_strands_in"]["u1"][1], e["boundary_strands_in"]["v1"][1]
            u2, v2 = e["boundary_strands_out"]["u2"][1], e["boundary_strands_out"]["v2"][1]
            if u1 != v1:
                adj[u1].add(v1); adj[v1].add(u1)
            if u2 != v2:
                adj[u2].add(v2); adj[v2].add(u2)
        skel_key = (m, tuple(sorted(len(x) for x in adj)))
        verts = set(range(m))
        cadj = {u: set(adj[u]) for u in range(m)}
        peeled_ears = []
        while len(verts) > 3:
            ear = next((u for u in sorted(verts) if len(cadj[u]) <= 2), None)
            if ear is None:
                break
            peeled_ears.append(ear)
            for w in list(cadj[ear]):
                cadj[w].discard(ear)
            del cadj[ear]
            verts.remove(ear)
        rem = sorted(verts)
        degs_core = tuple(sorted(len(cadj[u]) for u in rem))
        core_key = (len(rem), degs_core)

        # Build representative 3D geometries for both the closed skeleton AND the peeled core!
        buried_skel = {u for u in range(m) if not ring_touch[u] and u in verts and len(rem) > 3}
        skel_geom = build_planar_skel_geom(m, adj, set(peeled_ears), buried_skel)

        remap_c = {u: idx for idx, u in enumerate(rem)}
        core_adj_list = [{remap_c[w] for w in cadj[u]} for u in rem]
        buried_core = {remap_c[u] for u in rem if len(cadj[u]) >= 5 or (len(rem) > 3 and not ring_touch[u])}
        core_geom = build_planar_skel_geom(len(rem), core_adj_list, frozenset(), buried_core)
        return skel_key, core_key, len(peeled_ears), skel_geom, core_geom

    skel_groups = defaultdict(list)
    core_groups = defaultdict(list)
    skel_rep_geom = {}
    core_rep_geom = {}
    atom_collapse_meta = {}
    for a in atoms_out:
        aid = a["atom_id"]
        sk, ck, snips, s_geom, c_geom = get_closed_adj_and_core(aid)
        skel_groups[sk].append(aid)
        core_groups[ck].append(aid)
        if sk not in skel_rep_geom:
            skel_rep_geom[sk] = s_geom
        if ck not in core_rep_geom:
            core_rep_geom[ck] = c_geom
        atom_collapse_meta[aid] = (sk, ck, snips)

    sorted_skels = sorted(skel_groups.keys(), key=lambda k: (k[0], k[1]))
    skel_id_map = {k: f"S_{i+1:02d}" for i, k in enumerate(sorted_skels)}

    sorted_cores = sorted(core_groups.keys(), key=lambda k: (k[0], k[1]))
    core_meta_list = []
    core_id_map = {}
    core_parent_info = {
        (3, (2, 2, 2)): (None, "Root Seed Triangle K_3 (0 Buried Hubs)", "ROOT"),
        (6, (3, 3, 3, 3, 3, 5)): ("C_01", "W_5 (1 Buried Deg-5 Hub)", "Zip 1 rim edge of 4-fan"),
        (7, (3, 3, 3, 3, 3, 3, 6)): ("C_02", "W_6 (1 Buried Deg-6 Hub)", "+1 Radial Spoke Snip-In on W_5"),
        (8, (3, 3, 3, 3, 3, 3, 3, 7)): ("C_03", "W_7 (1 Buried Deg-7 Hub)", "+1 Radial Spoke Snip-In on W_6"),
        (8, (3, 3, 3, 3, 4, 4, 5, 5)): ("C_02", "W_{5,5} (2 Adjacent Deg-5 Hubs)", "Whitehead Hub-Split Snip on W_5"),
        (9, (3, 3, 3, 3, 3, 4, 4, 5, 6)): ("C_05", "W_{6,5} (Adjacent Deg-6 + Deg-5 Hubs)", "+1 Radial Spoke Snip-In on W_{5,5}"),
        (10, (3, 3, 3, 3, 3, 3, 4, 4, 5, 7)): ("C_06", "W_{7,5} (Adjacent Deg-7 + Deg-5 Hubs)", "+1 Radial Spoke Snip-In on W_{6,5}"),
        (11, (3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 6)): ("C_02", "W_5 ⋈ W_5 (Bowtie Pair of W_5 Hubs)", "Bowtie Pinch of two W_5 Wheels"),
        (11, (3, 3, 3, 3, 3, 3, 3, 4, 4, 6, 7)): ("C_06", "W_{7,6} (Adjacent Deg-7 + Deg-6 Hubs)", "+2 Radial Spoke Snip-Ins on W_{6,5}"),
    }
    for i, ck in enumerate(sorted_cores):
        cid_str = f"C_{i+1:02d}"
        core_id_map[ck] = cid_str
        parent_id, title_str, op_str = core_parent_info.get(
            ck, ("C_02", f"Wheel Core m={ck[0]}", "Hub/Spoke Snip")
        )
        n_buried = 0 if ck[0] == 3 else (1 if ck[1][:-1] == tuple([3] * (ck[0] - 1)) else 2)
        core_meta_list.append({
            "core_id": cid_str,
            "m_core": ck[0],
            "n_buried_hubs": n_buried,
            "title": title_str,
            "parent_core": parent_id,
            "snip_op": op_str,
            "atom_ids": core_groups[ck],
            "skeleton_ids": sorted({skel_id_map[atom_collapse_meta[x][0]] for x in core_groups[ck]}),
            "geom": core_rep_geom[ck],
        })

    skel_meta_list = []
    for sk in sorted_skels:
        sid = skel_id_map[sk]
        aids = skel_groups[sk]
        rep_ck = atom_collapse_meta[aids[0]][1]
        rep_snips = atom_collapse_meta[aids[0]][2]
        skel_meta_list.append({
            "skel_id": sid,
            "m": sk[0],
            "core_id": core_id_map[rep_ck],
            "ear_snips": rep_snips,
            "atom_ids": aids,
            "geom": skel_rep_geom[sk],
        })

    for a in atoms_out:
        sk, ck, snips = atom_collapse_meta[a["atom_id"]]
        a["skel_id"] = skel_id_map[sk]
        a["core_id"] = core_id_map[ck]
        a["ear_snips"] = snips

    payload = {
        "meta": {
            "total_configs": len(configs_out),
            "composite_configs": 567,
            "prime_configs": 19,
            "bowtie_pinch_configs": 10,
            "buried_wheel_configs": 9,
            "left_caps": 6,
            "bimodules": 37,
            "right_caps": 29,
            "total_atoms": len(atoms_out),
            "closed_skeletons": len(skel_meta_list),
            "irreducible_wheel_cores": len(core_meta_list),
            "ultimate_root_seeds": 1,
            "unoriented_tangle_tables": 72,
            "canonical_atom_entries": 15557,
            "monolithic_ext_entries": 4120397,
            "compression_vs_ext": 264.86,
            "compression_vs_classes": 2474.91,
        },
        "cores": core_meta_list,
        "skeletons": skel_meta_list,
        "atoms": atoms_out,
        "configs": configs_out,
    }

    js_str = "// Auto-generated 3D Atomic Tangle & Gluing AST Dataset for Verified C = 586\n"
    js_str += "window.TANGLES_DATA = " + json.dumps(payload, separators=(",", ":")) + ";\n"
    with open(OUT_JS, "w") as f:
        f.write(js_str)
    print(f"[DONE] Wrote {OUT_JS} ({len(js_str):,} bytes) for {len(atoms_out)} atoms and {len(configs_out)} configs!")


if __name__ == "__main__":
    main()
