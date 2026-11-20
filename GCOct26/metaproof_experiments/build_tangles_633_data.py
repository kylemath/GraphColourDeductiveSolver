#!/usr/bin/env python3
"""
Upgrades `docs/navigator/tangles_data.js` from C = 586 (91 atoms, 74 prime tangles)
to the full RSST C = 633 configuration set (96 atoms = 6 L + 40 M + 31 R + 19 P,
79 prime tangles synthesized from `seedK3`, 17,620 canonical entries), tagging both
the 586-config core (`in_c586: true`) and the +47 restored configurations / +5 new
prime tangles (`in_c586: false`).
"""

from __future__ import annotations

import json
import math
import os
import re
import sys
from collections import defaultdict
import numpy as np

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, REPO_ROOT)

from referee_kit.generate_from_first_principles import (
    parse_atom_graphs,
    parse_schemas_and_configs,
)

TANGLES_JS = os.path.join(REPO_ROOT, "docs", "navigator", "tangles_data.js")
FTD_LEAN = os.path.join(
    REPO_ROOT, "GCOct26", "metaproof_experiments", "single_rule_k3_compiler", "fast_reg", "FastTangleData586.lean"
)
REG_LEAN = os.path.join(
    REPO_ROOT, "GCOct26", "metaproof_experiments", "single_rule_k3_compiler", "fast_reg", "FastTangleRegistry586.lean"
)
DISC_LEAN = os.path.join(
    REPO_ROOT, "GCOct26", "metaproof_experiments", "single_rule_k3_compiler", "discharging", "DischargingData586.lean"
)


def solve_tutte_layout(n_total: int, boundary_pos: dict[int, tuple[float, float]], adj_sets: list[set[int]]):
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

    for _ in range(25):
        for i_idx, u in enumerate(free):
            for w in free[i_idx + 1 :]:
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


def build_new_capR_geom(spec):
    n_ring, m_loc, pu, pv, ring_adj, int_adj = spec
    ntot = m_loc + n_ring
    adj = [set() for _ in range(ntot)]
    for i in range(n_ring - 1):
        adj[m_loc + i].add(m_loc + i + 1)
        adj[m_loc + i + 1].add(m_loc + i)
    for u in range(m_loc):
        for r in ring_adj[u]:
            adj[u].add(m_loc + r)
            adj[m_loc + r].add(u)
        for v in int_adj[u]:
            adj[u].add(v)
            adj[v].add(u)

    bpos = {}
    for i in range(n_ring):
        frac = i / max(1, n_ring - 1)
        ang = 0.64 * math.pi - frac * (1.28 * math.pi)
        bpos[m_loc + i] = (math.cos(ang), math.sin(ang))
    bpos[pu] = (-0.62, 0.36)
    if pv != pu:
        bpos[pv] = (-0.62, -0.36)

    coords = solve_tutte_layout(ntot, bpos, adj)
    nodes_out = []
    for u in range(m_loc):
        role = "pole_u" if u == pu else ("pole_v" if u == pv else "interior")
        deg_est = len(ring_adj[u]) + len(int_adj[u]) + (2 if u in (pu, pv) else 0)
        nodes_out.append({
            "id": u, "label": f"I{u}", "kind": "I", "role": role,
            "deg": max(5, deg_est), "x": coords[u][0], "y": coords[u][1]
        })
    for i in range(n_ring):
        role = "port_t" if i == 0 else ("port_b" if i == n_ring - 1 else "ring")
        nodes_out.append({
            "id": m_loc + i, "label": f"R{i}", "kind": "R", "role": role,
            "deg": len(adj[m_loc + i]), "x": coords[m_loc + i][0], "y": coords[m_loc + i][1]
        })

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                ekind = "ring" if (u >= m_loc and w >= m_loc) else (
                    "cut_pole" if ({u, w} == {pu, pv}) else ("spoke" if (u < m_loc and w >= m_loc) else "interior")
                )
                edges_out.append([u, w, ekind])

    ports_in = {"t": m_loc + 0, "u": pu, "v": pv, "b": m_loc + n_ring - 1}
    return {"nodes": nodes_out, "edges": edges_out, "ports_in": ports_in, "ports_out": None}


def build_new_bimod_geom(spec):
    n_top, n_bot, m_loc, u1, v1, u2, v2, top_adj, bot_adj, int_adj = spec
    ntot = m_loc + n_top + n_bot
    adj = [set() for _ in range(ntot)]
    for i in range(n_top - 1):
        adj[m_loc + i].add(m_loc + i + 1)
        adj[m_loc + i + 1].add(m_loc + i)
    for i in range(n_bot - 1):
        adj[m_loc + n_top + i].add(m_loc + n_top + i + 1)
        adj[m_loc + n_top + i + 1].add(m_loc + n_top + i)
    for u in range(m_loc):
        for r in top_adj[u]:
            adj[u].add(m_loc + r)
            adj[m_loc + r].add(u)
        for r in bot_adj[u]:
            adj[u].add(m_loc + n_top + r)
            adj[m_loc + n_top + r].add(u)
        for v in int_adj[u]:
            adj[u].add(v)
            adj[v].add(u)

    bpos = {}
    for i in range(n_top):
        x = 0.0 if n_top == 1 else (-0.75 + 1.50 * (i / (n_top - 1)))
        bpos[m_loc + i] = (x, 0.92)
    for i in range(n_bot):
        x = 0.0 if n_bot == 1 else (0.75 - 1.50 * (i / (n_bot - 1)))
        bpos[m_loc + n_top + i] = (x, -0.92)

    bpos[u1] = (0.0 if u1 == u2 else -0.75, 0.36)
    bpos[u2] = (0.0 if u1 == u2 else 0.75, 0.36)
    bpos[v1] = (0.0 if v1 == v2 else -0.75, -0.36)
    bpos[v2] = (0.0 if v1 == v2 else 0.75, -0.36)

    coords = solve_tutte_layout(ntot, bpos, adj)
    nodes_out = []
    for u in range(m_loc):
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
        deg_est = len(top_adj[u]) + len(bot_adj[u]) + len(int_adj[u]) + (1 if u in (u1, v1, u2, v2) else 0)
        nodes_out.append({
            "id": u, "label": f"I{u}", "kind": "I", "role": role,
            "deg": max(5, deg_est), "x": coords[u][0], "y": coords[u][1]
        })
    for i in range(n_top):
        uid = m_loc + i
        nodes_out.append({
            "id": uid, "label": f"RT{i}", "kind": "R", "role": "port_t",
            "deg": len(adj[uid]), "x": coords[uid][0], "y": coords[uid][1]
        })
    for i in range(n_bot):
        uid = m_loc + n_top + i
        nodes_out.append({
            "id": uid, "label": f"RB{i}", "kind": "R", "role": "port_b",
            "deg": len(adj[uid]), "x": coords[uid][0], "y": coords[uid][1]
        })

    edges_out = []
    for u in range(ntot):
        for w in sorted(adj[u]):
            if w > u:
                ekind = "ring" if (u >= m_loc and w >= m_loc) else (
                    "cut_pole" if ({u, w} in ({u1, v1}, {u2, v2})) else ("spoke" if (u < m_loc and w >= m_loc) else "interior")
                )
                edges_out.append([u, w, ekind])

    ports_in = {"t": m_loc + 0, "u": u1, "v": v1, "b": m_loc + n_top + n_bot - 1}
    ports_out = {"t": m_loc + n_top - 1, "u": u2, "v": v2, "b": m_loc + n_top + 0}
    return {"nodes": nodes_out, "edges": edges_out, "ports_in": ports_in, "ports_out": ports_out}


def closed_skel_and_core_from_spec(kind: str, spec):
    if kind == "R":
        n_ring, m_loc, pu, pv, ring_adj, int_adj = spec
        adj = [set(int_adj[u]) for u in range(m_loc)]
        ring_touch = [len(ring_adj[u]) > 0 for u in range(m_loc)]
        if pu != pv:
            adj[pu].add(pv)
            adj[pv].add(pu)
    else:
        n_top, n_bot, m_loc, u1, v1, u2, v2, top_adj, bot_adj, int_adj = spec
        adj = [set(int_adj[u]) for u in range(m_loc)]
        ring_touch = [(len(top_adj[u]) + len(bot_adj[u])) > 0 for u in range(m_loc)]
        if u1 != v1:
            adj[u1].add(v1)
            adj[v1].add(u1)
        if u2 != v2:
            adj[u2].add(v2)
            adj[v2].add(u2)

    skel_key = (m_loc, tuple(sorted(len(x) for x in adj)))
    verts = set(range(m_loc))
    cadj = {u: set(adj[u]) for u in range(m_loc)}
    peeled = []
    while len(verts) > 3:
        ear = next((u for u in sorted(verts) if len(cadj[u]) <= 2), None)
        if ear is None:
            break
        peeled.append(ear)
        for w in list(cadj[ear]):
            cadj[w].discard(ear)
        del cadj[ear]
        verts.remove(ear)
    rem = sorted(verts)
    core_key = (len(rem), tuple(sorted(len(cadj[u]) for u in rem)))
    return skel_key, core_key, len(peeled), adj, set(peeled), ring_touch


def parse_arr1d(s: str) -> list[int]:
    return [int(x.strip()) for x in s.split(",") if x.strip()]


def parse_arr2d_simple(s: str) -> list[list[int]]:
    parts = re.findall(r"#\[([^\[\]]*)\]", s.strip()[2:-1])
    return [parse_arr1d(p) for p in parts]


def parse_pairs(s: str) -> list[tuple[int, int]]:
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", s)]


def main():
    raw_js = open(TANGLES_JS, encoding="utf-8").read()
    prefix = "window.TANGLES_DATA = "
    base_td = json.loads(raw_js[raw_js.index(prefix) + len(prefix) :].rstrip(";\n"))

    # If re-running on an already-upgraded tangles_data.js, keep only in_c586 items as base
    base_atoms = [a for a in base_td["atoms"] if a.get("in_c586", True)]
    base_configs = [c for c in base_td["configs"] if c.get("in_c586", True)]
    assert len(base_atoms) == 91, f"Expected 91 base atoms, got {len(base_atoms)}"
    assert len(base_configs) == 586, f"Expected 586 base configs, got {len(base_configs)}"

    for a in base_atoms:
        a["in_c586"] = True
    for c in base_configs:
        c["in_c586"] = True

    atoms79 = parse_atom_graphs(FTD_LEAN)
    _, cfgs633 = parse_schemas_and_configs(DISC_LEAN)
    cfg_by_id = {cid: (ring, m, deg, rows) for cid, ring, m, deg, rows in cfgs633}

    ftd_txt = open(FTD_LEAN, encoding="utf-8").read()
    reg_txt = open(REG_LEAN, encoding="utf-8").read()

    # Map skeleton keys existing in base_td
    core_key_to_id = {
        (3, (2, 2, 2)): "C_01",
        (6, (3, 3, 3, 3, 3, 5)): "C_02",
        (7, (3, 3, 3, 3, 3, 3, 6)): "C_03",
        (8, (3, 3, 3, 3, 3, 3, 3, 7)): "C_04",
        (8, (3, 3, 3, 3, 4, 4, 5, 5)): "C_05",
        (9, (3, 3, 3, 3, 3, 4, 4, 5, 6)): "C_06",
        (10, (3, 3, 3, 3, 3, 3, 4, 4, 5, 7)): "C_07",
        (11, (3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 6)): "C_08",
        (11, (3, 3, 3, 3, 3, 3, 3, 4, 4, 6, 7)): "C_09",
    }

    skeletons = [s for s in base_td["skeletons"]]
    # Trim any previously appended >25 skeletons if re-running
    skeletons = [s for s in skeletons if int(s["skel_id"].split("_")[1]) <= 25]
    for s in skeletons:
        s["atom_ids"] = [aid for aid in s["atom_ids"] if aid in {a["atom_id"] for a in base_atoms}]

    skel_by_signature = {}
    for s in skeletons:
        degs = tuple(sorted(sum(1 for u, w, _ in s["geom"]["edges"] if u == nd["id"] or w == nd["id"]) for nd in s["geom"]["nodes"]))
        skel_by_signature[(s["m"], degs)] = s

    cores = [c for c in base_td["cores"]]
    for c in cores:
        c["atom_ids"] = [aid for aid in c["atom_ids"] if aid in {a["atom_id"] for a in base_atoms}]
        c["skeleton_ids"] = [sid for sid in c["skeleton_ids"] if int(sid.split("_")[1]) <= 25]
    core_by_id = {c["core_id"]: c for c in cores}

    # Add the +5 new composable prime tangles: M_39, M_40, M_41, R_29, R_30
    # (Note: M_37 and M_38 in FastTangleData586 are the 2 bowtie tangles #73/#74 already represented by P_09/P_10)
    new_atoms_out = []
    for kind, aid, spec, ct in atoms79:
        if aid in ("M_37", "M_38") or aid in {a["atom_id"] for a in base_atoms}:
            continue
        sk, ck, snips, adj_s, ear_set, ring_touch = closed_skel_and_core_from_spec(kind, spec)
        cid_core = core_key_to_id[ck]
        if sk in skel_by_signature:
            sid = skel_by_signature[sk]["skel_id"]
            skel_by_signature[sk]["atom_ids"].append(aid)
        else:
            sid = f"S_{len(skeletons) + 1:02d}"
            m_v = sk[0]
            buried_set = {u for u in range(m_v) if not ring_touch[u] and u not in ear_set and ck[0] > 3}
            rim = [u for u in range(m_v) if u not in buried_set]
            bpos_s = {u: (0.95 * math.cos(2 * math.pi * idx / max(1, len(rim))), 0.95 * math.sin(2 * math.pi * idx / max(1, len(rim)))) for idx, u in enumerate(rim)}
            coords_s = solve_tutte_layout(m_v, bpos_s, adj_s)
            s_nodes = [{
                "id": u, "label": f"V{u}", "kind": "I",
                "role": "buried_hub" if u in buried_set else ("ear_snip" if u in ear_set else "core_rim"),
                "deg": max(5, 5 if u in ear_set else (len(adj_s[u]) if u in buried_set else 6)),
                "x": coords_s[u][0], "y": coords_s[u][1],
            } for u in range(m_v)]
            s_edges = [
                [u, w, "ear_edge" if (u in ear_set or w in ear_set) else ("hub_spoke" if (u in buried_set or w in buried_set) else "core_rim")]
                for u in range(m_v) for w in sorted(adj_s[u]) if w > u
            ]
            new_skel = {
                "skel_id": sid, "m": m_v, "core_id": cid_core,
                "ear_snips": snips, "atom_ids": [aid],
                "geom": {"nodes": s_nodes, "edges": s_edges},
            }
            skeletons.append(new_skel)
            skel_by_signature[sk] = new_skel
            if sid not in core_by_id[cid_core]["skeleton_ids"]:
                core_by_id[cid_core]["skeleton_ids"].append(sid)

        core_by_id[cid_core]["atom_ids"].append(aid)

        if kind == "R":
            n_ring, m_loc, pu, pv, ring_adj, int_adj = spec
            geom = build_new_capR_geom(spec)
            new_atoms_out.append({
                "atom_id": aid,
                "category": "R",
                "category_name": "Open-Pole Right Cap (+47 Restored)",
                "usage": 0,
                "in_c586": False,
                "is_achiral": False,
                "m_local": m_loc,
                "n_ring": n_ring,
                "canon_entries": len(ct),
                "labeled_entries": len(ct) * 24,
                "orb86_support": min(86, len(ct)),
                "geom": geom,
                "config_ids": [],
                "skel_id": sid,
                "core_id": cid_core,
                "ear_snips": snips,
            })
        else:
            n_top, n_bot, m_loc, u1, v1, u2, v2, top_adj, bot_adj, int_adj = spec
            btype = "u_hinge" if u1 == u2 else ("v_hinge" if v1 == v2 else "2_2_chord")
            geom = build_new_bimod_geom(spec)
            new_atoms_out.append({
                "atom_id": aid,
                "category": "M",
                "category_name": f"Bimodule ({btype}, +47 Restored)",
                "btype": btype,
                "usage": 0,
                "in_c586": False,
                "is_achiral": False,
                "m_local": m_loc,
                "n_top": n_top,
                "n_bot": n_bot,
                "delta_r": n_top + n_bot - 2,
                "delta_m": m_loc - 2,
                "delta_beta": n_top + n_bot - 2,
                "period_p": 2,
                "burn_in_k0": 4,
                "spectral_rho": 4.0,
                "canon_entries": len(ct),
                "labeled_entries": len(ct) * 24,
                "geom": geom,
                "config_ids": [],
                "skel_id": sid,
                "core_id": cid_core,
                "ear_snips": snips,
            })

    # Insert new M atoms right after M_36 and new R atoms right after R_28 so category groupings stay contiguous
    atoms_all = []
    for a in base_atoms:
        atoms_all.append(a)
        if a["atom_id"] == "M_36":
            atoms_all.extend([na for na in new_atoms_out if na["category"] == "M"])
        elif a["atom_id"] == "R_28":
            atoms_all.extend([na for na in new_atoms_out if na["category"] == "R"])

    assert len(atoms_all) == 96, f"Expected 96 total atoms, got {len(atoms_all)}"

    # Build the +47 restored configurations from FastTangleData586 + FastTangleRegistry586 + DischargingData586
    base_cids = {c["pool_id"] for c in base_configs}
    missing_cids = sorted(set(range(633)) - base_cids)
    assert len(missing_cids) == 47

    restored_configs = []
    for cid in missing_cids:
        ring, m, deg, rows = cfg_by_id[cid]
        cm_name = re.search(rf'def cf_{cid} : Conf := \{{\s*name := "([^"]+)"', ftd_txt)
        name = cm_name.group(1) if cm_name else f"cfg.{cid}"

        em = re.search(rf"def fastEntry_{cid} : (\w+) := (\w+)\s+{cid}\b", reg_txt)
        etype = em.group(1) if em else "TangleDEntry"
        if etype == "TangleDEntry":
            kind, stratum = "D", "Pure_D"
        elif etype == "TangleCEntryF":
            kind, stratum = "C", "Pure_CF"
        else:
            kind, stratum = "C", "Mixed_CM"

        wm = re.search(
            rf"def word_{cid} : GluingWordSpec := \{{\s*"
            rf"lIdx := (\d+),\s*lTau := (true|false),\s*mids := #\[([^\]]*)\],\s*"
            rf"rIdx := (\d+),\s*rTau := (true|false),\s*emb := \{{\s*"
            rf"lRingMap := #\[([^\]]*)\],\s*lIntMap := #\[([^\]]*)\],\s*"
            rf"mTopMaps := (#\[(?:#\[[^\]]*\]\s*,?\s*)*\]),\s*"
            rf"mBotMaps := (#\[(?:#\[[^\]]*\]\s*,?\s*)*\]),\s*"
            rf"mIntMaps := (#\[(?:#\[[^\]]*\]\s*,?\s*)*\]),\s*"
            rf"rRingMap := #\[([^\]]*)\],\s*rIntMap := #\[([^\]]*)\],\s*"
            rf"polePairs := #\[([^\]]*)\],\s*owner := #\[([^\]]*)\]",
            ftd_txt,
        )
        assert wm, f"Missing word_{cid}"
        l_idx = int(wm.group(1))
        l_tau = 1 if wm.group(2) == "true" else 0
        mids = [(int(a), 1 if b == "true" else 0) for a, b in re.findall(r"\((\d+),\s*(true|false)\)", wm.group(3))]
        r_idx = int(wm.group(4))
        r_tau = 1 if wm.group(5) == "true" else 0
        l_rmap = parse_arr1d(wm.group(6))
        m_tmaps = parse_arr2d_simple(wm.group(8))
        m_bmaps = parse_arr2d_simple(wm.group(9))
        r_rmap = parse_arr1d(wm.group(11))
        pole_pairs = parse_pairs(wm.group(13))
        owners = parse_pairs(wm.group(14))

        ast_word = [["L", f"L_{l_idx:02d}", l_tau]]
        for mid_i, mid_t in mids:
            ast_word.append(["M", f"M_{mid_i:02d}", mid_t])
        ast_word.append(["R", f"R_{r_idx:02d}", r_tau])

        int_slice = {u: owners[u][0] for u in range(m)}
        ring_slice = {}
        for idx_s, r_list in enumerate([l_rmap] + [t + b for t, b in zip(m_tmaps, m_bmaps)] + [r_rmap]):
            for rv in r_list:
                if rv not in ring_slice:
                    ring_slice[rv] = idx_s
        for rv in range(ring):
            ring_slice.setdefault(rv, 0)

        cuts_out = []
        for s_idx, (pu, pv) in enumerate(pole_pairs):
            t_cut = m_tmaps[s_idx][0] if s_idx < len(m_tmaps) and m_tmaps[s_idx] else (r_rmap[0] if r_rmap else 0)
            b_cut = m_bmaps[s_idx][-1] if s_idx < len(m_bmaps) and m_bmaps[s_idx] else (r_rmap[-1] if r_rmap else 0)
            cuts_out.append({"step": s_idx, "u": pu, "v": pv, "t": t_cut, "b": b_cut})

        # Parse contractible X edges if C-reducible
        x_pairs = []
        eq_r_m = re.search(rf"def eqR_{cid} : List \(Nat × Nat\) := \[([^\]]*)\]", ftd_txt)
        eq_i_m = re.search(rf"def eqI_{cid} : List \(Nat × Nat\) := \[([^\]]*)\]", ftd_txt)
        x_tokens = []
        if eq_r_m:
            for u_i, r_j in parse_pairs(eq_r_m.group(1)):
                x_pairs.append((min(u_i, m + r_j), max(u_i, m + r_j)))
                x_tokens.append(f"I{u_i}-R{r_j}")
        if eq_i_m:
            for u_i, v_j in parse_pairs(eq_i_m.group(1)):
                x_pairs.append((min(u_i, v_j), max(u_i, v_j)))
                x_tokens.append(f"I{u_i}-I{v_j}")
        x_str = ";".join(x_tokens) if x_tokens else "-"
        x_set = set(x_pairs)

        # Build planar Tutte geometry for config `cid`
        ntot = m + ring
        adj = [set() for _ in range(ntot)]
        for i in range(ring):
            adj[m + i].add(m + ((i + 1) % ring))
            adj[m + ((i + 1) % ring)].add(m + i)
        for u in range(m):
            for is_r, val in rows[u]:
                nb = (m + val) if is_r else val
                adj[u].add(nb)
                adj[nb].add(u)

        bpos = {m + i: (math.cos(2 * math.pi * i / ring), math.sin(2 * math.pi * i / ring)) for i in range(ring)}
        coords = solve_tutte_layout(ntot, bpos, adj)
        ring_cnt = [sum(1 for is_r, _ in rows[u] if is_r) for u in range(m)]

        nodes_out = []
        for u in range(m):
            role = "buried_hub" if ring_cnt[u] == 0 else "interior"
            nodes_out.append({
                "id": u, "label": f"I{u}", "kind": "I", "role": role,
                "deg": deg[u], "x": coords[u][0], "y": coords[u][1], "slice": int_slice[u]
            })
        for i in range(ring):
            uid = m + i
            nodes_out.append({
                "id": uid, "label": f"R{i}", "kind": "R", "role": "ring",
                "deg": len(adj[uid]), "x": coords[uid][0], "y": coords[uid][1], "slice": ring_slice[i]
            })

        edges_out = []
        for u in range(ntot):
            for w in sorted(adj[u]):
                if w > u:
                    ek = "contract_X" if (u, w) in x_set else (
                        "ring" if (u >= m and w >= m) else ("spoke" if (u < m and w >= m) else "interior")
                    )
                    edges_out.append([u, w, ek])
        for a_x, b_x in sorted(x_set):
            if b_x not in adj[a_x]:
                edges_out.append([a_x, b_x, "contract_X"])

        restored_configs.append({
            "pool_id": cid,
            "name": name,
            "kind": kind,
            "stratum": stratum,
            "ring": ring,
            "m": m,
            "deg": deg,
            "X": x_str,
            "is_composite": True,
            "in_c586": False,
            "k_bimodules": len(mids),
            "global_mirror": 0,
            "ext": 0,
            "reached": 0,
            "bad": 0,
            "depth": 0,
            "ast_word": ast_word,
            "geom": {"nodes": nodes_out, "edges": edges_out, "cuts": cuts_out},
        })

    configs_all = sorted(base_configs + restored_configs, key=lambda x: x["pool_id"])
    assert len(configs_all) == 633

    # Recompute exact `config_ids` and `usage` across all 633 configurations
    atom_cfg_map = defaultdict(set)
    atom_occ_count = defaultdict(int)
    for c in configs_all:
        for _, aid, _ in c["ast_word"]:
            atom_cfg_map[aid].add(c["pool_id"])
            atom_occ_count[aid] += 1

    for a in atoms_all:
        aid = a["atom_id"]
        a["config_ids"] = sorted(atom_cfg_map.get(aid, set()))
        a["usage"] = atom_occ_count.get(aid, len(a["config_ids"]))

    total_canon_entries = sum(len(ct) for _, _, _, ct in atoms79)
    payload = {
        "meta": {
            "total_configs": 633,
            "core586_configs": 586,
            "restored47_configs": 47,
            "composite_configs": 614,
            "prime_configs": 19,
            "bowtie_pinch_configs": 10,
            "buried_wheel_configs": 9,
            "left_caps": 6,
            "bimodules": 40,
            "right_caps": 31,
            "total_atoms": 96,
            "core586_atoms": 91,
            "restored47_atoms": 5,
            "closed_skeletons": len(skeletons),
            "irreducible_wheel_cores": len(cores),
            "ultimate_root_seeds": 1,
            "unoriented_tangle_tables": 77,
            "prime_tangles_total": 79,
            "canonical_atom_entries": total_canon_entries,
            "monolithic_ext_entries": 4450000,
            "compression_vs_ext": round(4450000 / max(1, total_canon_entries), 2),
            "compression_vs_classes": 2474.91,
        },
        "cores": cores,
        "skeletons": skeletons,
        "atoms": atoms_all,
        "configs": configs_all,
    }

    js_str = "// Auto-generated 3D Atomic Tangle & Gluing AST Dataset for Verified RSST C = 633 (586 Core + 47 Restored)\n"
    js_str += "window.TANGLES_DATA = " + json.dumps(payload, separators=(",", ":")) + ";\n"
    with open(TANGLES_JS, "w", encoding="utf-8") as f:
        f.write(js_str)

    print(
        f"[DONE] Wrote {TANGLES_JS} ({len(js_str):,} bytes): "
        f"{len(configs_all)} configs (586 core + 47 restored), "
        f"{len(atoms_all)} atoms (6 L + 40 M + 31 R + 19 P), "
        f"{len(skeletons)} skeletons, {len(cores)} wheel cores, {total_canon_entries:,} canonical entries!"
    )
    print("New atoms core mapping:", [(a["atom_id"], a["skel_id"], a["core_id"], a["usage"]) for a in new_atoms_out])


if __name__ == "__main__":
    main()
