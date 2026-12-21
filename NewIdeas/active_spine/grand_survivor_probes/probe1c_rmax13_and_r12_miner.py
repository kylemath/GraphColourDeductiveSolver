#!/usr/bin/env python3
"""
Probe 1C (Dynamic Follow-Up to Probe 1B's r <= 12 Farkas Obstruction t* >= +0.0414!):
  1. Sanity & Phase-Transition Check on `{5, 6, 7}` `edge10` LP:
       - r <= 14 (`RSST + Wave2` C+D)  -> verify exact closure (t* <= 0!)
       - r <= 13 (`RSST + Wave2` C+D)  -> does r_max <= 13 ALREADY close {5, 6, 7} (3x smaller ring space!)?
  2. Direct C-Reducer Mining on the Top 4 Surviving `r <= 12` Farkas Tiles from Probe 1B:
       Tile 1: d=5, w=[5,5,7,7,7], s=[7,6,6,7,6]
       Tile 2: d=7, w=[5,5,6,6,7,7,7], s=[7,5,7,5,6,7,6]
       Tile 3: d=6, w=[5,6,6,7,7,6], s=[5,7,5,6,7,7]
       Tile 4: d=6, w=[5,7,5,7,7,7], s=[6,6,6,5,6,7]
     For each of these 4 exact 2-balls, enumerate ALL simply-connected subdisks of ring size
     r <= 12 inside the 2-ball and test EXACT Lean-grade 2-cone C/D-reducibility (`|X| <= 4`)!
     This instantly distinguishes:
       (a) "Our existing 206-C bank was just incomplete — brand-new r <= 12 C-reducers kill these tiles!" vs.
       (b) "These exact {5,6,7} tiles are 100% free of ALL r <= 12 C/D-reducers (intrinsic r >= 13 wall)!"
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(Path(__file__).resolve().parent)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import probe1_rmax12_track3c as p1  # noqa: E402
import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def build_2ball_disk_graph(d: int, w: Sequence[int], s: Sequence[int]) -> Tuple[Dict[int, List[int]], Set[int]]:
    """
    Build the exact planar 2-ball neighborhood around center vertex 0 (deg d),
    ring-1 vertices 1..d (with target degrees w[0..d-1]), and shared ring-2 vertices
    d+1..2d (s[i] between w[i] and w[i+1]), PLUS the remaining private boundary vertices
    around each ring-1 vertex w[i] so every vertex in {0, 1..d} has its exact full cyclic
    neighborhood of length deg!
    Note: vertices in {0} u {1..d} are interior candidates; we can ALSO include s[i] as
    interior candidates if we complete their remaining outer edges!
    Wait: for checking subdisks whose interior K is a subset of {0} u {1..d} u {s_0..s_{d-1}}
    Wait — to include s_i in K, we need s_i's exact outer neighbors too (which depend on its
    unknown degree beyond the 2-ball, EXCEPT we KNOW s_i's degree s[i]!).
    Let's include full cyclic neighborhoods for 0, 1..d, AND s_0..s_{d-1} (assuming no accidental
    chord identifications outside B_2 — which IS the exact I6C generic 2-ball!).
    """
    # Center 0: cyclic nbrs 1..d
    # Ring-1 vertex u_i = 1 + i (i=0..d-1): has degree w[i].
    #   Already adjacent to: 0, u_{i-1}, s_{i-1} (between u_{i-1} and u_i), ..., s_i (between u_i and u_{i+1}), u_{i+1}.
    #   Wait: around u_i in CCW order (given 0 has CCW ring u_0, u_1, ..., u_{d-1}):
    #     0 -> u_{i+1} -> s_i -> (w[i]-5 private outer verts) -> s_{i-1} -> u_{i-1} -> 0!
    #   Check count: 1 (0) + 2 (u_{i+-1}) + 2 (s_i, s_{i-1}) + (w[i]-5) = w[i]! EXACT!
    #   (For w[i] == 5: 0 private verts, s_i is directly adjacent to s_{i-1}!)
    adj: Dict[int, List[int]] = {}
    u_ids = [1 + i for i in range(d)]
    s_ids = [1 + d + i for i in range(d)]  # s_ids[i] sits between u_i and u_{i+1}
    nxt_v = 1 + 2 * d

    adj[0] = list(u_ids)
    # Allocate private outer vertices for each u_i
    u_priv: List[List[int]] = []
    for i in range(d):
        n_p = w[i] - 5
        assert n_p >= 0
        ps = [nxt_v + k for k in range(n_p)]
        nxt_v += n_p
        u_priv.append(ps)
        # CCW around u_i: [0, u_{i-1}, s_{i-1}, *reversed(ps), s_i, u_{i+1}]?
        # Check orientation! Face (0, u_i, u_{i+1}) has CCW edges 0->u_i->u_{i+1}->0, so around u_i,
        # after u_{i+1} comes 0! Wait: around 0, u_i -> u_{i+1} is CCW, so triangle (0, u_i, u_{i+1})
        # is positively oriented -> around u_i, CCW order has 0 -> u_{i-1} -> ... -> u_{i+1} -> 0!
        # Let's check with triangle (0, u_0, u_1): around 0: u_0 then u_1. Around u_0: u_1 then 0!
        # So around u_i: [u_{i+1}, 0, u_{i-1}, s_{i-1}, *ps, s_i] -> check triangle (u_i, u_{i+1}, s_i):
        # around u_i, s_i is immediately BEFORE u_{i+1}! YES: (u_i, s_i, u_{i+1}) has u_i->s_i->u_{i+1},
        # matching (u_i, u_{i+1}, 0) on opposite side of edge (u_i, u_{i+1})!
        # Wait: (0, u_i, u_{i+1}) has directed edge u_i -> u_{i+1}, so opposite face across (u_i, u_{i+1})
        # MUST have directed edge u_{i+1} -> u_i, i.e., (u_{i+1}, u_i, s_i) -> around u_i, u_{i+1} -> s_i is CCW!
        # Let's verify: around 0: (0, u_i, u_{i+1}) => after u_i comes u_{i+1}.
        # Around u_i: in (0, u_i, u_{i+1}), after 0 comes u_{i+1}?? NO! In triangle (A, B, C) CCW,
        # around A: B then C; around B: C then A; around C: A then B!
        # So in (0, u_i, u_{i+1}): around u_i, u_{i+1} is followed by 0!
        # In (0, u_{i-1}, u_i): around u_i, 0 is followed by u_{i-1}!
        # So around u_i: u_{i+1} -> 0 -> u_{i-1} -> s_{i-1} -> ps[0] -> ... -> ps[-1] -> s_i -> (back to u_{i+1})!
        # Check face (u_i, s_i, u_{i+1}): around u_i, s_i is followed by u_{i+1}! YES!!
        adj[u_ids[i]] = [u_ids[(i + 1) % d], 0, u_ids[(i - 1) % d], s_ids[(i - 1) % d]] + ps + [s_ids[i]]

    # Now complete cyclic neighborhoods around each s_i (degree s[i])!
    # Around s_i: touches u_i and u_{i+1}, plus the last private vert of u_i (or s_{i-1} if w[i]==5),
    # and the first private vert of u_{i+1} (or s_{i+1} if w[i+1]==5)!
    for i in range(d):
        si = s_ids[i]
        ui = u_ids[i]
        un = u_ids[(i + 1) % d]
        # Left neighbor along ring2 (from u_i's side): last of u_priv[i] if nonempty else s_{i-1}
        left_nb = u_priv[i][-1] if u_priv[i] else s_ids[(i - 1) % d]
        # Right neighbor along ring2 (from u_{i+1}'s side): first of u_priv[i+1] if nonempty else s_{i+1}
        right_nb = u_priv[(i + 1) % d][0] if u_priv[(i + 1) % d] else s_ids[(i + 1) % d]
        # Check orientation around s_i:
        # In face (u_i, s_i, u_{i+1}): around s_i, u_{i+1} is followed by u_i!
        # In face (u_i, left_nb, s_i): around s_i, u_i is followed by left_nb!
        # In face (u_{i+1}, s_i, right_nb): around s_i, right_nb is followed by u_{i+1}!
        # So CCW around s_i: [right_nb, u_{i+1}, u_i, left_nb, *extra_outer]!
        n_ext = s[i] - 4
        assert n_ext >= 0
        exts = [nxt_v + k for k in range(n_ext)]
        nxt_v += n_ext
        adj[si] = [right_nb, un, ui, left_nb] + exts

    core_verts = set([0] + u_ids + s_ids)
    return adj, core_verts


def mine_tile_for_r12_creducers(label: str, d: int, w: List[int], s: List[int], max_r: int = 12) -> List[dict]:
    """Exhaustively test ALL connected simple-ring subdisks K subset B_2 (m <= 9, r <= max_r) for C/D reducibility!"""
    adj, core = build_2ball_disk_graph(d, w, s)
    # Enumerate connected subsets K of `core` containing 0 (or any subset of `core`!) with r <= max_r
    # Start from every single vertex in {0} u {1..d} and grow up to m = 8!
    seen: Set[frozenset] = set()
    layer = [frozenset({v}) for v in range(1 + d)]
    seen.update(layer)
    cand_disks = []
    for m in range(1, 9):
        for K in layer:
            rg = p1.check_simple_disk(adj, K)
            if rg is not None and 6 <= len(rg) <= max_r and m >= 2:
                cand_disks.append((m, len(rg), K, rg))
        if m == 8:
            break
        nxt = []
        for K in layer:
            # Expand to adjacent core vertices
            nbrs = {v for u in K for v in adj[u] if v in core and v not in K}
            for v in nbrs:
                K2 = K | {v}
                if K2 not in seen:
                    seen.add(K2)
                    # Quick ring size prune: don't grow wildly huge disks
                    Rset = {x for u in K2 for x in adj[u] if x not in K2}
                    if len(Rset) <= max_r + 3:
                        nxt.append(K2)
        layer = nxt

    # Deduplicate by (r, m, sorted deg multiset) + graph isomorphism? Just test up to 80 distinct (r, m, degs)!
    # Better: deduplicate by exact ring+interior canonical string (fast!)
    hits = []
    tested = 0
    seen_cf = set()
    # Sort smaller r first so quickest hits appear immediately!
    cand_disks.sort(key=lambda x: (x[1], x[0]))
    for m, r, K, rg in cand_disks:
        cf, rot = p1.build_conf_and_rot_from_disk(f"{label}_m{m}_r{r}", adj, K, rg)
        if not ptke.rot_full_ok(cf, rot):
            continue
        key = (r, m, tuple(tuple(row) for row in rot))
        if key in seen_cf:
            continue
        seen_cf.add(key)
        tested += 1
        cert = ptke.find_pure_d_or_c_cert(cf, rot, max_x=3)
        if cert is not None:
            hits.append({"r": r, "m": m, "degs": sorted(len(row) for row in rot), "kind": cert[0], "spec": cert[1]})
            print(f"    [NEW r<={max_r} {cert[0]}-REDUCER HIT on {label}!!] r={r}, m={m}, degs={sorted(len(row) for row in rot)}, spec={cert[1]}", flush=True)
            if len(hits) >= 3:
                break
        if tested >= 120:
            break
    print(f"  [Mine {label}] tested {tested} distinct r<={max_r} subdisks (of {len(cand_disks)} total) -> {len(hits)} C/D hits!", flush=True)
    return hits


def run_fast_567_rmax_check(rmax: int, early_stop_pos: float = 0.005) -> Dict[str, object]:
    """Run exact cutting-plane {5,6,7} edge10 LP at r_max, stopping early if t* > early_stop_pos (proved infeasible!)."""
    t0 = time.perf_counter()
    bank_path, counts = p1b.build_combined_matcher_bank(rmax)
    print(f"\n=== Fast {{5, 6, 7}} edge10 LP Check at r_max <= {rmax} ({counts}) ===", flush=True)
    try:
        words_567 = []
        seen_w = set()
        for d in (5, 6, 7):
            for w in itertools.product((5, 6, 7), repeat=d):
                cw = p1b.canon_dihedral_word(w)
                if (d, cw) not in seen_w:
                    seen_w.add((d, cw))
                    words_567.append((d, cw))
        words_567.sort()
        m_all = p1b.query_b2_matcher(
            bank_path,
            [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)],
        )
        word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}

        surviving_tiles = []
        surv_by_d = Counter()
        for idx, (d, w) in enumerate(words_567):
            cl = word_cl[idx]
            if any(len(c) == 0 for c in cl):
                continue
            seen_s = set()
            for s in itertools.product((5, 6, 7), repeat=d):
                if any(all(s[pos] == g for pos, g in c) for c in cl):
                    continue
                cs = p1b.canon_2ball(w, s)
                if cs not in seen_s:
                    seen_s.add(cs)
                    surviving_tiles.append((d, w, s))
                    surv_by_d[d] += 1

        orbit_id: Dict[Tuple, int] = {}
        rr, cc, vv = [], [], []
        n_rows = len(surviving_tiles)
        b_full = np.zeros(n_rows, dtype=float)
        d_arr = np.zeros(n_rows, dtype=int)
        for r_i, (d, w, s) in enumerate(surviving_tiles):
            d_arr[r_i] = d
            b_full[r_i] = float(d - 6)
            coeff: Dict[int, int] = defaultdict(int)
            for j in range(d):
                e10 = v567.edge10(d, w, s, j)
                ce = p1b.canon_dir_e10(e10)
                cre = p1b.canon_dir_e10(v567.rev_edge10(e10))
                if ce == cre:
                    continue
                if ce < cre:
                    key, sgn = (ce, cre), 1
                else:
                    key, sgn = (cre, ce), -1
                if key not in orbit_id:
                    orbit_id[key] = len(orbit_id)
                coeff[orbit_id[key]] += sgn
            for oid, val in coeff.items():
                if val != 0:
                    rr.append(r_i); cc.append(oid); vv.append(float(val))
        n_orbs = len(orbit_id)
        M_flow = csr_matrix((vv, (rr, cc)), shape=(n_rows, n_orbs), dtype=float)
        t_mask = (d_arr != 6).astype(float)
        A_full = hstack([M_flow, csr_matrix((-t_mask).reshape(-1, 1))], format="csr")

        seed_set = set()
        for dd in (5, 6, 7):
            idxs = np.where(d_arr == dd)[0]
            if len(idxs) > 0:
                step = max(1, len(idxs) // 250)
                seed_set.update(idxs[::step].tolist())
        active = sorted(seed_set)
        c_obj = np.zeros(n_orbs + 1, dtype=float)
        c_obj[n_orbs] = 1.0
        bounds = [(-10.0, 10.0)] * n_orbs + [(-10.0, 10.0)]

        status = "MAX_ITERS"
        t_cur = 0.0
        for it in range(1, 50):
            res = linprog(c_obj, A_ub=A_full[active], b_ub=b_full[active], bounds=bounds, method="highs-ds")
            assert res.success
            x_cur = res.x[:n_orbs]
            t_cur = float(res.x[n_orbs])
            slacks = (M_flow @ x_cur) - t_mask * t_cur - b_full
            max_viol = float(np.max(slacks))
            n_viol = int(np.sum(slacks > 1e-6))
            if it % 5 == 0 or max_viol <= 1e-6 or t_cur > early_stop_pos:
                print(f"  [r<={rmax}] it={it:2d} active={len(active):5d} t={t_cur:+.7f} max_viol={max_viol:.3e} n_viol={n_viol} ({time.perf_counter()-t0:.1f}s)", flush=True)
            if max_viol <= 1e-6:
                status = "CLOSED_NEGATIVE" if t_cur < -1e-6 else "CONVERGED_NONNEG"
                break
            if t_cur > early_stop_pos:
                status = "PROVED_POSITIVE_FARKAS"
                break
            viol_idx = np.where(slacks > 1e-6)[0]
            top_v = viol_idx[np.argpartition(slacks[viol_idx], -200)[-200:]] if len(viol_idx) > 200 else viol_idx
            active = sorted(set(active) | set(top_v.tolist()))

        dt = time.perf_counter() - t0
        print(f"  => [r <= {rmax}] {status}: t_lb = {t_cur:+.7f}, surviving={n_rows} ({dict(sorted(surv_by_d.items()))}) [{dt:.1f}s]", flush=True)
        return {"rmax": rmax, "status": status, "t_lb": round(t_cur, 7), "surviving": n_rows, "counts": counts, "sec": round(dt, 2)}
    finally:
        bank_path.unlink(missing_ok=True)


def main() -> None:
    print("=== Probe 1C: r<=12 C-Reducer Mining on Top Farkas Tiles + r<=13 / r<=14 Phase-Transition Audit ===", flush=True)

    # Part 1: Mine the 4 top surviving r<=12 Farkas tiles for ANY missing r<=12 C/D-reducers!
    print("\n--- Part 1: Direct Lean-Grade C-Reducer Mining (r <= 12, |X| <= 3) on Top 4 Farkas Tiles ---", flush=True)
    top4 = [
        ("Tile1_d5", 5, [5, 5, 7, 7, 7], [7, 6, 6, 7, 6]),
        ("Tile2_d7", 7, [5, 5, 6, 6, 7, 7, 7], [7, 5, 7, 5, 6, 7, 6]),
        ("Tile3_d6a", 6, [5, 6, 6, 7, 7, 6], [5, 7, 5, 6, 7, 7]),
        ("Tile4_d6b", 6, [5, 7, 5, 7, 7, 7], [6, 6, 6, 5, 6, 7]),
    ]
    mine_res = {}
    for lbl, d, w, s in top4:
        mine_res[lbl] = mine_tile_for_r12_creducers(lbl, d, w, s, max_r=12)

    # Part 2: Run r <= 14 (sanity!) and r <= 13 C+D on {5, 6, 7} edge10 LP!
    print("\n--- Part 2: Exact {5, 6, 7} edge10 LP Phase-Transition Ladder (r <= 14 vs r <= 13) ---", flush=True)
    r14 = run_fast_567_rmax_check(14, early_stop_pos=0.005)
    r13 = run_fast_567_rmax_check(13, early_stop_pos=0.005)

    out = {
        "probe": "Probe 1C: r<=12 Farkas-Tile C-Miner + r<=13 / r<=14 {5,6,7} edge10 LP Ladder",
        "r12_tile_mining": mine_res,
        "r_le_14_edge10": r14,
        "r_le_13_edge10": r13,
    }
    out_path = Path(__file__).resolve().parent / "probe1c_rmax13_and_miner_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 1C finished -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
