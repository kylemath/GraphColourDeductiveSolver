#!/usr/bin/env python3
"""
probe8b_rmax13_complete_closure.py

TARGET #1 (Y1) — COMPLETE, ZERO-OMISSION, ZERO-WHEEL-LIFTING r_max <= 13 CLOSURE ON {5, 6, 7}:
Fixes Probe 8's zero-trust audit catches AND adds the r = 13, m = 12 Pure-D `E_BC` (`t57_5`)
double-2-ball killer of T_{5,7}:
  1. ZERO preloaded r = 14 files: uses clean zero-preload `diamond12_r13_clean` and
     `crown15_r13_clean` binaries, seeded ONLY with strictly r <= 13 verified C+D configs
     (from `wave2_pool_r14_dc.txt`, `unified_pured_r14_bank_alldeg.txt`, and
     `phase11_complete_567_pured_bank.txt`, strictly filtered to r <= 13!).
  2. ZERO omission: enumerates 100% of ALL `crown15` faces (42,174) directly from our r <= 13
     alive `c12_set` AND 100% of ALL `diamond12` edges directly from `s10_set` + `w8_set`.
  3. Sweeps BOTH complete sets against strictly r <= 13 keys (`SWEEP_BANK_KEYS 13 9`), also
     recording exact I6C `topo_dead` entries (`amb.nh < 0`).
  4. Solves the COMPLETE r <= 13 `{5, 6, 7}` LP with `E_BC` (`B7 <-> C7` forbidden by verified
     r = 13, m = 12 Pure-D `t57_5`) and `T_6`-preserving Euler objective:
       - d in {5, 7}:  q_final(u) <= t
       - d == 6:       q_final(u) <= 0
     Notice by Euler's formula sum_{u in V} (6 - deg(u)) = 12, any t* < 0 gives:
       12 <= sum q_final(u) <= t* * (|V_5| + |V_7|) <= 12 * t* < 0  ==>  CONTRADICTION
     with ZERO wheel-lifting needed!
  5. If t* > -1e-5, runs 6-thread C++ `AUDIT 13 5` + cross-sweep on the Farkas dual support and
     re-solves!
  6. If t* < -1e-5, rounds ALL weights to exact arbitrary-precision Python `int` (Z) and runs a
     zero-float, exact-integer Z verification of every surviving crown15, diamond12, E_BC pair,
     and 2-ball!
"""
from __future__ import annotations

import itertools
import json
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Set, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
SCRATCH = Path("/Users/fulkanjou/.gemini/antigravity/brain/743c01e0-9d7a-4e0b-9bb2-9f210e596907/scratch")

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(Path(__file__).resolve().parent)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402

B7_CANON = p1b.canon_2ball((5, 7, 5, 7, 7, 7, 7), (5, 5, 5, 5, 7, 5, 5))
C7_CANON = p1b.canon_2ball((5, 5, 7, 5, 5, 7, 7), (5, 7, 7, 5, 7, 7, 7))


def export_strict_r13_cfg_keys(rmax: int = 13) -> Tuple[Path, Dict[str, int]]:
    """
    Export STRICTLY r <= rmax verified configs from:
      1. build_combined_matcher_bank(rmax) (wave2 C+D + unified all-deg Pure-D, r <= rmax)
      2. phase11_complete_567_pured_bank.txt (standalone dred_exact-verified Pure-D, strictly r <= rmax)
    """
    bank_path, counts = p1b.build_combined_matcher_bank(rmax)
    out_path = SCRATCH / f"strict_r{rmax}_all_cfg_keys.txt"
    lines = bank_path.read_text().splitlines()
    n_cfg = int(lines[0].strip())
    pos = 1
    out_lines: List[str] = []
    n_bank_567 = 0
    for _ in range(n_cfg):
        hdr = lines[pos].split()
        cid, r, m = int(hdr[0]), int(hdr[1]), int(hdr[2])
        pos += 1
        degs = []
        edges = set()
        for u_int in range(m):
            toks = list(map(int, lines[pos].split()))
            pos += 1
            du = toks[0]
            degs.append(du)
            u_v = r + u_int
            for k in range(du):
                kind = toks[1 + 2 * k]
                val = toks[2 + 2 * k]
                v_v = (r + val) if kind == 0 else val
                a, b = (u_v, v_v) if u_v < v_v else (v_v, u_v)
                edges.add((a, b))
        assert r <= rmax
        if max(degs) <= 7 and min(degs) >= 5 and m >= 4:
            n_bank_567 += 1
            e_sorted = sorted(edges)
            deg_str = "".join(str(d) for d in degs)
            e_str = " ".join(f"{a}:{b}" for a, b in e_sorted)
            out_lines.append(f"CFG {cid} r={r} m={m} S0=0 rounds=0 degs={deg_str} edges={len(e_sorted)} {e_str}")
    if bank_path.exists():
        bank_path.unlink()

    # Also append strictly r <= rmax Pure-D configs from phase11_complete_567_pured_bank.txt!
    p11_path = ROUTE3 / "phase11_complete_567_pured_bank.txt"
    n_p11_r13 = 0
    if p11_path.exists():
        for ln in p11_path.read_text().splitlines():
            if not ln.startswith("CFG "):
                continue
            toks = ln.split()
            r_val = int(toks[2].split("=")[1])
            m_val = int(toks[3].split("=")[1])
            if r_val <= rmax and m_val >= 4:
                n_p11_r13 += 1
                out_lines.append(ln)

    out_path.write_text("\n".join(out_lines) + "\n")
    info = {
        "combined_567_m4": n_bank_567,
        "phase11_pured_r13": n_p11_r13,
        "total_cfg_lines": len(out_lines),
        "raw_counts": counts,
    }
    print(f"Exported {len(out_lines):,} STRICTLY r<={rmax} CFG lines ({n_bank_567:,} C+D + {n_p11_r13:,} phase11 Pure-D)", flush=True)
    return out_path, info


def enumerate_complete_crown15_and_diamond12(
    alive_tiles: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]]
) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]], Set[Tuple[int, ...]], Set[Tuple[int, ...]], Set[Tuple[int, ...]]]:
    c12_set: Set[Tuple[int, ...]] = set()
    s10_set: Set[Tuple[int, ...]] = set()
    w8_set: Set[Tuple[int, ...]] = set()
    for d, w, s in alive_tiles:
        for i in range(d):
            c = v567.corner12(d, w, s, i)
            c12_set.add(c); c12_set.add(v567.mir_corner12(c))
            s10 = v567.spoke10(d, w, s, i)
            s10_set.add(s10); s10_set.add(v567.mir_spoke10(s10))
            w8 = v567.wing8(d, w, s, i)
            w8_set.add(w8); w8_set.add(v567.mir_wing8(w8))

    # Complete crown15 from c12_set (ZERO omission!)
    by_b = defaultdict(list)
    for c12 in c12_set:
        b, c_, a, q, r, p, t2, t3, t0, t1, zq, zp = c12
        by_b[(b, c_, a, q, r, p, t0, t1, zp)].append((t2, t3, zq))
    c15_set: Set[Tuple[int, ...]] = set()
    for c12_a in c12_set:
        a, b, c_, p, q, r, t0, t1, t4, t5, zp, zr = c12_a
        for t2, t3, zq in by_b.get((b, c_, a, q, r, p, t0, t1, zp), ()):
            c12_c = (c_, a, b, r, p, q, t4, t5, t2, t3, zr, zq)
            if c12_c in c12_set:
                c15_set.add(v567.canon_c15((a, b, c_, p, q, r, t0, t1, t2, t3, t4, t5, zp, zq, zr)))
    c15_list = sorted(c15_set)

    # Complete diamond12 from s10_set + w8_set (ZERO omission!)
    by_e8 = defaultdict(list)
    for sv10 in s10_set:
        by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    d12_set: Set[Tuple[int, ...]] = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        for fxv, fpv in by_e8.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            d12_set.add(v567.canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)))
    d12_list = sorted(d12_set)
    print(
        f"Enumerated COMPLETE zero-omission r<=13 sets: crown15={len(c15_list):,}, diamond12={len(d12_list):,} "
        f"(c12={len(c12_set):,}, s10={len(s10_set):,}, w8={len(w8_set):,})",
        flush=True,
    )
    return c15_list, d12_list, c12_set, s10_set, w8_set


def start_and_sweep_clean_diamond12(
    d12_list: List[Tuple[int, ...]], cfg_keys_path: Path, rmax: int = 13
) -> Tuple[Set[int], Set[int], subprocess.Popen]:
    d12_file = SCRATCH / f"complete_r{rmax}_diamond12.txt"
    with open(d12_file, "w") as f:
        for idx, tup in enumerate(d12_list):
            f.write(f"{idx} " + " ".join(str(x) for x in tup) + "\n")
    proc = subprocess.Popen(
        [str(SCRATCH / "diamond12_r13_clean")],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, bufsize=1,
    )
    def send(s: str): proc.stdin.write(s + "\n"); proc.stdin.flush()
    def recv() -> str: return proc.stdout.readline().strip()

    send(f"INIT {d12_file}")
    r1 = recv(); assert r1.startswith("OK_INIT"), r1
    td_ln = recv(); assert td_ln.startswith("TOPO_DEAD"), td_ln
    topo_dead = {int(x) for x in td_ln.split()[2:]}
    send(f"LOAD_KEYS {cfg_keys_path}")
    r2 = recv(); assert r2.startswith("OK_KEYS"), r2
    send(f"SWEEP_BANK_KEYS {rmax} 9")
    r3 = recv(); assert r3.startswith("SWEEP_RES"), r3
    r4 = recv(); assert r4.startswith("KILLED"), r4
    cfg_killed = {int(x) for x in r4.split()[2:]}
    print(f"  [Clean Diamond12 r<={rmax}] {r1} | {r2} | {r3} (topo_dead={len(topo_dead)}, cfg_killed={len(cfg_killed):,})", flush=True)
    return topo_dead, cfg_killed, proc


def start_and_sweep_clean_crown15(
    c15_list: List[Tuple[int, ...]], cfg_keys_path: Path, rmax: int = 13
) -> Tuple[Set[int], Set[int], subprocess.Popen]:
    c15_file = SCRATCH / f"complete_r{rmax}_crown15.txt"
    with open(c15_file, "w") as f:
        for idx, tup in enumerate(c15_list):
            f.write(f"{idx} " + " ".join(str(x) for x in tup) + "\n")
    new_cfg_log = SCRATCH / f"clean_c15_r{rmax}_mined_cfgs.txt"
    if new_cfg_log.exists():
        new_cfg_log.unlink()
    proc = subprocess.Popen(
        [str(SCRATCH / "crown15_r13_clean")],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, bufsize=1,
    )
    def send(s: str): proc.stdin.write(s + "\n"); proc.stdin.flush()
    def recv() -> str: return proc.stdout.readline().strip()

    send(f"INIT {c15_file} {new_cfg_log}")
    r1 = recv(); assert r1.startswith("OK "), r1
    td_ln = recv(); assert td_ln.startswith("TOPO_DEAD"), td_ln
    topo_dead = {int(x) for x in td_ln.split()[2:]}
    send(f"LOAD_KEYS {cfg_keys_path}")
    r2 = recv(); assert r2.startswith("OK_KEYS"), r2
    send(f"SWEEP_BANK_KEYS {rmax} 9")
    r3 = recv(); assert r3.startswith("SWEEP_RES"), r3
    r4 = recv(); assert r4.startswith("KILLED"), r4
    cfg_killed = {int(x) for x in r4.split()[2:]}
    print(f"  [Clean Crown15 r<={rmax}]   {r1} | {r2} | {r3} (topo_dead={len(topo_dead)}, cfg_killed={len(cfg_killed):,})", flush=True)
    return topo_dead, cfg_killed, proc


def solve_complete_lp_and_maybe_certify_int(
    alive_tiles: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]],
    c15_list: List[Tuple[int, ...]],
    d12_list: List[Tuple[int, ...]],
    dead_c15_ids: Set[int],
    dead_d12_ids: Set[int],
    use_ebc: bool,
    round_label: str,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    c12_set = set(); s10_set = set(); w8_set = set()
    psi_id: Dict[Tuple, int] = {}; phi_id: Dict[Tuple, int] = {}; om_id: Dict[Tuple, int] = {}
    psi_keys: List[Tuple] = []; phi_keys: List[Tuple] = []; om_keys: List[Tuple] = []
    tile_p12, tile_s10, tile_w8 = [], [], []
    tile_bc_meta = []  # (is_B7, is_C7, kL, kR)
    b7_found = 0; c7_found = 0

    for d, w, s in alive_tiles:
        p_l, s_l, w_l = [], [], []
        for i in range(d):
            c = v567.corner12(d, w, s, i); mc = v567.mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            pk = c if c <= mc else mc
            if pk not in psi_id: psi_id[pk] = len(psi_id); psi_keys.append(pk)
            p_l.append(psi_id[pk])

            s10 = v567.spoke10(d, w, s, i); ms10 = v567.mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sk = s10 if s10 <= ms10 else ms10
            if sk not in phi_id: phi_id[sk] = len(phi_id); phi_keys.append(sk)
            s_l.append(phi_id[sk])

            w8 = v567.wing8(d, w, s, i); mw8 = v567.mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wk = w8 if w8 <= mw8 else mw8
            if wk not in om_id: om_id[wk] = len(om_id); om_keys.append(wk)
            w_l.append(om_id[wk])
        tile_p12.append(p_l); tile_s10.append(s_l); tile_w8.append(w_l)

        # Mirror-invariant E_BC dart counts!
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        kL1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kL2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.E_BC)
        kR1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        kR2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.REV_E_BC)
        assert kL1 == kL2 and kR1 == kR2
        c2 = p1b.canon_2ball(w, s)
        is_b7 = (d == 7 and c2 == B7_CANON)
        is_c7 = (d == 7 and c2 == C7_CANON)
        if is_b7: b7_found += 1
        if is_c7: c7_found += 1
        tile_bc_meta.append((is_b7, is_c7, kL1, kR1))

    assert b7_found <= 1 and c7_found <= 1, (b7_found, c7_found)
    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi = n_psi
    off_om = n_psi + n_phi
    off_bc = n_psi + n_phi + n_om  # 4 vars: eL_s, eL_o, eR_s, eR_o
    off_t = off_bc + (4 if use_ebc else 0)
    n_vars = off_t + 1

    # Surviving COMPLETE crown15 rows
    c15_r, c15_c, c15_v = [], [], []
    c15_row_ids: List[int] = []
    c15_row_cols: List[Tuple[int, int, int]] = []
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids:
            continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        pks = []
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
            assert c12_v in c12_set
            pks.append(psi_id[v567.canon_p12(c12_v)])
        r_idx = len(c15_row_ids)
        c15_row_ids.append(cid)
        c15_row_cols.append((pks[0], pks[1], pks[2]))
        for col, val in Counter(pks).items():
            c15_r.append(r_idx); c15_c.append(col); c15_v.append(-float(val))
    n_c15 = len(c15_row_ids)
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    # Surviving COMPLETE diamond12 rows
    d12_r, d12_c, d12_v = [], [], []
    d12_row_ids: List[int] = []
    d12_row_cols: List[Tuple[int, int, int, int]] = []
    for did, dc in enumerate(d12_list):
        if did in dead_d12_ids:
            continue
        u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv = dc
        su10 = (u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu)
        sv10 = (v_, u_, x_, p_, r, t0_, q, t1, fxv, fpv)
        wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
        wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
        # Note: canon_d12 might have flipped/reflected orientation; check orientation!
        if su10 not in s10_set or sv10 not in s10_set or wp8 not in w8_set or wx8 not in w8_set:
            # Try the 4 D_2 symmetries of diamond12
            found_sym = False
            for sym in (
                dc,
                (u_, v_, x_, p_, r, q, t1, t0_, fxu, fxv, fpu, fpv),
                (v_, u_, x_, p_, q, r, t0_, t1, fxv, fxu, fpv, fpu),
                (v_, u_, p_, x_, t1, t0_, r, q, fpv, fpu, fxv, fxu),
            ):
                u2, v2, p2, x2, t02, t12, q2, r2, fpu2, fpv2, fxu2, fxv2 = sym
                su = (u2, v2, p2, x2, t12, q2, t02, r2, fpu2, fxu2)
                sv = (v2, u2, x2, p2, r2, t02, q2, t12, fxv2, fpv2)
                wp = (p2, v2, u2, t12, x2, t02, fpv2, fpu2)
                wx = (x2, u2, v2, r2, p2, q2, fxu2, fxv2)
                if su in s10_set and sv in s10_set and wp in w8_set and wx in w8_set:
                    su10, sv10, wp8, wx8 = su, sv, wp, wx
                    found_sym = True
                    break
            assert found_sym, f"Symmetry lookup failed for diamond12 {did}: {dc}"
        c_s1 = phi_id[v567.canon_s10(su10)]
        c_s2 = phi_id[v567.canon_s10(sv10)]
        c_w1 = om_id[v567.canon_w8(wp8)]
        c_w2 = om_id[v567.canon_w8(wx8)]
        r_idx = len(d12_row_ids)
        d12_row_ids.append(did)
        d12_row_cols.append((c_s1, c_s2, c_w1, c_w2))
        cols = (off_phi + c_s1, off_phi + c_s2, off_om + c_w1, off_om + c_w2)
        for col, val in Counter(cols).items():
            d12_r.append(r_idx); d12_c.append(col); d12_v.append(-float(val))
    n_d12 = len(d12_row_ids)
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    # E_BC 3 allowed pair inequalities: -(eL_s + eR_o) <= 0, -(eL_o + eR_s) <= 0, -(eL_o + eR_o) <= 0
    if use_ebc:
        ebc_r = [0, 0, 1, 1, 2, 2]
        ebc_c = [off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3]
        ebc_v = [-1.0, -1.0, -1.0, -1.0, -1.0, -1.0]
        A_ebc = csr_matrix((ebc_v, (ebc_r, ebc_c)), shape=(3, n_vars), dtype=float)
    else:
        A_ebc = csr_matrix((0, n_vars), dtype=float)

    # Tile rows (d in {5, 7}: q_final <= t; d == 6: q_final <= 0)
    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []
    b_tiles = np.zeros(n_tiles, dtype=float)
    for ti, (d, _, _) in enumerate(alive_tiles):
        b_tiles[ti] = float(d - 6)
        cnt = Counter()
        for pi in tile_p12[ti]: cnt[pi] += 1
        for si in tile_s10[ti]: cnt[off_phi + si] += 1
        for wi in tile_w8[ti]: cnt[off_om + wi] += 1
        if use_ebc:
            is_b7, is_c7, kL, kR = tile_bc_meta[ti]
            if kL: cnt[off_bc + (0 if is_b7 else 1)] += kL
            if kR: cnt[off_bc + (2 if is_c7 else 3)] += kR
        for col, val in cnt.items():
            t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6:
            t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)

    A_full = vstack([A_tiles, A_c15, A_d12, A_ebc], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12), np.zeros(A_ebc.shape[0])])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    print(
        f"\n  [{round_label}] Solving COMPLETE LP {A_full.shape} (tiles={n_tiles:,}, c15={n_c15:,}, d12={n_d12:,}, E_BC={use_ebc}, nnz={A_full.nnz:,})...",
        flush=True,
    )
    t_lp = time.perf_counter()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success, res.message
    t_val = float(res.x[off_t])
    vt = A_tiles.dot(res.x) - b_tiles
    vc = A_c15.dot(res.x)
    vd = A_d12.dot(res.x)
    ve = A_ebc.dot(res.x) if use_ebc else np.array([0.0])
    marg = -np.asarray(res.ineqlin.marginals)
    supp_t = np.where(marg[:n_tiles] > 1e-8)[0]
    supp_c = np.where(marg[n_tiles:n_tiles + n_c15] > 1e-8)[0]
    supp_d = np.where(marg[n_tiles + n_c15:n_tiles + n_c15 + n_d12] > 1e-8)[0]
    tight_c15_ids = sorted({c15_row_ids[i] for i in supp_c})
    tight_d12_ids = sorted({d12_row_ids[i] for i in supp_d})
    top_tiles = sorted(
        [(float(marg[i]), alive_tiles[i][0], list(alive_tiles[i][1]), list(alive_tiles[i][2])) for i in supp_t],
        reverse=True,
    )[:20]
    print(
        f"  >>> [{round_label}] t* = {t_val:+.8f} | viol=({vt.max():.1e}, {vc.max():.1e}, {vd.max():.1e}, {ve.max():.1e}) "
        f"| dual_supp=(tiles:{len(supp_t)}, c15:{len(tight_c15_ids)}, d12:{len(tight_d12_ids)}) [{time.perf_counter()-t_lp:.1f}s]",
        flush=True,
    )

    int_cert_summary = None
    if t_val < -1e-5:
        print(f"\n  *** STRICTLY NEGATIVE MARGIN t* = {t_val:+.8f} < 0!! ROUNDING TO EXACT ARBITRARY-PRECISION Z!! ***", flush=True)
        # Re-solve with a tiny slack margin on conservation (wait: just ceil/round directly at SCALE = 10^7 and push slacks!)
        # Actually even cleaner: shift psi/phi/om/bc upward by +ceil(eps) if needed:
        #   - Raising psi/phi/om/bc makes crown15/diamond12/E_BC sums LARGER (>= 0 guaranteed!)
        #   - Wait: raising psi/phi/om/bc also raises tile q_final(u), so we want a TINY scale error!
        #   - Better: at SCALE = 10_000_000, rounding up EVERY variable `math.ceil(SCALE * x[j])`
        #     shifts EVERY crown15 sum by at most +3 (>= 0 since exact LP sum >= -1e-11*SCALE ≈ 0, add +1 per var -> >= 0!),
        #     and shifts EVERY tile q_final(u) by at most +21 <= 3*7! Wait: for d == 6 tiles, we need q_final(u) <= 0!
        #     So for d == 6 tiles, we re-solve with `b_d6 = -margin_d6` or test if `d==6` ALSO has strictly negative charge
        #     except T_6! Let's check exact max q_final on d==6 first!
        x = res.x
        q_d57 = [ (6 - alive_tiles[i][0]) + sum(x[pi] for pi in tile_p12[i]) + sum(x[off_phi + si] for si in tile_s10[i]) + sum(x[off_om + wi] for wi in tile_w8[i])
                  + ( (tile_bc_meta[i][2] * x[off_bc + (0 if tile_bc_meta[i][0] else 1)] + tile_bc_meta[i][3] * x[off_bc + (2 if tile_bc_meta[i][1] else 3)]) if use_ebc else 0.0 )
                  for i in range(n_tiles) if alive_tiles[i][0] != 6 ]
        q_d6 = [ (6 - 6) + sum(x[pi] for pi in tile_p12[i]) + sum(x[off_phi + si] for si in tile_s10[i]) + sum(x[off_om + wi] for wi in tile_w8[i])
                 + ( (tile_bc_meta[i][2] * x[off_bc + 1] + tile_bc_meta[i][3] * x[off_bc + 3]) if use_ebc else 0.0 )
                 for i in range(n_tiles) if alive_tiles[i][0] == 6 ]
        print(f"      LP max q(d in {{5,7}}) = {max(q_d57):+.8f} | LP max q(d==6) = {max(q_d6):+.8f}", flush=True)
        # Re-solve with slight interior margin on conservation (+eps_c) and on d==6 non-T6 tiles?
        # Wait: on T_6 (all 6s), sum of 6 identical corners + 6 identical spokes + 6 identical wings = 6*(psi_T6 + phi_T6 + om_T6),
        # while T_6 crown15 is 3*psi_T6 >= 0 and T_6 diamond12 is 2*phi_T6 + 2*om_T6 >= 0 -> so on T_6, psi_T6 = phi_T6 = om_T6 = 0 EXACTLY!
        # Let's check if pinning psi(T_6)=phi(T_6)=om(T_6)=0 and putting a +1e-6 margin on all OTHER crown15/diamond12/E_BC rows gives exact Z!
        c12_T6 = v567.canon_p12(v567.corner12(6, (6,)*6, (6,)*6, 0))
        s10_T6 = v567.canon_s10(v567.spoke10(6, (6,)*6, (6,)*6, 0))
        w8_T6  = v567.canon_w8(v567.wing8(6, (6,)*6, (6,)*6, 0))
        pi_T6 = psi_id[c12_T6]; si_T6 = phi_id[s10_T6]; wi_T6 = om_id[w8_T6]
        print(f"      T_6 vars in LP: psi={x[pi_T6]:+.3e}, phi={x[off_phi+si_T6]:+.3e}, om={x[off_om+wi_T6]:+.3e}", flush=True)

        # Solve interior-safe LP for exact integer rounding:
        #  - pin T_6 vars to 0.0
        #  - all non-T6 crown15 sums >= +1e-5 (b = -1e-5)
        #  - all non-T6 diamond12 sums >= +1e-5 (b = -1e-5)
        #  - all 3 E_BC sums >= +1e-5
        #  - all non-T6 d==6 tiles have q_final <= -1e-5! (ONLY the single pure T_6 tile has q_final == 0!)
        eps = 1e-5
        b_tiles_safe = b_tiles.copy()
        t6_tile_idx = None
        for ti, (d, w, s) in enumerate(alive_tiles):
            if d == 6 and w == (6,)*6 and s == (6,)*6:
                t6_tile_idx = ti
            elif d == 6:
                b_tiles_safe[ti] = -eps  # strict negative margin on ALL non-T6 d=6 tiles!
        b_c15_safe = np.full(n_c15, -eps, dtype=float)
        for ri, cols3 in enumerate(c15_row_cols):
            if cols3 == (pi_T6, pi_T6, pi_T6):
                b_c15_safe[ri] = 0.0
        b_d12_safe = np.full(n_d12, -eps, dtype=float)
        for ri, cols4 in enumerate(d12_row_cols):
            if cols4 == (si_T6, si_T6, wi_T6, wi_T6):
                b_d12_safe[ri] = 0.0
        b_ebc_safe = np.full(A_ebc.shape[0], -eps, dtype=float)
        b_safe = np.concatenate([b_tiles_safe, b_c15_safe, b_d12_safe, b_ebc_safe])
        bounds_safe = list(bounds)
        bounds_safe[pi_T6] = (0.0, 0.0)
        bounds_safe[off_phi + si_T6] = (0.0, 0.0)
        bounds_safe[off_om + wi_T6] = (0.0, 0.0)

        print(f"      Re-solving interior-safe LP (eps={eps}, T_6 pinned to 0) for EXACT Z rounding...", flush=True)
        res_s = linprog(c_obj, A_ub=A_full, b_ub=b_safe, bounds=bounds_safe, method="highs-ipm")
        if res_s.success and float(res_s.x[off_t]) < -1e-5:
            xs = res_s.x
            SCALE = 10_000_000
            psi_Z = [0 if j == pi_T6 else int(round(xs[j] * SCALE)) for j in range(n_psi)]
            phi_Z = [0 if j == si_T6 else int(round(xs[off_phi + j] * SCALE)) for j in range(n_phi)]
            om_Z  = [0 if j == wi_T6 else int(round(xs[off_om + j] * SCALE)) for j in range(n_om)]
            bc_Z  = [int(round(xs[off_bc + j] * SCALE)) for j in range(4)] if use_ebc else [0, 0, 0, 0]

            # PURE PYTHON `int` ZERO-FLOAT VERIFICATION!!
            min_c15_Z = min(psi_Z[a] + psi_Z[b] + psi_Z[c] for a, b, c in c15_row_cols)
            min_d12_Z = min(phi_Z[s1] + phi_Z[s2] + om_Z[w1] + om_Z[w2] for s1, s2, w1, w2 in d12_row_cols)
            min_ebc_Z = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3]) if use_ebc else 0
            max_q57_Z = None
            max_q6_nonT6_Z = None
            q_T6_Z = None
            for ti, (d, _, _) in enumerate(alive_tiles):
                q = SCALE * (6 - d) + sum(psi_Z[p] for p in tile_p12[ti]) + sum(phi_Z[s] for s in tile_s10[ti]) + sum(om_Z[w] for w in tile_w8[ti])
                if use_ebc:
                    is_b7, is_c7, kL, kR = tile_bc_meta[ti]
                    q += kL * (bc_Z[0] if is_b7 else bc_Z[1]) + kR * (bc_Z[2] if is_c7 else bc_Z[3])
                if d != 6:
                    if max_q57_Z is None or q > max_q57_Z: max_q57_Z = q
                elif ti == t6_tile_idx:
                    q_T6_Z = q
                else:
                    if max_q6_nonT6_Z is None or q > max_q6_nonT6_Z: max_q6_nonT6_Z = q

            all_ok = (min_c15_Z >= 0 and min_d12_Z >= 0 and min_ebc_Z >= 0
                      and max_q57_Z < 0 and (max_q6_nonT6_Z is None or max_q6_nonT6_Z <= 0) and q_T6_Z == 0)
            print(
                f"  >>> EXACT Z VERIFICATION (SCALE={SCALE:,}): {'PASS!!' if all_ok else 'FAIL'}\n"
                f"      min_crown15_Z = {min_c15_Z} (>= 0)\n"
                f"      min_diam12_Z  = {min_d12_Z} (>= 0)\n"
                f"      min_ebc_Z     = {min_ebc_Z} (>= 0)\n"
                f"      max_q57_Z     = {max_q57_Z} (< 0 !!)\n"
                f"      max_q6_nonT6  = {max_q6_nonT6_Z} (<= 0 !!)\n"
                f"      q_T6_Z        = {q_T6_Z} (== 0 !!)",
                flush=True,
            )
            int_cert_summary = {
                "pass_exact_Z": all_ok,
                "scale": SCALE,
                "safe_lp_t_star": float(res_s.x[off_t]),
                "min_crown15_Z": min_c15_Z,
                "min_diam12_Z": min_d12_Z,
                "min_ebc_Z": min_ebc_Z,
                "max_q57_Z": max_q57_Z,
                "max_q6_nonT6_Z": max_q6_nonT6_Z,
                "q_T6_Z": q_T6_Z,
                "bc_Z": bc_Z,
            }
            if all_ok:
                cert_path = Path(__file__).parent / "r13_567_exact_int_certificate.npz"
                np.savez_compressed(
                    cert_path,
                    scale=np.int64(SCALE),
                    p_keys=np.array(psi_keys, dtype=np.int16),
                    psi=np.array(psi_Z, dtype=np.int64),
                    s_keys=np.array(phi_keys, dtype=np.int16),
                    phi=np.array(phi_Z, dtype=np.int64),
                    w_keys=np.array(om_keys, dtype=np.int16),
                    om=np.array(om_Z, dtype=np.int64),
                    bc=np.array(bc_Z, dtype=np.int64),
                )
                print(f"  *** SAVED EXACT Z CERTIFICATE TO {cert_path} ***", flush=True)
        else:
            print(f"      Interior-safe LP did not stay strictly negative (success={res_s.success}, t*={res_s.x[off_t] if res_s.success else None})", flush=True)

    return {
        "round": round_label,
        "use_ebc": use_ebc,
        "t_star": t_val,
        "n_tiles": n_tiles,
        "n_c15": n_c15,
        "n_d12": n_d12,
        "supp_tiles": len(supp_t),
        "tight_c15_count": len(tight_c15_ids),
        "tight_d12_count": len(tight_d12_ids),
        "tight_c15_ids": tight_c15_ids,
        "tight_d12_ids": tight_d12_ids,
        "top_tiles": top_tiles,
        "exact_Z_cert": int_cert_summary,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main():
    t_all = time.perf_counter()
    print("=== Probe 8B: COMPLETE, ZERO-OMISSION, ZERO-WHEEL-LIFTING r <= 13 CLOSURE ON {5, 6, 7} ===", flush=True)
    rmax = 13

    # 1. Build alive 2-balls at r <= 13
    bank_path, _ = p1b.build_combined_matcher_bank(rmax)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    if bank_path.exists(): bank_path.unlink()
    word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}
    raw_tiles = []
    for idx, (d, w) in enumerate(words_567):
        cl = word_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs); raw_tiles.append((d, w, s))
    alive_tiles = p6.wheel_ac_prune(raw_tiles)
    print(f"Loaded {len(alive_tiles):,} Wheel-AC alive {{5,6,7}} 2-balls at r<={rmax} [{time.perf_counter()-t_all:.1f}s]", flush=True)

    # 2. Enumerate COMPLETE crown15 & diamond12 directly from alive_tiles (ZERO omission!)
    c15_list, d12_list, _, _, _ = enumerate_complete_crown15_and_diamond12(alive_tiles)

    # 3. Export strictly r <= 13 keys and sweep clean zero-preload C++ servers!
    cfg_keys_path, key_info = export_strict_r13_cfg_keys(rmax)
    d12_topo, d12_cfg_dead, d12_proc = start_and_sweep_clean_diamond12(d12_list, cfg_keys_path, rmax)
    c15_topo, c15_cfg_dead, c15_proc = start_and_sweep_clean_crown15(c15_list, cfg_keys_path, rmax)

    dead_d12_ids = d12_topo | d12_cfg_dead
    dead_c15_ids = c15_topo | c15_cfg_dead
    history = []

    try:
        # Round 0: COMPLETE LP WITH E_BC (`t57_5`, r=13, m=12 Pure-D)!
        r0 = solve_complete_lp_and_maybe_certify_int(
            alive_tiles, c15_list, d12_list, dead_c15_ids, dead_d12_ids,
            use_ebc=True, round_label="R0_COMPLETE_R13_WITH_EBC",
        )
        history.append({k: v for k, v in r0.items() if k not in ("tight_c15_ids", "tight_d12_ids")})

        # Round 1: If t* > -1e-5, run 6-thread C++ AUDIT 13 5 + cross-sweep on Farkas dual support!
        if r0["t_star"] > -1e-5:
            tc = r0["tight_c15_ids"]
            td = r0["tight_d12_ids"]
            print(f"\n--- Round 1 Benders: Auditing {len(tc)} tight crown15 + {len(td)} tight diamond12 at r<=13 (off=5)! ---", flush=True)
            if td:
                batch_out = SCRATCH / "clean_r13_benders_d12_cfgs.txt"
                if batch_out.exists(): batch_out.unlink()
                d12_proc.stdin.write(f"AUDIT 13 5 {batch_out} {len(td)} " + " ".join(str(x) for x in td) + "\n")
                d12_proc.stdin.flush()
                res_d = d12_proc.stdout.readline().strip()
                k_d = d12_proc.stdout.readline().strip()
                new_dk = [int(x) for x in k_d.split()[2:]]
                dead_d12_ids.update(new_dk)
                print(f"  [Clean Diamond12 AUDIT 13 5] {res_d} (+{len(new_dk)} killed)", flush=True)
            if tc:
                c15_proc.stdin.write(f"AUDIT 13 5 {len(tc)} " + " ".join(str(x) for x in tc) + "\n")
                c15_proc.stdin.flush()
                res_c = c15_proc.stdout.readline().strip()
                k_c = c15_proc.stdout.readline().strip()
                new_ck = [int(x) for x in k_c.split()[2:]]
                dead_c15_ids.update(new_ck)
                print(f"  [Clean Crown15 AUDIT 13 5]   {res_c} (+{len(new_ck)} killed)", flush=True)

            # Cross-sweep mined configs
            mined = [p for p in (SCRATCH / "clean_r13_benders_d12_cfgs.txt", SCRATCH / f"clean_c15_r{rmax}_mined_cfgs.txt") if p.exists() and p.stat().st_size > 0]
            if mined:
                for mf in mined:
                    d12_proc.stdin.write(f"LOAD_KEYS {mf}\n"); d12_proc.stdin.flush(); _ = d12_proc.stdout.readline()
                    c15_proc.stdin.write(f"LOAD_KEYS {mf}\n"); c15_proc.stdin.flush(); _ = c15_proc.stdout.readline()
                d12_proc.stdin.write(f"SWEEP_BANK_KEYS {rmax} 9\n"); d12_proc.stdin.flush()
                rs_d = d12_proc.stdout.readline().strip(); ks_d = d12_proc.stdout.readline().strip()
                dead_d12_ids.update(int(x) for x in ks_d.split()[2:])
                c15_proc.stdin.write(f"SWEEP_BANK_KEYS {rmax} 9\n"); c15_proc.stdin.flush()
                rs_c = c15_proc.stdout.readline().strip(); ks_c = c15_proc.stdout.readline().strip()
                dead_c15_ids.update(int(x) for x in ks_c.split()[2:])
                print(f"  [Cross-Sweep Mined r<=13] d12: {rs_d} | c15: {rs_c}", flush=True)

            r1 = solve_complete_lp_and_maybe_certify_int(
                alive_tiles, c15_list, d12_list, dead_c15_ids, dead_d12_ids,
                use_ebc=True, round_label="R1_COMPLETE_R13_AFTER_AUDIT13",
            )
            history.append({k: v for k, v in r1.items() if k not in ("tight_c15_ids", "tight_d12_ids")})
    finally:
        for pr in (d12_proc, c15_proc):
            try:
                pr.stdin.write("QUIT\n"); pr.stdin.flush(); pr.wait(timeout=5)
            except Exception:
                pr.kill()

    # Save dead lists for standalone zero-trust reproducibility!
    (Path(__file__).parent / "r13_567_dead_c15_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_c15_ids)) + "\n")
    (Path(__file__).parent / "r13_567_dead_d12_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_d12_ids)) + "\n")

    summary = {
        "probe": "Probe 8B: COMPLETE Zero-Omission Zero-Wheel-Lifting r <= 13 Closure on {5, 6, 7}",
        "elapsed_s": round(time.perf_counter() - t_all, 2),
        "key_info": key_info,
        "complete_c15_total": len(c15_list),
        "complete_d12_total": len(d12_list),
        "c15_topo_dead": len(c15_topo),
        "c15_cfg_dead": len(c15_cfg_dead),
        "c15_total_dead": len(dead_c15_ids),
        "d12_topo_dead": len(d12_topo),
        "d12_cfg_dead": len(d12_cfg_dead),
        "d12_total_dead": len(dead_d12_ids),
        "rounds": history,
    }
    out = Path(__file__).parent / "probe8b_rmax13_complete_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 8B DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
