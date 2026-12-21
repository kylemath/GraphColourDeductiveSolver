#!/usr/bin/env python3
"""
probe8d_rmax13_pured_only_closure.py

THE ULTIMATE PURE-D TEST ON {5, 6, 7} AT r_max <= 13 (ZERO C-REDUCERS, ZERO WHEEL-LIFTING!):
Probe 8C just shattered RSST's 30-year r_max = 14 ceiling on {5, 6, 7} using r <= 13 C+D configs
with t* = -0.00578254 and an EXACT arbitrary-precision Z certificate (max_q57_Z = -571,523 < 0)!

Now we ask the ultimate simplification question:
  DOES **100% PURE-D ONLY AT r <= 13** (ZERO C-reducers, ZERO wheel-lifting, ZERO r=14!)
  ALREADY CLOSE THE ENTIRE {5, 6, 7} DEGREE UNIVERSE WITH E_BC + E_TINF?!
  (Beating BOTH RSST 1997 r<=14 C+D AND Steinberger 2010 / Paper 3 r<=14 Pure-D!)
"""
from __future__ import annotations

import itertools
import json
import sys
import tempfile
import time
from collections import Counter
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
HERE = Path(__file__).resolve().parent
SCRATCH = Path("/Users/fulkanjou/.gemini/antigravity/brain/743c01e0-9d7a-4e0b-9bb2-9f210e596907/scratch")

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(HERE)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8b_rmax13_complete_closure as p8b  # noqa: E402
import probe8c_rmax13_ebc_etinf_closure as p8c  # noqa: E402
import pure_tangle_kempe_exact as ptke  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def build_strict_pured_r13_banks(rmax: int = 13) -> Tuple[Path, Path, Dict[str, int]]:
    """
    Build STRICTLY PURE-D r <= rmax banks (ZERO C-reducers!):
      - matcher_path: b2_emb_matcher format (wave2_D + unified_pured_r14_bank_alldeg, r <= rmax)
      - cfg_keys_path: CFG format (above {5,6,7} m>=4 + phase11_complete_567_pured_bank r <= rmax)
    """
    blocks: List[str] = []
    seen_sigs: Set[str] = set()
    cfg_lines: List[str] = []
    counts = Counter()

    # 1. wave2_pool_r14_dc.txt -> STRICTLY kind == "D" ONLY!
    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    for meta, _ in pool:
        if meta["kind"] != "D":
            continue
        r_v = int(meta["ring"])
        if r_v > rmax:
            continue
        m_v = int(meta["m"])
        rot = meta["rot"]
        lines = []
        degs = []
        edges = set()
        for u_int, slots in enumerate(rot):
            du = len(slots)
            degs.append(du)
            toks = [str(du)]
            u_v = r_v + u_int
            for knd, val in slots:
                toks.append(str(knd)); toks.append(str(val))
                v_v = (r_v + val) if knd == 0 else val
                a, b = (u_v, v_v) if u_v < v_v else (v_v, u_v)
                edges.add((a, b))
            lines.append(" ".join(toks))
        sig = f"{r_v}:{m_v}:" + "|".join(lines)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cid = len(blocks)
            blocks.append(f"{cid} {r_v} {m_v}\n" + "\n".join(lines))
            counts["wave2_D"] += 1
            if max(degs) <= 7 and min(degs) >= 5 and m_v >= 4:
                e_sorted = sorted(edges)
                cfg_lines.append(
                    f"CFG {cid} r={r_v} m={m_v} S0=0 rounds=0 degs={''.join(map(str, degs))} "
                    f"edges={len(e_sorted)} " + " ".join(f"{a}:{b}" for a, b in e_sorted)
                )

    # 2. unified_pured_r14_bank_alldeg.txt (Pure-D ONLY, r <= rmax)
    bank_lines = (ROUTE3_ALL / "unified_pured_r14_bank_alldeg.txt").read_text(encoding="utf-8").splitlines()
    n_all = int(bank_lines[0].strip())
    pos = 1
    for _ in range(n_all):
        hdr = bank_lines[pos].split()
        r_v, m_v = int(hdr[1]), int(hdr[2])
        body = bank_lines[pos + 1: pos + 1 + m_v]
        pos += 1 + m_v
        if r_v > rmax:
            continue
        sig = f"{r_v}:{m_v}:" + "|".join(ln.strip() for ln in body)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cid = len(blocks)
            blocks.append(f"{cid} {r_v} {m_v}\n" + "\n".join(body))
            counts["unified_pureD"] += 1
            degs = []; edges = set()
            for u_int, bln in enumerate(body):
                toks = list(map(int, bln.split()))
                du = toks[0]; degs.append(du); u_v = r_v + u_int
                for k in range(du):
                    knd, val = toks[1 + 2 * k], toks[2 + 2 * k]
                    v_v = (r_v + val) if knd == 0 else val
                    a, b = (u_v, v_v) if u_v < v_v else (v_v, u_v)
                    edges.add((a, b))
            if max(degs) <= 7 and min(degs) >= 5 and m_v >= 4:
                e_sorted = sorted(edges)
                cfg_lines.append(
                    f"CFG {cid} r={r_v} m={m_v} S0=0 rounds=0 degs={''.join(map(str, degs))} "
                    f"edges={len(e_sorted)} " + " ".join(f"{a}:{b}" for a, b in e_sorted)
                )

    # 3. phase11_complete_567_pured_bank.txt (standalone dred_exact-verified Pure-D ONLY, r <= rmax!)
    p11_path = ROUTE3 / "phase11_complete_567_pured_bank.txt"
    for ln in p11_path.read_text().splitlines():
        if not ln.startswith("CFG "):
            continue
        toks = ln.split()
        r_v = int(toks[2].split("=")[1]); m_v = int(toks[3].split("=")[1])
        if r_v <= rmax and m_v >= 4:
            cfg_lines.append(ln)
            counts["phase11_pureD_r13"] += 1

    tf = tempfile.NamedTemporaryFile("w", suffix=f"_pured_rmax{rmax}.txt", delete=False)
    tf.write(f"{len(blocks)}\n" + "\n".join(blocks) + "\n")
    tf.close()
    cfg_path = SCRATCH / f"strict_pured_r{rmax}_cfg_keys.txt"
    cfg_path.write_text("\n".join(cfg_lines) + "\n")
    counts["matcher_total"] = len(blocks)
    counts["cfg_keys_lines"] = len(cfg_lines)
    print(f"Built STRICTLY PURE-D r<={rmax} banks (ZERO C-reducers!): {dict(counts)}", flush=True)
    return Path(tf.name), cfg_path, dict(counts)


def main():
    t0 = time.perf_counter()
    rmax = 13
    print("=== Probe 8D: STRICTLY PURE-D ONLY r <= 13 {5,6,7} CLOSURE (ZERO C-REDUCERS, ZERO WHEEL-LIFTING!) ===", flush=True)

    matcher_path, cfg_keys_path, bank_counts = build_strict_pured_r13_banks(rmax)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(matcher_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    matcher_path.unlink()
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
    print(f"STRICTLY PURE-D r<={rmax} Wheel-AC alive 2-balls: {len(alive_tiles):,} (raw={len(raw_tiles):,}) [{time.perf_counter()-t0:.1f}s]", flush=True)

    c15_list, d12_list, c12_set, s10_set, w8_set = p8b.enumerate_complete_crown15_and_diamond12(alive_tiles)
    d12_topo, d12_cfg_dead, d12_proc = p8b.start_and_sweep_clean_diamond12(d12_list, cfg_keys_path, rmax)
    c15_topo, c15_cfg_dead, c15_proc = p8b.start_and_sweep_clean_crown15(c15_list, cfg_keys_path, rmax)
    for pr in (d12_proc, c15_proc):
        try: pr.stdin.write("QUIT\n"); pr.stdin.flush(); pr.wait(timeout=5)
        except Exception: pr.kill()

    dead_d12_ids = d12_topo | d12_cfg_dead
    dead_c15_ids = c15_topo | c15_cfg_dead

    # Build LP (identical to Probe 8C: psi, phi, om, E_BC, E_TINF, t)
    psi_id: Dict[Tuple, int] = {}; phi_id: Dict[Tuple, int] = {}; om_id: Dict[Tuple, int] = {}
    psi_keys: List[Tuple] = []; phi_keys: List[Tuple] = []; om_keys: List[Tuple] = []
    tile_p12, tile_s10, tile_w8 = [], [], []
    tile_bc_meta = []; tile_tinf_meta = []
    for d, w, s in alive_tiles:
        p_l, s_l, w_l = [], [], []
        for i in range(d):
            pk = v567.canon_p12(v567.corner12(d, w, s, i))
            if pk not in psi_id: psi_id[pk] = len(psi_id); psi_keys.append(pk)
            p_l.append(psi_id[pk])
            sk = v567.canon_s10(v567.spoke10(d, w, s, i))
            if sk not in phi_id: phi_id[sk] = len(phi_id); phi_keys.append(sk)
            s_l.append(phi_id[sk])
            wk = v567.canon_w8(v567.wing8(d, w, s, i))
            if wk not in om_id: om_id[wk] = len(om_id); om_keys.append(wk)
            w_l.append(om_id[wk])
        tile_p12.append(p_l); tile_s10.append(s_l); tile_w8.append(w_l)
        kL_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kR_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        kL_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.E_TINF)
        kR_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.REV_E_TINF)
        c2 = p1b.canon_2ball(w, s)
        tile_bc_meta.append((d == 7 and c2 == p8c.B7_CANON, d == 7 and c2 == p8c.C7_CANON, kL_bc, kR_bc))
        tile_tinf_meta.append((d == 6 and c2 == p8c.U6A_CANON, d == 7 and c2 == p8c.U7_CANON, kL_ti, kR_ti))

    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi, off_om = n_psi, n_psi + n_phi
    off_bc = n_psi + n_phi + n_om
    off_ti = off_bc + 4
    off_t = off_ti + 4
    n_vars = off_t + 1

    c15_r, c15_c, c15_v = [], [], []
    c15_row_cols: List[Tuple[int, int, int]] = []
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        pks = [psi_id[v567.canon_p12((cr[0], cr[1], cr[2], cr[3], cr[4], cr[5], cr[6], cr[7], cr[10], cr[11], cr[12], cr[14]))] for cr in (r0, r1, r2)]
        ri = len(c15_row_cols); c15_row_cols.append((pks[0], pks[1], pks[2]))
        for col, val in Counter(pks).items(): c15_r.append(ri); c15_c.append(col); c15_v.append(-float(val))
    n_c15 = len(c15_row_cols)
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    d12_r, d12_c, d12_v = [], [], []
    d12_row_cols: List[Tuple[int, int, int, int]] = []
    for did, dc in enumerate(d12_list):
        if did in dead_d12_ids: continue
        u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv = dc
        su10 = (u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu)
        sv10 = (v_, u_, x_, p_, r, t0_, q, t1, fxv, fpv)
        wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
        wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
        if su10 not in s10_set or sv10 not in s10_set or wp8 not in w8_set or wx8 not in w8_set:
            for sym in (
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
                    su10, sv10, wp8, wx8 = su, sv, wp, wx; break
        c_s1 = phi_id[v567.canon_s10(su10)]; c_s2 = phi_id[v567.canon_s10(sv10)]
        c_w1 = om_id[v567.canon_w8(wp8)]; c_w2 = om_id[v567.canon_w8(wx8)]
        ri = len(d12_row_cols); d12_row_cols.append((c_s1, c_s2, c_w1, c_w2))
        for col, val in Counter((off_phi + c_s1, off_phi + c_s2, off_om + c_w1, off_om + c_w2)).items():
            d12_r.append(ri); d12_c.append(col); d12_v.append(-float(val))
    n_d12 = len(d12_row_cols)
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    pair_r = [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
    pair_c = [
        off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3,
        off_ti + 0, off_ti + 3, off_ti + 1, off_ti + 2, off_ti + 1, off_ti + 3,
    ]
    A_pairs = csr_matrix(([-1.0] * 12, (pair_r, pair_c)), shape=(6, n_vars), dtype=float)

    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []
    b_tiles = np.zeros(n_tiles, dtype=float)
    t6_tile_idx = None
    for ti, (d, w, s) in enumerate(alive_tiles):
        if d == 6 and w == (6,) * 6 and s == (6,) * 6: t6_tile_idx = ti
        b_tiles[ti] = float(d - 6)
        cnt = Counter()
        for pi in tile_p12[ti]: cnt[pi] += 1
        for si in tile_s10[ti]: cnt[off_phi + si] += 1
        for wi in tile_w8[ti]: cnt[off_om + wi] += 1
        is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
        if kL_bc: cnt[off_bc + (0 if is_b7 else 1)] += kL_bc
        if kR_bc: cnt[off_bc + (2 if is_c7 else 3)] += kR_bc
        is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
        if kL_ti: cnt[off_ti + (0 if is_u6a else 1)] += kL_ti
        if kR_ti: cnt[off_ti + (2 if is_u7 else 3)] += kR_ti
        for col, val in cnt.items(): t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6: t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)

    A_full = vstack([A_tiles, A_c15, A_d12, A_pairs], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12), np.zeros(6)])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    print(
        f"Solving STRICTLY PURE-D r<=13 LP {A_full.shape} (tiles={n_tiles:,}, c15={n_c15:,}, d12={n_d12:,}, nnz={A_full.nnz:,})...",
        flush=True,
    )
    t_lp = time.perf_counter()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success, res.message
    t_val = float(res.x[off_t])
    vt = A_tiles.dot(res.x) - b_tiles; vc = A_c15.dot(res.x); vd = A_d12.dot(res.x); vp = A_pairs.dot(res.x)
    marg = -np.asarray(res.ineqlin.marginals)
    supp_t = np.where(marg[:n_tiles] > 1e-8)[0]
    top_tiles = sorted([(float(marg[i]), alive_tiles[i][0], list(alive_tiles[i][1]), list(alive_tiles[i][2])) for i in supp_t], reverse=True)[:15]
    print(
        f"\n>>> [PROBE 8D: STRICTLY PURE-D r<=13 + E_BC + E_TINF] t* = {t_val:+.8f} "
        f"| viol=({vt.max():.1e}, {vc.max():.1e}, {vd.max():.1e}, {vp.max():.1e}) | supp_tiles={len(supp_t)} [{time.perf_counter()-t_lp:.1f}s]",
        flush=True,
    )

    exact_Z_cert = None
    if t_val < -1e-5:
        print(f"\n*** HISTORIC DOUBLE BREAKTHROUGH!! STRICTLY PURE-D r <= 13 CLOSES {{5,6,7}} WITH t* = {t_val:+.8f} < 0!! ***", flush=True)
        c12_T6 = v567.canon_p12(v567.corner12(6, (6,) * 6, (6,) * 6, 0))
        s10_T6 = v567.canon_s10(v567.spoke10(6, (6,) * 6, (6,) * 6, 0))
        w8_T6 = v567.canon_w8(v567.wing8(6, (6,) * 6, (6,) * 6, 0))
        pi_T6 = psi_id[c12_T6]; si_T6 = phi_id[s10_T6]; wi_T6 = om_id[w8_T6]

        for eps in (1e-5, 1e-6):
            b_tiles_safe = b_tiles.copy()
            for ti, (d, _, _) in enumerate(alive_tiles):
                if d == 6 and ti != t6_tile_idx: b_tiles_safe[ti] = -eps
            b_c15_safe = np.full(n_c15, -eps, dtype=float)
            for ri, cols3 in enumerate(c15_row_cols):
                if cols3 == (pi_T6, pi_T6, pi_T6): b_c15_safe[ri] = 0.0
            b_d12_safe = np.full(n_d12, -eps, dtype=float)
            for ri, cols4 in enumerate(d12_row_cols):
                if cols4 == (si_T6, si_T6, wi_T6, wi_T6): b_d12_safe[ri] = 0.0
            b_safe = np.concatenate([b_tiles_safe, b_c15_safe, b_d12_safe, np.full(6, -eps)])
            bounds_safe = list(bounds)
            bounds_safe[pi_T6] = (0.0, 0.0); bounds_safe[off_phi + si_T6] = (0.0, 0.0); bounds_safe[off_om + wi_T6] = (0.0, 0.0)
            res_s = linprog(c_obj, A_ub=A_full, b_ub=b_safe, bounds=bounds_safe, method="highs-ipm")
            if not (res_s.success and float(res_s.x[off_t]) < -1e-5):
                continue
            xs = res_s.x
            SCALE = 100_000_000
            psi_Z = [0 if j == pi_T6 else int(round(xs[j] * SCALE)) for j in range(n_psi)]
            phi_Z = [0 if j == si_T6 else int(round(xs[off_phi + j] * SCALE)) for j in range(n_phi)]
            om_Z = [0 if j == wi_T6 else int(round(xs[off_om + j] * SCALE)) for j in range(n_om)]
            bc_Z = [int(round(xs[off_bc + j] * SCALE)) for j in range(4)]
            ti_Z = [int(round(xs[off_ti + j] * SCALE)) for j in range(4)]

            min_c15_Z = min(psi_Z[a] + psi_Z[b] + psi_Z[c] for a, b, c in c15_row_cols)
            min_d12_Z = min(phi_Z[s1] + phi_Z[s2] + om_Z[w1] + om_Z[w2] for s1, s2, w1, w2 in d12_row_cols)
            min_ebc_Z = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3])
            min_etinf_Z = min(ti_Z[0] + ti_Z[3], ti_Z[1] + ti_Z[2], ti_Z[1] + ti_Z[3])
            max_q57_Z = None; max_q6_nonT6_Z = None; q_T6_Z = None
            for ti, (d, _, _) in enumerate(alive_tiles):
                q = SCALE * (6 - d) + sum(psi_Z[p] for p in tile_p12[ti]) + sum(phi_Z[s] for s in tile_s10[ti]) + sum(om_Z[w] for w in tile_w8[ti])
                is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
                q += kL_bc * (bc_Z[0] if is_b7 else bc_Z[1]) + kR_bc * (bc_Z[2] if is_c7 else bc_Z[3])
                is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
                q += kL_ti * (ti_Z[0] if is_u6a else ti_Z[1]) + kR_ti * (ti_Z[2] if is_u7 else ti_Z[3])
                if d != 6: max_q57_Z = q if max_q57_Z is None else max(max_q57_Z, q)
                elif ti == t6_tile_idx: q_T6_Z = q
                else: max_q6_nonT6_Z = q if max_q6_nonT6_Z is None else max(max_q6_nonT6_Z, q)
            all_ok = (min_c15_Z >= 0 and min_d12_Z >= 0 and min_ebc_Z >= 0 and min_etinf_Z >= 0
                      and max_q57_Z < 0 and (max_q6_nonT6_Z is None or max_q6_nonT6_Z <= 0) and q_T6_Z == 0)
            print(
                f"  >>> PURE-D EXACT Z VERIFICATION (eps={eps}, SCALE={SCALE:,}): {'PASS!!' if all_ok else 'FAIL'}\n"
                f"      min_c15={min_c15_Z}, min_d12={min_d12_Z}, min_ebc={min_ebc_Z}, min_etinf={min_etinf_Z}\n"
                f"      max_q57={max_q57_Z} (<0!), max_q6_nonT6={max_q6_nonT6_Z} (<=0!), q_T6={q_T6_Z} (==0!)",
                flush=True,
            )
            exact_Z_cert = {
                "pass_exact_Z": all_ok, "eps": eps, "scale": SCALE, "safe_lp_t_star": float(res_s.x[off_t]),
                "min_crown15_Z": min_c15_Z, "min_diam12_Z": min_d12_Z,
                "min_ebc_Z": min_ebc_Z, "min_etinf_Z": min_etinf_Z,
                "max_q57_Z": max_q57_Z, "max_q6_nonT6_Z": max_q6_nonT6_Z, "q_T6_Z": q_T6_Z,
                "bc_Z": bc_Z, "tinf_Z": ti_Z,
            }
            if all_ok:
                (HERE / "r13_pured_567_dead_c15_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_c15_ids)) + "\n")
                (HERE / "r13_pured_567_dead_d12_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_d12_ids)) + "\n")
                np.savez_compressed(
                    HERE / "r13_pured_567_exact_int_certificate.npz",
                    scale=np.int64(SCALE),
                    p_keys=np.array(psi_keys, dtype=np.int16), psi=np.array(psi_Z, dtype=np.int64),
                    s_keys=np.array(phi_keys, dtype=np.int16), phi=np.array(phi_Z, dtype=np.int64),
                    w_keys=np.array(om_keys, dtype=np.int16), om=np.array(om_Z, dtype=np.int64),
                    bc=np.array(bc_Z, dtype=np.int64), tinf=np.array(ti_Z, dtype=np.int64),
                )
                break

    summary = {
        "probe": "Probe 8D: STRICTLY PURE-D ONLY r <= 13 {5,6,7} Closure (ZERO C-reducers, ZERO wheel-lifting!)",
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "bank_counts": bank_counts,
        "n_tiles": n_tiles, "complete_c15": len(c15_list), "complete_d12": len(d12_list),
        "dead_c15": len(dead_c15_ids), "dead_d12": len(dead_d12_ids),
        "t_star": t_val, "supp_tiles": len(supp_t), "top_tiles": top_tiles,
        "exact_Z_cert": exact_Z_cert,
    }
    out = HERE / "probe8d_rmax13_pured_only_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 8D DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
