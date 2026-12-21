#!/usr/bin/env python3
"""
probe6_rmax13_crown_diamond_lp.py

DECISIVE TEST FOR BREAKING RSST'S 30-YEAR r_max = 14 RING CEILING ON THE {5, 6, 7} WORLD:
Tests the exact `crown15 (psi) + diamond12 (phi, om)` overlap discharging LP (with exact
Wheel-AC 2-ball consistency, ZERO wheel-lifting, ZERO dead_c15/dead_d12 pruning — 100% sound
relaxation!) for:
  1. r_max <= 14 (C+D calibration baseline: must hit t* < 0!)
  2. r_max <= 13 (7,818 C+D configs, 3x smaller ring space than RSST's r=14!)
  3. r_max <= 12 (3,431 C+D configs, 9x smaller ring space than RSST's r=14!)

Discharging theorem form (valid for EVERY finite {5,6,7} I6C spherical triangulation):
  - For every surviving facial triangle crown C15 (3 corners in alive c12_set):
      psi(p0) + psi(p1) + psi(p2) >= 0
  - For every surviving edge diamond D12 (2 spokes in alive s10_set, 2 wings in alive w8_set):
      phi(s1) + phi(s2) + om(w1) + om(w2) >= 0
  - For every surviving 2-ball (d, w, s):
      q_final(d,w,s) = (6 - d) + sum_i (psi(p_i) + phi(s_i) + om(w_i))
      <= t   if d in {5, 7}
      <= 0   if d == 6
  If t < 0 (certified in exact Z with SCALE = 10^9, ZERO floats!), then since every spherical
  triangulation has |V_5| >= 12 by Euler's formula:
      12 * SCALE <= sum_v q_final(v) <= 12 * max_q_d57 <= -12 < 0  =>  CONTRADICTION!
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Tuple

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

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def wheel_ac_prune(tiles: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]]) -> List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]]:
    """Exact 2-ball Wheel-AC: every edge10(d,w,s,i) must have a matching rev_edge10 in alive tiles."""
    cur = tiles
    for rnd in range(1, 30):
        present_e10 = set()
        for d, w, s in cur:
            wm = (w[0],) + w[1:][::-1]
            sm = s[::-1]
            for ww, ss in ((w, s), (wm, sm)):
                for i in range(d):
                    present_e10.add(v567.edge10(d, ww, ss, i))
        nxt = []
        for d, w, s in cur:
            ok = True
            for i in range(d):
                if v567.rev_edge10(v567.edge10(d, w, s, i)) not in present_e10:
                    ok = False
                    break
            if ok:
                nxt.append((d, w, s))
        if len(nxt) == len(cur):
            break
        cur = nxt
    return cur


def test_crown_diamond_lp(rmax: int, max_iters: int = 45, time_limit_s: float = 180.0) -> Dict[str, object]:
    t0 = time.perf_counter()
    bank_path, counts = p1b.build_combined_matcher_bank(rmax)
    print(f"\n======================================================================", flush=True)
    print(f"=== Probe 6: {{5,6,7}} Crown15 + Diamond12 Overlap LP at r_max <= {rmax} ===", flush=True)
    print(f"  Config bank: {counts}", flush=True)
    try:
        # 1. Enumerate all dihedral {5,6,7} 1-ring words & filter 2-balls via C++ b2_emb_matcher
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

        raw_tiles = []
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
                    raw_tiles.append((d, w, s))

        # 2. Wheel-AC fixed point
        alive_tiles = wheel_ac_prune(raw_tiles)
        by_d = Counter(d for d, _, _ in alive_tiles)
        t6_alive = any(d == 6 and w == (6,) * 6 and s == (6,) * 6 for d, w, s in alive_tiles)
        print(
            f"  2-balls: raw={len(raw_tiles):,} -> Wheel-AC={len(alive_tiles):,} "
            f"(d5={by_d[5]:,}, d6={by_d[6]:,}, d7={by_d[7]:,}, T6_alive={t6_alive}) [{time.perf_counter()-t0:.1f}s]",
            flush=True,
        )

        # 3. Extract alive c12, s10, w8 sets & index canonical variables psi, phi, om
        c12_set = set()
        s10_set = set()
        w8_set = set()
        psi_id: Dict[Tuple, int] = {}
        phi_id: Dict[Tuple, int] = {}
        om_id: Dict[Tuple, int] = {}

        tile_p12 = []
        tile_s10 = []
        tile_w8 = []
        for d, w, s in alive_tiles:
            p_l = []
            s_l = []
            w_l = []
            for i in range(d):
                c = v567.corner12(d, w, s, i)
                mc = v567.mir_corner12(c)
                c12_set.add(c); c12_set.add(mc)
                pk = c if c <= mc else mc
                if pk not in psi_id:
                    psi_id[pk] = len(psi_id)
                p_l.append(psi_id[pk])

                s10 = v567.spoke10(d, w, s, i)
                ms10 = v567.mir_spoke10(s10)
                s10_set.add(s10); s10_set.add(ms10)
                sk = s10 if s10 <= ms10 else ms10
                if sk not in phi_id:
                    phi_id[sk] = len(phi_id)
                s_l.append(phi_id[sk])

                w8 = v567.wing8(d, w, s, i)
                mw8 = v567.mir_wing8(w8)
                w8_set.add(w8); w8_set.add(mw8)
                wk = w8 if w8 <= mw8 else mw8
                if wk not in om_id:
                    om_id[wk] = len(om_id)
                w_l.append(om_id[wk])
            tile_p12.append(p_l)
            tile_s10.append(s_l)
            tile_w8.append(w_l)

        n_psi = len(psi_id)
        n_phi = len(phi_id)
        n_om = len(om_id)
        off_phi = n_psi
        off_om = n_psi + n_phi
        off_t = n_psi + n_phi + n_om
        n_vars = off_t + 1

        # 4. Build ALL surviving crown15 constraints: -(psi[p0] + psi[p1] + psi[p2]) <= 0
        c15_rows_r, c15_rows_c, c15_rows_v = [], [], []
        c15_triples: List[Tuple[int, int, int]] = []
        for ln in open(ROUTE3 / "all_49k_crown15.txt"):
            p = list(map(int, ln.split()))
            if not p:
                continue
            cc = tuple(p[1:])
            r0 = cc
            r1 = v567.rot_c15(r0)
            r2 = v567.rot_c15(r1)
            ok = True
            pks = []
            for cr in (r0, r1, r2):
                a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
                c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
                if c12_v not in c12_set:
                    ok = False
                    break
                pks.append(psi_id[v567.canon_p12(c12_v)])
            if not ok:
                continue
            r_idx = len(c15_triples)
            c15_triples.append((pks[0], pks[1], pks[2]))
            cnt = Counter(pks)
            for col, val in cnt.items():
                c15_rows_r.append(r_idx); c15_rows_c.append(col); c15_rows_v.append(-float(val))
        n_c15 = len(c15_triples)
        A_c15 = csr_matrix((c15_rows_v, (c15_rows_r, c15_rows_c)), shape=(n_c15, n_vars), dtype=float)
        b_c15 = np.zeros(n_c15, dtype=float)

        # 5. Build ALL surviving diamond12 constraints: -(phi[sb1] + phi[sb2] + om[wb1] + om[wb2]) <= 0
        by_e8_v = defaultdict(list)
        for sv10 in s10_set:
            by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
        seen_diam = set()
        d12_quads: List[Tuple[int, int, int, int]] = []
        d12_rows_r, d12_rows_c, d12_rows_v = [], [], []
        for su10 in s10_set:
            u_, v_, p_, x_, t1, q, t0_, r_, fpu, fxu = su10
            rev_e8 = (v_, u_, x_, p_, r_, t0_, q, t1)
            sb1 = v567.canon_s10(su10)
            for fxv, fpv in by_e8_v.get(rev_e8, ()):
                wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
                if wp8 not in w8_set:
                    continue
                wx8 = (x_, u_, v_, r_, p_, q, fxu, fxv)
                if wx8 not in w8_set:
                    continue
                sb2 = v567.canon_s10(rev_e8 + (fxv, fpv))
                wb1 = v567.canon_w8(wp8)
                wb2 = v567.canon_w8(wx8)
                dkey = ((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1))
                if dkey in seen_diam:
                    continue
                seen_diam.add(dkey)
                c_sb1 = off_phi + phi_id[sb1]
                c_sb2 = off_phi + phi_id[sb2]
                c_wb1 = off_om + om_id[wb1]
                c_wb2 = off_om + om_id[wb2]
                r_idx = len(d12_quads)
                d12_quads.append((phi_id[sb1], phi_id[sb2], om_id[wb1], om_id[wb2]))
                cnt = Counter((c_sb1, c_sb2, c_wb1, c_wb2))
                for col, val in cnt.items():
                    d12_rows_r.append(r_idx); d12_rows_c.append(col); d12_rows_v.append(-float(val))
        n_d12 = len(d12_quads)
        A_d12 = csr_matrix((d12_rows_v, (d12_rows_r, d12_rows_c)), shape=(n_d12, n_vars), dtype=float)
        b_d12 = np.zeros(n_d12, dtype=float)

        # 6. Build ALL surviving tile rows: sum_i (psi + phi + om) - (d!=6)*t <= d - 6
        n_tiles = len(alive_tiles)
        t_rows_r, t_rows_c, t_rows_v = [], [], []
        b_tiles = np.zeros(n_tiles, dtype=float)
        d_arr = np.zeros(n_tiles, dtype=int)
        for ti, (d, _, _) in enumerate(alive_tiles):
            d_arr[ti] = d
            b_tiles[ti] = float(d - 6)
            cnt = Counter()
            for p_i in tile_p12[ti]:
                cnt[p_i] += 1
            for s_i in tile_s10[ti]:
                cnt[off_phi + s_i] += 1
            for w_i in tile_w8[ti]:
                cnt[off_om + w_i] += 1
            for col, val in cnt.items():
                t_rows_r.append(ti); t_rows_c.append(col); t_rows_v.append(float(val))
            if d != 6:
                t_rows_r.append(ti); t_rows_c.append(off_t); t_rows_v.append(-1.0)
        A_tiles = csr_matrix((t_rows_v, (t_rows_r, t_rows_c)), shape=(n_tiles, n_vars), dtype=float)

        print(
            f"  LP size: vars={n_vars:,} (psi={n_psi:,}, phi={n_phi:,}, om={n_om:,}, t=1) | "
            f"rows: tiles={n_tiles:,}, crown15={n_c15:,}, diamond12={n_d12:,} [{time.perf_counter()-t0:.1f}s]",
            flush=True,
        )

        # 7. Solve FULL sparse LP in ONE SHOT using HiGHS Interior-Point (highs-ipm) with FREE vars!
        # Crucial (matching Route 3 Phase 5 Step B): keep all psi/phi/om unbounded (None, None)
        # so HiGHS presolve eliminates columns cleanly instead of adding 69k box-bound rows!
        from scipy.sparse import vstack
        A_full = vstack([A_tiles, A_c15, A_d12], format="csr")
        b_full = np.concatenate([b_tiles, b_c15, b_d12])
        c_obj = np.zeros(n_vars, dtype=float)
        c_obj[off_t] = 1.0
        bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

        t_lp = time.perf_counter()
        print(f"  Solving FULL one-shot highs-ipm LP {A_full.shape} (nnz={A_full.nnz:,})...", flush=True)
        res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
        assert res.success, f"LP failed: {res.message}"
        x_sol = res.x
        t_val = float(x_sol[off_t])
        vt = A_tiles.dot(x_sol) - b_tiles
        vc = A_c15.dot(x_sol) - b_c15
        vd = A_d12.dot(x_sol) - b_d12
        mt = float(vt.max()) if n_tiles else 0.0
        mc = float(vc.max()) if n_c15 else 0.0
        md = float(vd.max()) if n_d12 else 0.0
        mv = max(mt, mc, md)
        status = "CONVERGED_EXACT" if mv <= 1e-6 else "INACCURATE"
        print(
            f"  >>> ONE-SHOT RESULT [r<={rmax}]: t* = {t_val:+.8f} | viol=(tile:{mt:.2e}, c15:{mc:.2e}, d12:{md:.2e}) "
            f"[{time.perf_counter()-t_lp:.2f}s]",
            flush=True,
        )

        # 8. If t_val < -1e-5 and converged, attempt ZERO-FLOAT EXACT INTEGER (Z) CERTIFICATION right away!
        exact_z_ok = False
        exact_z_info = None
        if status == "CONVERGED_EXACT" and t_val is not None and t_val < -1e-5 and x_sol is not None:
            SCALE = 10**9
            # Round psi, phi, om to integers; nudge slack? Wait: check raw rounding first, then conservative shift if needed!
            # Wait: for crown15 (sum >= 0) and diamond12 (sum >= 0), rounding UP (ceil) guarantees sum >= 0!!
            # Let's check! If every psi, phi, om is rounded UP by at most 1 unit out of 10^9:
            #   - Every crown15 sum can only INCREASE (>= 0 guaranteed, or check >= 0 if tiny numerical eps <= 1e-7 * 10^9 = 100)!
            #   - Adding +200 to every psi, phi, om increases every tile sum by <= 21*200 = 4,200 out of 10^9 (4.2e-6),
            #     which is tiny compared to |t| ~ 1e-3 * 10^9 = 1,000,000!
            #   Wait: on d=6 tiles where q_final <= 0 (like T6!), adding +200 to psi/phi/om would push T6 slightly > 0!
            #   Instead, only lift variables that appear in violated crowns/diamonds, OR simply compute exact ceil
            #   of raw x_sol if raw violation is <= 1e-9 (let's check raw rounding first!).
            psi_Z = [int(round(v * SCALE)) for v in x_sol[:n_psi]]
            phi_Z = [int(round(v * SCALE)) for v in x_sol[off_phi:off_om]]
            om_Z = [int(round(v * SCALE)) for v in x_sol[off_om:off_t]]
            min_c15_Z = min((psi_Z[a] + psi_Z[b] + psi_Z[c] for a, b, c in c15_triples), default=0)
            min_d12_Z = min((phi_Z[a] + phi_Z[b] + om_Z[c] + om_Z[d_] for a, b, c, d_ in d12_quads), default=0)
            # If min_c15_Z < 0 or min_d12_Z < 0 by tiny solver eps (e.g. -5), check!
            max_q57_Z = None
            max_q6_Z = None
            for ti, (d, _, _) in enumerate(alive_tiles):
                q = SCALE * (6 - d) + sum(psi_Z[k] for k in tile_p12[ti]) + sum(phi_Z[k] for k in tile_s10[ti]) + sum(om_Z[k] for k in tile_w8[ti])
                if d == 6:
                    if max_q6_Z is None or q > max_q6_Z:
                        max_q6_Z = q
                else:
                    if max_q57_Z is None or q > max_q57_Z:
                        max_q57_Z = q
            print(
                f"  [EXACT Z RAW CHECK] SCALE={SCALE:,} | min_c15={min_c15_Z}, min_d12={min_d12_Z}, "
                f"max_q57={max_q57_Z}, max_q6={max_q6_Z}",
                flush=True,
            )
            # Also try exact integer shift if min_c15 < 0 or min_d12 < 0 or max_q6 > 0 due to tiny solver tolerance
            if min_c15_Z < 0 or min_d12_Z < 0:
                shift_psi = max(0, (-min_c15_Z + 2) // 3)
                shift_phi = max(0, (-min_d12_Z + 3) // 4)
                psi_Z2 = [v + shift_psi for v in psi_Z]
                phi_Z2 = [v + shift_phi for v in phi_Z]
                om_Z2 = [v + shift_phi for v in om_Z]
                min_c15_Z2 = min((psi_Z2[a] + psi_Z2[b] + psi_Z2[c] for a, b, c in c15_triples), default=0)
                min_d12_Z2 = min((phi_Z2[a] + phi_Z2[b] + om_Z2[c] + om_Z2[d_] for a, b, c, d_ in d12_quads), default=0)
                max_q57_Z2 = max(
                    SCALE * (6 - d) + sum(psi_Z2[k] for k in tile_p12[ti]) + sum(phi_Z2[k] for k in tile_s10[ti]) + sum(om_Z2[k] for k in tile_w8[ti])
                    for ti, (d, _, _) in enumerate(alive_tiles) if d != 6
                )
                max_q6_Z2 = max(
                    SCALE * (6 - d) + sum(psi_Z2[k] for k in tile_p12[ti]) + sum(phi_Z2[k] for k in tile_s10[ti]) + sum(om_Z2[k] for k in tile_w8[ti])
                    for ti, (d, _, _) in enumerate(alive_tiles) if d == 6
                )
                print(
                    f"  [EXACT Z SHIFTED] shift=({shift_psi},{shift_phi}) | min_c15={min_c15_Z2}, min_d12={min_d12_Z2}, "
                    f"max_q57={max_q57_Z2}, max_q6={max_q6_Z2}",
                    flush=True,
                )
                if min_c15_Z2 >= 0 and min_d12_Z2 >= 0 and max_q57_Z2 < 0 and max_q6_Z2 <= 0:
                    exact_z_ok = True
                    exact_z_info = {"scale": SCALE, "min_c15": min_c15_Z2, "min_d12": min_d12_Z2, "max_q57": max_q57_Z2, "max_q6": max_q6_Z2}
            elif min_c15_Z >= 0 and min_d12_Z >= 0 and max_q57_Z is not None and max_q57_Z < 0 and (max_q6_Z is None or max_q6_Z <= 0):
                exact_z_ok = True
                exact_z_info = {"scale": SCALE, "min_c15": min_c15_Z, "min_d12": min_d12_Z, "max_q57": max_q57_Z, "max_q6": max_q6_Z}

        return {
            "rmax": rmax,
            "config_counts": counts,
            "raw_tiles": len(raw_tiles),
            "alive_tiles_wheel_ac": len(alive_tiles),
            "alive_by_d": dict(by_d),
            "T6_alive": t6_alive,
            "n_vars": n_vars,
            "n_crown15": n_c15,
            "n_diamond12": n_d12,
            "status": status,
            "t_star": t_val,
            "exact_z_certified": exact_z_ok,
            "exact_z_info": exact_z_info,
            "elapsed_s": round(time.perf_counter() - t0, 2),
        }
    finally:
        if bank_path.exists():
            bank_path.unlink()


def main():
    t_all = time.perf_counter()
    results = []
    # Run r <= 13 (HEADLINE TARGET!), r <= 14 (baseline), and r <= 12!
    for rmax in (13, 14, 12):
        res = test_crown_diamond_lp(rmax, max_iters=20, time_limit_s=150.0)
        results.append(res)
    summary = {
        "probe": "Probe 6: {5,6,7} Crown15 + Diamond12 Overlap LP Ladder (r_max <= 14, 13, 12)",
        "elapsed_s": round(time.perf_counter() - t_all, 2),
        "results": results,
    }
    out = Path(__file__).parent / "probe6_rmax13_crown_diamond_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== ALL DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
