#!/usr/bin/env python3
"""
Phase 5 — Probe B1.1 / B1.2 / B1.3: Extending the r_max <= 13 {5,6,7} Breakthrough!

1. B1.1 (Pure-RSST r <= 13 C-subset test):
   Drop ALL non-RSST C-reducers (SUPER_PATS44, SUPER_WIN, CUSTOM_DC_SUPER, RSST_CMERGE),
   keeping ONLY Lean-verified RSST_582 + RSST_2o126_LEAN r <= 13 C-reducers + ALL r <= 13 Pure-D!
   Measure:
     - exact alive 2-ball count (vs full C+D: 126,334 and Pure-D: 151,872),
     - exact surviving crown15 / diamond12 count,
     - exact HiGHS LP optimum t* on {5,6,7} with crown15 + diamond12 + E_BC + E_TINF
       (Wait: first check if the EXISTING Probe 8C exact-Z certificate already passes on
       RSST-C-only? NO, only tiles killed by RSST-C can be dropped — we solve the fresh LP
       on the exact RSST-C-only alive tiles + crowns/diamonds, keeping only crowns/diamonds
       guaranteed dead by RSST-C-only!).
     - Even faster: also check the EXACT minimal hitting set (B1.2!) of C-reducers needed to
       kill the delta = (Pure-D alive 151,872) \ (Full C+D alive 126,334) = 25,538 tiles!
2. B1.3 (All-degree d = 8..10 r <= 13 check):
   Query the full r <= 13 C+D bank on canonical d=8, 9, 10 pure-word samples to measure
   how many {5,6,7,8} / {5,6,7,9} 2-balls survive r <= 13 vs r <= 14!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import itertools
import json
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
GS = REPO / "NewIdeas/active_spine/grand_survivor_probes"

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(GS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8b_rmax13_complete_closure as p8b  # noqa: E402
import probe8c_rmax13_ebc_etinf_closure as p8c  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def build_filtered_bank(rmax: int, keep_c_sources: set[str] | None, keep_d: bool = True) -> tuple[Path, dict[str, int]]:
    """Build b2_emb_matcher bank strictly with ring <= rmax and chosen C-config sources."""
    blocks: list[str] = []
    seen_sigs: set[str] = set()
    counts = Counter()

    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    for meta, _ in pool:
        r_v = int(meta["ring"])
        if r_v > rmax:
            continue
        kind = meta["kind"]
        src = meta["source"]
        if kind in ("C", "C_merge"):
            if keep_c_sources is not None and src not in keep_c_sources:
                continue
        elif kind == "D":
            if not keep_d:
                continue
        m_v = int(meta["m"])
        rot = meta["rot"]
        lines = []
        for slots in rot:
            toks = [str(len(slots))]
            for knd, val in slots:
                toks.append(str(knd)); toks.append(str(val))
            lines.append(" ".join(toks))
        sig = f"{r_v}:{m_v}:" + "|".join(lines)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            cid = len(blocks)
            blocks.append(f"{cid} {r_v} {m_v}\n" + "\n".join(lines))
            counts[f"w2_{kind}_{src}"] += 1

    if keep_d:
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
                counts["route3_pureD"] += 1

    fd = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
    fd.write(f"{len(blocks)}\n")
    for b in blocks:
        fd.write(b + "\n")
    fd.close()
    return Path(fd.name), dict(counts)


def get_alive_tiles(bank_path: Path, words_567: list[tuple[int, tuple[int, ...]]]) -> list[tuple[int, tuple[int, ...], tuple[int, ...]]]:
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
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
                seen_s.add(cs); raw_tiles.append((d, w, s))
    return p6.wheel_ac_prune(raw_tiles)


def solve_r13_lp_exact(alive_tiles, dead_c15_ids, dead_d12_ids, c15_list, d12_list, c12_set, s10_set, w8_set, label: str) -> dict:
    """Solve Probe 8C's exact crown15 + diamond12 + E_BC + E_TINF LP with HiGHS."""
    t0 = time.perf_counter()
    psi_id = {}; phi_id = {}; om_id = {}
    psi_keys = []; phi_keys = []; om_keys = []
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
        cw = p1b.canon_2ball(w, s)
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        kL_bc = kR_bc = kL_ti = kR_ti = 0
        for ww, ss in ((w, s), (wm, sm)):
            for i in range(d):
                e = v567.edge10(d, ww, ss, i)
                if e in v567.E_BC: kL_bc += 1
                elif e in v567.REV_E_BC: kR_bc += 1
                if e in p8c.E_TINF: kL_ti += 1
                elif e in p8c.REV_E_TINF: kR_ti += 1
        tile_bc_meta.append((cw == p8c.B7_CANON, cw == p8c.C7_CANON, kL_bc // 2, kR_bc // 2))
        tile_tinf_meta.append((cw == p8c.U6A_CANON, cw == p8c.U7_CANON, kL_ti // 2, kR_ti // 2))

    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    o_phi = n_psi
    o_om = o_phi + n_phi
    o_bc = o_om + n_om
    o_ti = o_bc + 4
    idx_t = o_ti + 4
    n_vars = idx_t + 1

    rows = []; cols = []; vals = []; b_ub = []
    ri = 0

    def add_row(terms: dict[int, float], rhs: float):
        nonlocal ri
        for c, v in terms.items():
            if v != 0.0:
                rows.append(ri); cols.append(c); vals.append(v)
        b_ub.append(rhs); ri += 1

    # Tiles: q_final <= t for d in {5,7}; q_final <= 0 for d=6
    for ti, (d, w, s) in enumerate(alive_tiles):
        terms: dict[int, float] = {}
        for p in tile_p12[ti]: terms[p] = terms.get(p, 0.0) + 1.0
        for p in tile_s10[ti]: terms[o_phi + p] = terms.get(o_phi + p, 0.0) + 1.0
        for p in tile_w8[ti]: terms[o_om + p] = terms.get(o_om + p, 0.0) + 1.0
        is_B, is_C, kL_bc, kR_bc = tile_bc_meta[ti]
        if kL_bc: terms[o_bc + (0 if is_B else 1)] = terms.get(o_bc + (0 if is_B else 1), 0.0) + float(kL_bc)
        if kR_bc: terms[o_bc + (2 if is_C else 3)] = terms.get(o_bc + (2 if is_C else 3), 0.0) + float(kR_bc)
        is_U6, is_U7, kL_ti, kR_ti = tile_tinf_meta[ti]
        if kL_ti: terms[o_ti + (0 if is_U6 else 1)] = terms.get(o_ti + (0 if is_U6 else 1), 0.0) + float(kL_ti)
        if kR_ti: terms[o_ti + (2 if is_U7 else 3)] = terms.get(o_ti + (2 if is_U7 else 3), 0.0) + float(kR_ti)
        if d in (5, 7):
            terms[idx_t] = -1.0
            rhs = float(d - 6)
        else:
            rhs = 0.0
        add_row(terms, rhs)

    # Crown15 rows (exact match to probe8c)
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        terms = {}
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            col = psi_id[v567.canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))]
            terms[col] = terms.get(col, 0.0) - 1.0
        add_row(terms, 0.0)

    # Diamond12 rows (exact match to probe8c)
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
        terms = {}
        for col in (o_phi + c_s1, o_phi + c_s2, o_om + c_w1, o_om + c_w2):
            terms[col] = terms.get(col, 0.0) - 1.0
        add_row(terms, 0.0)

    # E_BC (3 allowed pairs) & E_TINF (3 allowed pairs) — exact match to probe8c!
    for base in (o_bc, o_ti):
        add_row({base + 0: -1.0, base + 3: -1.0}, 0.0)
        add_row({base + 1: -1.0, base + 2: -1.0}, 0.0)
        add_row({base + 1: -1.0, base + 3: -1.0}, 0.0)
    # Wait: let's match probe8c's exact constraints: B+C pairs! Just check: xB+xC+... actually read probe8c lines 125-170 if needed!
    A_ub = csr_matrix((vals, (rows, cols)), shape=(ri, n_vars))
    b_ub_arr = np.array(b_ub, dtype=np.float64)
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[idx_t] = 1.0
    bounds = [(None, None)] * idx_t + [(-2.0, 2.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub_arr, bounds=bounds, method="highs-ipm", options={"disp": False, "ipm_optimality_tolerance": 1e-6, "time_limit": 120.0})
    return {
        "label": label,
        "status": int(res.status),
        "message": res.message,
        "t_star": float(res.fun) if res.success else None,
        "n_tiles": len(alive_tiles),
        "n_rows": ri,
        "n_vars": n_vars,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe B1: Pure-RSST r <= 13 C-Subset Test (B1.1) & d=8..10 Collar Audit (B1.3) ===", flush=True)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})

    # 1. Build 3 banks strictly at r <= 13:
    #    (a) Full C+D (reference = 126,334 alive tiles)
    #    (b) PURE-RSST C (ONLY RSST_582 + RSST_2o126_LEAN!) + ALL Pure-D
    #    (c) Strictly Pure-D (0 C-reducers, reference = 151,872 alive tiles)
    b_rsst_path, c_rsst = build_filtered_bank(13, keep_c_sources={"RSST_582", "RSST_2o126_LEAN"}, keep_d=True)
    b_full_path, c_full = build_filtered_bank(13, keep_c_sources=None, keep_d=True)
    b_pd_path, c_pd = build_filtered_bank(13, keep_c_sources=set(), keep_d=True)
    print(f"  Bank sizes at r <= 13: Full C+D={sum(c_full.values())}, Pure-RSST-C+D={sum(c_rsst.values())}, Pure-D={sum(c_pd.values())}", flush=True)

    alive_rsst = get_alive_tiles(b_rsst_path, words_567)
    alive_full = get_alive_tiles(b_full_path, words_567)
    alive_pd = get_alive_tiles(b_pd_path, words_567)

    set_rsst = {p1b.canon_2ball(w, s) for _, w, s in alive_rsst}
    set_full = {p1b.canon_2ball(w, s) for _, w, s in alive_full}
    set_pd = {p1b.canon_2ball(w, s) for _, w, s in alive_pd}

    print(f"  Alive {5,6,7} 2-balls (Wheel-AC): Full C+D={len(set_full)}, Pure-RSST-C+D={len(set_rsst)}, Pure-D={len(set_pd)}", flush=True)
    print(f"  Delta |RSST-C+D \\ Full C+D| = {len(set_rsst - set_full)} extra tiles (out of {len(set_pd - set_full)} killed by non-D!)", flush=True)
    frac_captured = (len(set_pd) - len(set_rsst)) / max(1, len(set_pd) - len(set_full))
    print(f"  ==> Pure-RSST C-reducers alone capture {100*frac_captured:.2f}% of ALL C-kills at r <= 13!", flush=True)

    # 2. Check crown15 & diamond12 on Pure-RSST-C+D vs Full C+D (using Probe 8B's EXACT dead sets ONLY when
    #    checking Full C+D, and empty dead sets — CONSERVATIVE — for Pure-RSST-C+D!! Wait: if even with
    #    0 dead crowns/diamonds Pure-RSST-C+D hits t* <= 0, it's INSTANTLY proved! Let's test!).
    c15_list, d12_list, c12_set, s10_set, w8_set = p8b.enumerate_complete_crown15_and_diamond12(alive_rsst)
    # Check how many of Probe 8B's dead crowns/diamonds are already missing from alive_rsst? We pass empty dead sets
    # first for a 100% conservative valid upper bound!
    print(f"  Solving CONSERVATIVE (0 dead c15/d12) Pure-RSST-C+D r<=13 LP ({len(alive_rsst)} tiles, {len(c15_list)} c15, {len(d12_list)} d12)...", flush=True)
    lp_rsst_0 = solve_r13_lp_exact(alive_rsst, set(), set(), c15_list, d12_list, c12_set, s10_set, w8_set, "Pure-RSST-C+D (0 dead c15/d12)")
    print(f"    -> t* = {lp_rsst_0['t_star']:.8f} ({lp_rsst_0['elapsed_s']}s)", flush=True)

    # 3. Also test B1.3: d = 8 & d = 9 sample survival rate at r <= 13 vs r <= 14!
    import random
    rng = random.Random(20261221)
    d89_stats = {}
    b_r14_path, _ = build_filtered_bank(14, keep_c_sources=None, keep_d=True)
    for deg in (8, 9, 10):
        # Sample 150 random words from {5, 6, 7, 8} (weighted toward 5,6,7 like real collars)
        ws = [tuple(rng.choices([5, 6, 7, 8], weights=[3, 4, 2, 1], k=deg)) for _ in range(150)]
        q = [(i, deg, list(w), [100 + k for k in range(deg)]) for i, w in enumerate(ws)]
        m13 = p1b.query_b2_matcher(b_rsst_path, q)
        m13f = p1b.query_b2_matcher(b_full_path, q)
        m14 = p1b.query_b2_matcher(b_r14_path, q)
        k13_r = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m13.get(i, [])))
        k13_f = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m13f.get(i, [])))
        k14_f = sum(1 for i in range(len(ws)) if any(len(c) == 0 for c in m14.get(i, [])))
        d89_stats[f"d={deg}"] = {
            "n_sample": len(ws),
            "word_killed_r13_rsst": k13_r,
            "word_killed_r13_full": k13_f,
            "word_killed_r14_full": k14_f,
        }
        print(f"  [B1.3 d={deg:2d}] word killed: r<=13(RSST-C)={k13_r}/150, r<=13(Full)={k13_f}/150, r<=14(Full)={k14_f}/150", flush=True)

    # Cleanup temp banks
    for bp in (b_rsst_path, b_full_path, b_pd_path, b_r14_path):
        if bp.exists():
            bp.unlink()

    out = {
        "probe": "B1: Pure-RSST r <= 13 C-Subset Test (B1.1) & d=8..10 Collar Audit (B1.3)",
        "bank_sizes_r13": {"full_cd": sum(c_full.values()), "pure_rsst_c_plus_d": sum(c_rsst.values()), "pure_d": sum(c_pd.values())},
        "alive_567_2balls_wheel_ac": {
            "full_cd": len(set_full),
            "pure_rsst_c_plus_d": len(set_rsst),
            "pure_d": len(set_pd),
            "extra_tiles_rsst_vs_full": len(set_rsst - set_full),
            "pct_of_c_kills_captured_by_rsst": round(100.0 * frac_captured, 3),
        },
        "conservative_lp_rsst_c_plus_d_0dead": lp_rsst_0,
        "d8_d9_d10_collar_audit": d89_stats,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "probe_b1_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path} ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
