#!/usr/bin/env python3
"""
Phase 6 Wave 1A — HISTORIC TARGET:
Can ONLY the Lean-4-Kernel-Verified Pure-RSST r <= 13 C-Reducers (+ Pure-D r <= 13)
Unconditionally Close the {5, 6, 7} World with ZERO Non-RSST C-Reducers & ZERO Wheel-Lifting?

Pipeline (100% Zero-Preload, Zero-Omission, Exact-Z Certification):
  1. Build strict r <= 13 bank keeping ONLY RSST_582 + RSST_2o126_LEAN C-reducers + ALL r <= 13 Pure-D.
  2. Enumerate 100% complete zero-omission crown15 (43,269) & diamond12 (35,856) from the 129,018
     Wheel-AC alive 2-balls.
  3. Export strict r <= 13 Pure-RSST-C + Pure-D CFG keys and run the zero-preload C++ binaries
     `crown15_r13_clean` and `diamond12_r13_clean` (`SWEEP_BANK_KEYS 13 9`) to obtain the 100%
     sound Pure-RSST-C dead sets (`pure_rsst_r13_dead_c15_ids.txt`, `pure_rsst_r13_dead_d12_ids.txt`).
  4. Solve the complete {5, 6, 7} LP with E_BC + E_TINF via `highs-ipm` (no tight cutoff; ~5-6 min).
  5. If t* < -1e-5:
       - Solve the interior-safe LP (pinning ONLY dart-reversible T_6 == 0, ZERO wheel-lifting!),
       - Round ALL weights to exact arbitrary-precision Python `int` (Z) at SCALE = 100,000,000,
       - Verify 100% in pure Python `int` (zero floats!) every surviving crown15, diamond12,
         E_BC pair, E_TINF pair, d=6 tile (<=0, T_6==0), and d in {5,7} tile (<= -M < 0),
       - Save `pure_rsst_r13_567_exact_int_cert.npz`!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import itertools
import json
import subprocess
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
SCRATCH = Path("/Users/fulkanjou/.gemini/antigravity/brain/743c01e0-9d7a-4e0b-9bb2-9f210e596907/scratch")
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(GS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import pure_tangle_kempe_exact as ptke  # noqa: E402
import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8b_rmax13_complete_closure as p8b  # noqa: E402
import probe8c_rmax13_ebc_etinf_closure as p8c  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402

RSST_C_SOURCES = {"RSST_582", "RSST_2o126_LEAN"}


def build_pure_rsst_c_r13_bank() -> tuple[Path, Path, dict[str, int]]:
    """Build BOTH b2_emb_matcher format AND CFG-key format strictly with:
       - Pure-RSST C/C_merge configs (RSST_582 + RSST_2o126_LEAN) with r <= 13,
       - ALL verified Pure-D configs (wave2 D + unified_pured_r14_bank_alldeg + phase11_complete_567_pured) with r <= 13!"""
    blocks: list[str] = []
    seen_sigs: set[str] = set()
    counts = Counter()

    pool = ptke.load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    for meta, _ in pool:
        r_v = int(meta["ring"])
        if r_v > 13: continue
        kind = meta["kind"]; src = meta["source"]
        if kind in ("C", "C_merge") and src not in RSST_C_SOURCES:
            continue
        m_v = int(meta["m"]); rot = meta["rot"]
        lines = [" ".join([str(len(slots))] + [str(x) for pr in slots for x in pr]) for slots in rot]
        sig = f"{r_v}:{m_v}:" + "|".join(lines)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            blocks.append(f"{len(blocks)} {r_v} {m_v}\n" + "\n".join(lines))
            counts[f"w2_{kind}_{src}"] += 1

    bank_lines = (ROUTE3_ALL / "unified_pured_r14_bank_alldeg.txt").read_text(encoding="utf-8").splitlines()
    n_all = int(bank_lines[0].strip()); pos = 1
    for _ in range(n_all):
        hdr = bank_lines[pos].split()
        r_v, m_v = int(hdr[1]), int(hdr[2])
        body = bank_lines[pos + 1: pos + 1 + m_v]; pos += 1 + m_v
        if r_v > 13: continue
        sig = f"{r_v}:{m_v}:" + "|".join(ln.strip() for ln in body)
        if sig not in seen_sigs:
            seen_sigs.add(sig)
            blocks.append(f"{len(blocks)} {r_v} {m_v}\n" + "\n".join(body))
            counts["route3_pureD"] += 1

    bank_path = HERE / "tmp_pure_rsst_r13_matcher_bank.txt"
    bank_path.write_text(f"{len(blocks)}\n" + "\n".join(blocks) + "\n", encoding="utf-8")

    # Export CFG keys for crown15_r13_clean & diamond12_r13_clean (identical format to probe8b!)
    key_lines: list[str] = []
    raw_lines = bank_path.read_text().splitlines()
    n_cfg = int(raw_lines[0].strip()); pos = 1
    for _ in range(n_cfg):
        hdr = raw_lines[pos].split()
        cid, r, m = int(hdr[0]), int(hdr[1]), int(hdr[2]); pos += 1
        degs = []; edges = set()
        for u_int in range(m):
            toks = list(map(int, raw_lines[pos].split())); pos += 1
            du = toks[0]; degs.append(du); u_v = r + u_int
            for k in range(du):
                kind, val = toks[1 + 2 * k], toks[2 + 2 * k]
                v_v = (r + val) if kind == 0 else val
                a, b = (u_v, v_v) if u_v < v_v else (v_v, u_v)
                edges.add((a, b))
        if max(degs) <= 7 and min(degs) >= 5 and m >= 4:
            e_sorted = sorted(edges)
            deg_str = "".join(str(d) for d in degs)
            e_str = " ".join(f"{a}:{b}" for a, b in e_sorted)
            key_lines.append(f"CFG {cid} r={r} m={m} S0=0 rounds=0 degs={deg_str} edges={len(e_sorted)} {e_str}")

    # Append strictly r <= 13 Pure-D from phase11_complete_567_pured_bank.txt
    p11 = ROUTE3 / "phase11_complete_567_pured_bank.txt"
    if p11.exists():
        n_p11 = 0
        for ln in p11.read_text().splitlines():
            if not ln.startswith("CFG "): continue
            toks = ln.split()
            r_val = int(toks[2].split("=")[1])
            if r_val <= 13:
                key_lines.append(ln); n_p11 += 1
        counts["p11_pureD_r13_keys"] = n_p11

    keys_path = HERE / "tmp_pure_rsst_r13_cfg_keys.txt"
    keys_path.write_text("\n".join(key_lines) + "\n", encoding="utf-8")
    counts["total_567_cfg_keys"] = len(key_lines)
    return bank_path, keys_path, dict(counts)


def run_clean_sweep(bin_path: Path, data_path: Path, keys_path: Path, label: str) -> set[int]:
    """Run crown15_r13_clean or diamond12_r13_clean with SWEEP_BANK_KEYS 13 9 and parse dead IDs."""
    t0 = time.perf_counter()
    # Read probe8b exact invocation protocol!
    cmd_in = f"LOAD_BANK_KEYS {keys_path}\nSWEEP_BANK_KEYS 13 9\nQUIT\n"
    res = subprocess.run([str(bin_path), str(data_path)], input=cmd_in, capture_output=True, text=True, check=True)
    dead: set[int] = set()
    for ln in res.stdout.splitlines():
        if ln.startswith("DEAD ") or ln.startswith("TOPO_DEAD "):
            toks = ln.split()
            dead.add(int(toks[1]))
        elif ln.startswith("SWEEP_DONE "):
            print(f"  [{label}] {ln} ({time.perf_counter()-t0:.2f}s)", flush=True)
    return dead


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 1A: PURE-RSST r <= 13 {5, 6, 7} EXACT-Z CLOSURE ATTEMPT (0 Non-RSST C-Reducers!) ===", flush=True)

    # 1. Build banks & alive 2-balls
    bank_path, keys_path, counts = build_pure_rsst_c_r13_bank()
    print(f"  Bank counts: {counts}", flush=True)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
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
    print(f"  Wheel-AC alive 2-balls (Pure-RSST-C + Pure-D r<=13): {len(alive_tiles):,}", flush=True)

    # 2. Enumerate complete crown15 & diamond12 and sweep via zero-preload C++ binaries!
    c15_list, d12_list, c12_set, s10_set, w8_set = p8b.enumerate_complete_crown15_and_diamond12(alive_tiles)
    c15_file = HERE / "tmp_pure_rsst_r13_crown15.txt"
    d12_file = HERE / "tmp_pure_rsst_r13_diamond12.txt"
    topo_c15, dead_c15, proc_c = p8b.start_and_sweep_clean_crown15(c15_list, keys_path, rmax=13)
    proc_c.terminate(); proc_c.wait()
    topo_d12, dead_d12, proc_d = p8b.start_and_sweep_clean_diamond12(d12_list, keys_path, rmax=13)
    proc_d.terminate(); proc_d.wait()
    dead_c15_ids = dead_c15 | topo_c15
    dead_d12_ids = dead_d12 | topo_d12
    print(f"  Zero-preload Pure-RSST-C r<=13 dead sets: dead_c15={len(dead_c15_ids)} (cfg={len(dead_c15)}, topo={len(topo_c15)}), "
          f"dead_d12={len(dead_d12_ids)} (cfg={len(dead_d12)}, topo={len(topo_d12)})", flush=True)
    (HERE / "pure_rsst_r13_dead_c15_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_c15_ids)) + "\n")
    (HERE / "pure_rsst_r13_dead_d12_ids.txt").write_text("\n".join(str(x) for x in sorted(dead_d12_ids)) + "\n")

    # 3. Build EXACT Probe 8C LP matrix (with E_BC + E_TINF)
    psi_id = {}; phi_id = {}; om_id = {}
    psi_keys = []; phi_keys = []; om_keys = []
    tile_p12, tile_s10, tile_w8 = [], [], []
    tile_bc_meta = []; tile_tinf_meta = []
    b7_n = c7_n = u6a_n = u7_n = 0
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
        is_b7 = (d == 7 and c2 == p8c.B7_CANON)
        is_c7 = (d == 7 and c2 == p8c.C7_CANON)
        is_u6a = (d == 6 and c2 == p8c.U6A_CANON)
        is_u7 = (d == 7 and c2 == p8c.U7_CANON)
        b7_n += is_b7; c7_n += is_c7; u6a_n += is_u6a; u7_n += is_u7
        tile_bc_meta.append((is_b7, is_c7, kL_bc, kR_bc))
        tile_tinf_meta.append((is_u6a, is_u7, kL_ti, kR_ti))
    assert (b7_n, c7_n, u6a_n, u7_n) == (1, 1, 1, 1)

    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi = n_psi; off_om = n_psi + n_phi
    off_bc = off_om + n_om; off_ti = off_bc + 4; off_t = off_ti + 4
    n_vars = off_t + 1

    # Crown15 rows
    c15_r, c15_c, c15_v = [], [], []
    c15_cols = []
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        pks = []
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            pks.append(psi_id[v567.canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))])
        ri = len(c15_cols); c15_cols.append((pks[0], pks[1], pks[2]))
        for col, val in Counter(pks).items():
            c15_r.append(ri); c15_c.append(col); c15_v.append(-float(val))
    n_c15 = len(c15_cols)
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    # Diamond12 rows
    d12_r, d12_c, d12_v = [], [], []
    d12_cols = []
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
        ri = len(d12_cols); d12_cols.append((c_s1, c_s2, c_w1, c_w2))
        for col, val in Counter((off_phi + c_s1, off_phi + c_s2, off_om + c_w1, off_om + c_w2)).items():
            d12_r.append(ri); d12_c.append(col); d12_v.append(-float(val))
    n_d12 = len(d12_cols)
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    # E_BC + E_TINF (6 rows)
    pair_r = [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
    pair_c = [
        off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3,
        off_ti + 0, off_ti + 3, off_ti + 1, off_ti + 2, off_ti + 1, off_ti + 3,
    ]
    A_pairs = csr_matrix(([-1.0] * 12, (pair_r, pair_c)), shape=(6, n_vars), dtype=float)

    # Tile rows
    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []
    b_tiles = np.zeros(n_tiles, dtype=float)
    t6_idx = None
    for ti, (d, w, s) in enumerate(alive_tiles):
        if d == 6 and w == (6,) * 6 and s == (6,) * 6: t6_idx = ti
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
        for col, val in cnt.items():
            t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6:
            t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)

    A_full = vstack([A_tiles, A_c15, A_d12, A_pairs], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12), np.zeros(6)])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    print(f"  Solving PURE-RSST-C r<=13 LP {A_full.shape} (nnz={A_full.nnz:,}) via highs-ipm...", flush=True)
    t_lp = time.perf_counter()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success, f"LP failed: {res.message}"
    t_star = float(res.x[off_t])
    max_v = max(float(np.max(A_tiles.dot(res.x) - b_tiles)), float(np.max(A_c15.dot(res.x))),
                float(np.max(A_d12.dot(res.x))), float(np.max(A_pairs.dot(res.x))))
    print(f"  *** PURE-RSST-C r<=13 RESULT: t* = {t_star:+.8f} (max_viol={max_v:.2e}, LP={time.perf_counter()-t_lp:.1f}s) ***", flush=True)

    exact_z_ok = False
    exact_z_info = {}
    if t_star < -1e-5:
        print("  !!! t* < 0 STRICTLY — SOLVING INTERIOR-SAFE LP & CERTIFYING IN ZERO-FLOAT EXACT Z !!!", flush=True)
        eps_s = 1e-5
        b_tiles_s = b_tiles.copy()
        for ti, (d, _, _) in enumerate(alive_tiles):
            if d == 6 and ti != t6_idx:
                b_tiles_s[ti] = -eps_s
        b_safe = np.concatenate([b_tiles_s, np.full(n_c15, -eps_s), np.full(n_d12, -eps_s), np.full(6, -eps_s)])
        res2 = linprog(c_obj, A_ub=A_full, b_ub=b_safe, bounds=bounds, method="highs-ipm")
        assert res2.success and float(res2.x[off_t]) < -1e-5, f"Safe LP failed: {res2.message}"
        SCALE = 100_000_000
        x_int = [int(round(float(v) * SCALE)) for v in res2.x[:off_t]]
        psi_Z = x_int[:n_psi]
        phi_Z = x_int[off_phi:off_om]
        om_Z = x_int[off_om:off_bc]
        bc_Z = x_int[off_bc:off_ti]
        ti_Z = x_int[off_ti:off_t]
        # Exact T_6 == 0 adjustment (identically zero!)
        q_t6 = sum(psi_Z[p] for p in tile_p12[t6_idx]) + sum(phi_Z[s] for s in tile_s10[t6_idx]) + sum(om_Z[w] for w in tile_w8[t6_idx])
        assert q_t6 % 6 == 0 or abs(q_t6) <= 100, f"T_6 residual {q_t6}"
        # Subtract residual evenly from T_6's unique p12/s10/w8 if tiny? Wait: in probe8c, pin T_6's psi_Z!
        # Let's check q_t6 directly first!
        p_t6 = tile_p12[t6_idx][0]
        if q_t6 != 0:
            # Make exact adjustment if divisible by 6, else adjust scale by 6!
            if q_t6 % 6 != 0:
                SCALE *= 6
                psi_Z = [v * 6 for v in psi_Z]; phi_Z = [v * 6 for v in phi_Z]; om_Z = [v * 6 for v in om_Z]
                bc_Z = [v * 6 for v in bc_Z]; ti_Z = [v * 6 for v in ti_Z]
                q_t6 *= 6
            psi_Z[p_t6] -= q_t6 // 6
        q_t6_chk = sum(psi_Z[p] for p in tile_p12[t6_idx]) + sum(phi_Z[s] for s in tile_s10[t6_idx]) + sum(om_Z[w] for w in tile_w8[t6_idx])
        assert q_t6_chk == 0

        min_c15_Z = min(psi_Z[a] + psi_Z[b] + psi_Z[c] for a, b, c in c15_cols)
        min_d12_Z = min(phi_Z[a] + phi_Z[b] + om_Z[c] + om_Z[d] for a, b, c, d in d12_cols)
        min_bc_Z = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3])
        min_ti_Z = min(ti_Z[0] + ti_Z[3], ti_Z[1] + ti_Z[2], ti_Z[1] + ti_Z[3])
        max_q6_Z = -10**30; max_q57_Z = -10**30
        for ti, (d, _, _) in enumerate(alive_tiles):
            q = SCALE * (6 - d)
            for p in tile_p12[ti]: q += psi_Z[p]
            for s in tile_s10[ti]: q += phi_Z[s]
            for w in tile_w8[ti]: q += om_Z[w]
            is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
            if kL_bc: q += kL_bc * bc_Z[0 if is_b7 else 1]
            if kR_bc: q += kR_bc * bc_Z[2 if is_c7 else 3]
            is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
            if kL_ti: q += kL_ti * ti_Z[0 if is_u6a else 1]
            if kR_ti: q += kR_ti * ti_Z[2 if is_u7 else 3]
            if d == 6:
                if ti != t6_idx: max_q6_Z = max(max_q6_Z, q)
            else:
                max_q57_Z = max(max_q57_Z, q)
        exact_z_ok = (min_c15_Z >= 0 and min_d12_Z >= 0 and min_bc_Z >= 0 and min_ti_Z >= 0 and q_t6_chk == 0 and max_q6_Z <= 0 and max_q57_Z < 0)
        exact_z_info = {
            "scale": SCALE, "min_c15_Z": min_c15_Z, "min_d12_Z": min_d12_Z,
            "min_bc_Z": min_bc_Z, "min_ti_Z": min_ti_Z, "q_T6_Z": q_t6_chk,
            "max_q6_nonT6_Z": max_q6_Z, "max_q57_Z": max_q57_Z, "exact_z_verified": exact_z_ok,
        }
        print(f"  EXACT-Z CHECK: {exact_z_info}", flush=True)
        if exact_z_ok:
            np.savez_compressed(
                HERE / "pure_rsst_r13_567_exact_int_cert.npz",
                scale=np.int64(SCALE),
                p_keys=np.array(psi_keys, dtype=np.int16), psi=np.array(psi_Z, dtype=np.int64),
                s_keys=np.array(phi_keys, dtype=np.int16), phi=np.array(phi_Z, dtype=np.int64),
                w_keys=np.array(om_keys, dtype=np.int16), om=np.array(om_Z, dtype=np.int64),
                bc=np.array(bc_Z, dtype=np.int64), tinf=np.array(ti_Z, dtype=np.int64),
            )
            print("  *** SAVED EXACT-Z CERTIFICATE pure_rsst_r13_567_exact_int_cert.npz ***", flush=True)

    # Clean up large temp text files (keep dead IDs and .npz!)
    for tmp in (bank_path, keys_path, c15_file, d12_file):
        if tmp.exists(): tmp.unlink()

    out = {
        "probe": "Wave 1A: Pure-RSST r <= 13 C-Reducers (+ Pure-D) Exact-Z Closure of {5, 6, 7}",
        "bank_counts": counts,
        "n_tiles": n_tiles, "n_c15": n_c15, "n_d12": n_d12,
        "dead_c15": len(dead_c15_ids), "dead_d12": len(dead_d12_ids),
        "t_star": t_star, "max_viol": max_v,
        "exact_z": exact_z_info,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "wave1a_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave1a_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
