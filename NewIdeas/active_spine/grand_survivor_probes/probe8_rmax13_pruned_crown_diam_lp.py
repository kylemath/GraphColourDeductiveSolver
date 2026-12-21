#!/usr/bin/env python3
"""
probe8_rmax13_pruned_crown_diam_lp.py

TARGET #1 (Y1) — SHATTERING RSST's 30-YEAR r_max = 14 RING CEILING ON {5, 6, 7}:
Probe 6 established that with COMPLETELY UNPRUNED crown15 + diamond12 and ZERO wheel-lifting:
  - r <= 14 C+D (14,700 configs): t* = 0.00000000
  - r <= 13 C+D ( 7,818 configs): t* = +0.00428054 (nearly 4x below Route 3 Pure-D r<=14 Phase 5!)
  - r <= 12 C+D ( 3,431 configs): t* = +0.02327201

Now we:
  1. Export ALL 7,818 verified r <= 13 C+D configs into exact `CFG` format (strictly r <= 13!).
  2. Run our 6-thread C++ sweepers (`diamond12_server` & `crown15_r13_sweeper` in scratch)
     with `SWEEP_BANK_KEYS 13 9` to prune EVERY crown15 face and EVERY diamond12 edge
     containing ANY verified r <= 13 C+D config!
  3. Solve the PRUNED `crown15 + diamond12` LP at `r <= 13` via one-shot `highs-ipm`.
  4. If `t* > 1e-6`, extract the EXACT dual Farkas support (tight crown15 & diamond12 IDs!),
     run 6-thread C++ `AUDIT 13 5` on those tight crowns & diamonds to mine brand-new r <= 13
     Pure-D reducers (and sweep them globally!), and re-solve for up to 2 Benders rounds!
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


def export_r13_cfg_keys(rmax: int = 13) -> Tuple[Path, int]:
    """
    Convert ALL verified r <= rmax C+D configs from `build_combined_matcher_bank(rmax)`
    into exact `CFG` format expected by `diamond12_server` / `crown15_r13_sweeper`!
    Format:
      CFG <id> r=<r> m=<m> S0=0 rounds=0 degs=<d0..d_{m-1}> edges=<ne> u:v ...
    where ring vertices are 0..r-1 and interior vertices are r..r+m-1, and edges are all
    non-ring edges (ring-interior and interior-interior) with a < b.
    """
    bank_path, counts = p1b.build_combined_matcher_bank(rmax)
    out_path = SCRATCH / f"r{rmax}_cd_cfg_keys.txt"
    lines = bank_path.read_text().splitlines()
    n_cfg = int(lines[0].strip())
    pos = 1
    out_lines = []
    n_567 = 0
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
        if max(degs) <= 7 and min(degs) >= 5 and m >= 4 and r <= rmax:
            n_567 += 1
            e_sorted = sorted(edges)
            deg_str = "".join(str(d) for d in degs)
            e_str = " ".join(f"{a}:{b}" for a, b in e_sorted)
            out_lines.append(f"CFG {cid} r={r} m={m} S0=0 rounds=0 degs={deg_str} edges={len(e_sorted)} {e_str}")
    if bank_path.exists():
        bank_path.unlink()
    out_path.write_text("\n".join(out_lines) + "\n")
    print(f"Exported {n_567:,} {{5,6,7}}-only r<={rmax} (m>=4) C+D configs to {out_path.name} (from {counts})", flush=True)
    return out_path, n_567


def sweep_diamond12(cfg_keys_path: Path, rmax: int = 13) -> Tuple[Set[int], subprocess.Popen]:
    proc = subprocess.Popen(
        [str(SCRATCH / "diamond12_server")],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, bufsize=1,
    )
    def send(s: str):
        proc.stdin.write(s + "\n"); proc.stdin.flush()
    def recv() -> str:
        return proc.stdout.readline().strip()

    send(f"INIT {ROUTE3 / 'all_41k_diamond12.txt'}")
    r1 = recv(); assert r1.startswith("OK_INIT"), r1
    send(f"LOAD_KEYS {cfg_keys_path}")
    r2 = recv(); assert r2.startswith("OK_KEYS"), r2
    send(f"SWEEP_BANK_KEYS {rmax} 9")
    r3 = recv(); assert r3.startswith("SWEEP_RES"), r3
    r4 = recv(); assert r4.startswith("KILLED"), r4
    toks = r4.split()
    killed = {int(x) for x in toks[2:]}
    print(f"  [Diamond12 Sweep r<={rmax}] {r1} | {r2} | {r3} (killed={len(killed):,})", flush=True)
    return killed, proc


def sweep_crown15(cfg_keys_path: Path, rmax: int = 13) -> Tuple[Set[int], subprocess.Popen]:
    proc = subprocess.Popen(
        [str(SCRATCH / "crown15_r13_sweeper")],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, bufsize=1,
    )
    def send(s: str):
        proc.stdin.write(s + "\n"); proc.stdin.flush()
    def recv() -> str:
        return proc.stdout.readline().strip()

    # crown15_server INIT takes (all_49k_crown15.txt, out_new_cfg_path)
    new_cfg_log = SCRATCH / f"c15_r{rmax}_mined_cfgs.txt"
    if new_cfg_log.exists():
        new_cfg_log.unlink()
    send(f"INIT {ROUTE3 / 'all_49k_crown15.txt'} {new_cfg_log}")
    r1 = recv(); assert r1.startswith("OK"), r1
    send(f"LOAD_KEYS {cfg_keys_path}")
    r2 = recv(); assert r2.startswith("OK_KEYS"), r2
    send(f"SWEEP_BANK_KEYS {rmax} 9")
    r3 = recv(); assert r3.startswith("SWEEP_RES"), r3
    r4 = recv(); assert r4.startswith("KILLED"), r4
    toks = r4.split()
    killed = {int(x) for x in toks[2:]}
    print(f"  [Crown15 Sweep r<={rmax}] {r1} | {r2} | {r3} (killed={len(killed):,})", flush=True)
    return killed, proc


def solve_pruned_lp(
    alive_tiles: List[Tuple[int, Tuple[int, ...], Tuple[int, ...]]],
    dead_c15_ids: Set[int],
    dead_d12_canon: Set[Tuple[int, ...]],
    d12_canon_to_id: Dict[Tuple[int, ...], int],
    round_label: str,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    c12_set = set(); s10_set = set(); w8_set = set()
    psi_id: Dict[Tuple, int] = {}; phi_id: Dict[Tuple, int] = {}; om_id: Dict[Tuple, int] = {}
    tile_p12, tile_s10, tile_w8 = [], [], []
    for d, w, s in alive_tiles:
        p_l, s_l, w_l = [], [], []
        for i in range(d):
            c = v567.corner12(d, w, s, i); mc = v567.mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            pk = c if c <= mc else mc
            if pk not in psi_id: psi_id[pk] = len(psi_id)
            p_l.append(psi_id[pk])

            s10 = v567.spoke10(d, w, s, i); ms10 = v567.mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sk = s10 if s10 <= ms10 else ms10
            if sk not in phi_id: phi_id[sk] = len(phi_id)
            s_l.append(phi_id[sk])

            w8 = v567.wing8(d, w, s, i); mw8 = v567.mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wk = w8 if w8 <= mw8 else mw8
            if wk not in om_id: om_id[wk] = len(om_id)
            w_l.append(om_id[wk])
        tile_p12.append(p_l); tile_s10.append(s_l); tile_w8.append(w_l)

    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi, off_om, off_t = n_psi, n_psi + n_phi, n_psi + n_phi + n_om
    n_vars = off_t + 1

    # Surviving crown15 (filtering dead_c15_ids!)
    c15_r, c15_c, c15_v = [], [], []
    c15_row_ids: List[int] = []
    for ln in open(ROUTE3 / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        cid = p[0]
        if cid in dead_c15_ids: continue
        cc = tuple(p[1:])
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        ok = True; pks = []
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
            if c12_v not in c12_set: ok = False; break
            pks.append(psi_id[v567.canon_p12(c12_v)])
        if not ok: continue
        r_idx = len(c15_row_ids)
        c15_row_ids.append(cid)
        for col, val in Counter(pks).items():
            c15_r.append(r_idx); c15_c.append(col); c15_v.append(-float(val))
    n_c15 = len(c15_row_ids)
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    # Surviving diamond12 (filtering dead_d12_canon!)
    by_e8_v = defaultdict(list)
    for sv10 in s10_set: by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    seen_diam = set()
    d12_r, d12_c, d12_v = [], [], []
    d12_row_ids: List[int] = []
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = v567.canon_s10(su10)
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            dc = v567.canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv))
            if dc in dead_d12_canon: continue
            sb2 = v567.canon_s10(rev_e8 + (fxv, fpv))
            wb1 = v567.canon_w8(wp8); wb2 = v567.canon_w8(wx8)
            dkey = ((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1))
            if dkey in seen_diam: continue
            seen_diam.add(dkey)
            r_idx = len(d12_row_ids)
            d12_row_ids.append(d12_canon_to_id.get(dc, -1))
            cols = (off_phi + phi_id[sb1], off_phi + phi_id[sb2], off_om + om_id[wb1], off_om + om_id[wb2])
            for col, val in Counter(cols).items():
                d12_r.append(r_idx); d12_c.append(col); d12_v.append(-float(val))
    n_d12 = len(d12_row_ids)
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    # Tile rows
    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []
    b_tiles = np.zeros(n_tiles, dtype=float)
    for ti, (d, _, _) in enumerate(alive_tiles):
        b_tiles[ti] = float(d - 6)
        cnt = Counter()
        for pi in tile_p12[ti]: cnt[pi] += 1
        for si in tile_s10[ti]: cnt[off_phi + si] += 1
        for wi in tile_w8[ti]: cnt[off_om + wi] += 1
        for col, val in cnt.items():
            t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6:
            t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)

    A_full = vstack([A_tiles, A_c15, A_d12], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12)])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    print(
        f"\n  [{round_label}] Solving pruned LP {A_full.shape} (tiles={n_tiles:,}, c15={n_c15:,}, d12={n_d12:,}, nnz={A_full.nnz:,})...",
        flush=True,
    )
    t_lp = time.perf_counter()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success, res.message
    t_val = float(res.x[off_t])
    vt = A_tiles.dot(res.x) - b_tiles
    vc = A_c15.dot(res.x)
    vd = A_d12.dot(res.x)
    marg = -np.asarray(res.ineqlin.marginals)
    supp_t = np.where(marg[:n_tiles] > 1e-8)[0]
    supp_c = np.where(marg[n_tiles:n_tiles + n_c15] > 1e-8)[0]
    supp_d = np.where(marg[n_tiles + n_c15:] > 1e-8)[0]
    tight_c15_ids = sorted({c15_row_ids[i] for i in supp_c if c15_row_ids[i] >= 0})
    tight_d12_ids = sorted({d12_row_ids[i] for i in supp_d if d12_row_ids[i] >= 0})
    top_tiles = sorted(
        [(float(marg[i]), alive_tiles[i][0], list(alive_tiles[i][1]), list(alive_tiles[i][2])) for i in supp_t],
        reverse=True,
    )[:25]
    print(
        f"  >>> [{round_label}] t* = {t_val:+.8f} | viol=({vt.max():.1e}, {vc.max():.1e}, {vd.max():.1e}) "
        f"| dual_supp=(tiles:{len(supp_t)}, c15:{len(tight_c15_ids)}, d12:{len(tight_d12_ids)}) [{time.perf_counter()-t_lp:.1f}s]",
        flush=True,
    )
    return {
        "round": round_label,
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
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main():
    t_all = time.perf_counter()
    print("=== Probe 8: Target #1 (Y1) — Pruned Crown15 + Diamond12 + Benders r <= 13 Closure ===", flush=True)
    rmax = 13

    # 1. Build alive 2-balls at r <= 13 (same 126,334 tiles as Probe 6)
    bank_path, counts = p1b.build_combined_matcher_bank(rmax)
    words_567 = []
    seen_w = set()
    for d in (5, 6, 7):
        for w in itertools.product((5, 6, 7), repeat=d):
            cw = p1b.canon_dihedral_word(w)
            if (d, cw) not in seen_w:
                seen_w.add((d, cw)); words_567.append((d, cw))
    words_567.sort()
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

    # Map diamond12 id <-> canonical tuple
    d12_id_to_canon: Dict[int, Tuple[int, ...]] = {}
    d12_canon_to_id: Dict[Tuple[int, ...], int] = {}
    for ln in open(ROUTE3 / "all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        dc = v567.canon_d12(tuple(p[1:]))
        d12_id_to_canon[p[0]] = dc
        d12_canon_to_id[dc] = p[0]

    # 2. Export r <= 13 C+D CFG keys and sweep BOTH diamond12 and crown15!
    cfg_keys_path, n_567 = export_r13_cfg_keys(rmax)
    dead_d12_ids, d12_proc = sweep_diamond12(cfg_keys_path, rmax)
    dead_c15_ids, c15_proc = sweep_crown15(cfg_keys_path, rmax)

    dead_d12_canon = {d12_id_to_canon[i] for i in dead_d12_ids if i in d12_id_to_canon}
    history = []

    try:
        # Round 0: Solve LP with swept kills!
        r0 = solve_pruned_lp(alive_tiles, dead_c15_ids, dead_d12_canon, d12_canon_to_id, "R0_SWEPT_R13")
        history.append({k: v for k, v in r0.items() if k not in ("tight_c15_ids", "tight_d12_ids")})

        # Round 1: If t* > 1e-6, run 6-thread C++ AUDIT 13 5 on ALL tight crown15 & diamond12 IDs!
        if r0["t_star"] > 1e-6:
            tc = r0["tight_c15_ids"]
            td = r0["tight_d12_ids"]
            print(f"\n--- Round 1 Benders: Auditing {len(tc)} tight crown15 + {len(td)} tight diamond12 at r<=13 (off=5)! ---", flush=True)
            if td:
                batch_out = SCRATCH / "r13_benders_d12_r1_cfgs.txt"
                d12_proc.stdin.write(f"AUDIT 13 5 {batch_out} {len(td)} " + " ".join(str(x) for x in td) + "\n")
                d12_proc.stdin.flush()
                res_d = d12_proc.stdout.readline().strip()
                k_d = d12_proc.stdout.readline().strip()
                new_dk = [int(x) for x in k_d.split()[2:]]
                dead_d12_ids.update(new_dk)
                dead_d12_canon.update(d12_id_to_canon[i] for i in new_dk if i in d12_id_to_canon)
                print(f"  [Diamond12 AUDIT 13 5] {res_d} (+{len(new_dk)} killed)", flush=True)
            if tc:
                c15_proc.stdin.write(f"AUDIT 13 5 {len(tc)} " + " ".join(str(x) for x in tc) + "\n")
                c15_proc.stdin.flush()
                res_c = c15_proc.stdout.readline().strip()
                k_c = c15_proc.stdout.readline().strip()
                new_ck = [int(x) for x in k_c.split()[2:]]
                dead_c15_ids.update(new_ck)
                print(f"  [Crown15 AUDIT 13 5]   {res_c} (+{len(new_ck)} killed)", flush=True)

            # Cross-sweep any newly mined r <= 13 Pure-D reducers across BOTH servers!
            mined_files = [p for p in (SCRATCH / "r13_benders_d12_r1_cfgs.txt", SCRATCH / f"c15_r{rmax}_mined_cfgs.txt") if p.exists() and p.stat().st_size > 0]
            if mined_files:
                for mf in mined_files:
                    d12_proc.stdin.write(f"LOAD_KEYS {mf}\n"); d12_proc.stdin.flush(); _ = d12_proc.stdout.readline()
                    c15_proc.stdin.write(f"LOAD_KEYS {mf}\n"); c15_proc.stdin.flush(); _ = c15_proc.stdout.readline()
                d12_proc.stdin.write(f"SWEEP_BANK_KEYS {rmax} 9\n"); d12_proc.stdin.flush()
                rs_d = d12_proc.stdout.readline().strip(); ks_d = d12_proc.stdout.readline().strip()
                add_dk = [int(x) for x in ks_d.split()[2:]]
                dead_d12_ids.update(add_dk)
                dead_d12_canon.update(d12_id_to_canon[i] for i in add_dk if i in d12_id_to_canon)
                c15_proc.stdin.write(f"SWEEP_BANK_KEYS {rmax} 9\n"); c15_proc.stdin.flush()
                rs_c = c15_proc.stdout.readline().strip(); ks_c = c15_proc.stdout.readline().strip()
                add_ck = [int(x) for x in ks_c.split()[2:]]
                dead_c15_ids.update(add_ck)
                print(f"  [Cross-Sweep Mined r<=13] d12: {rs_d} (+{len(add_dk)}) | c15: {rs_c} (+{len(add_ck)})", flush=True)

            if dead_d12_ids or dead_c15_ids:
                r1 = solve_pruned_lp(alive_tiles, dead_c15_ids, dead_d12_canon, d12_canon_to_id, "R1_AFTER_AUDIT13")
                history.append({k: v for k, v in r1.items() if k not in ("tight_c15_ids", "tight_d12_ids")})
    finally:
        for pr in (d12_proc, c15_proc):
            try:
                pr.stdin.write("QUIT\n"); pr.stdin.flush(); pr.wait(timeout=5)
            except Exception:
                pr.kill()

    summary = {
        "probe": "Probe 8: r_max <= 13 Pruned Crown15 + Diamond12 + Benders AUDIT 13 5",
        "elapsed_s": round(time.perf_counter() - t_all, 2),
        "r13_567_cfg_keys": n_567,
        "total_dead_c15": len(dead_c15_ids),
        "total_dead_d12": len(dead_d12_ids),
        "rounds": history,
    }
    out = Path(__file__).parent / "probe8_rmax13_pruned_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 8 DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
