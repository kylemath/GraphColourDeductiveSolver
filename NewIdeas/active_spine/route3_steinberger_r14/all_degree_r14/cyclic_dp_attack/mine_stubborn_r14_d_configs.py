#!/usr/bin/env python3
"""
Direction D2: Targeted `r <= 14` (`max_m = 15`) D-Reducible Sub-Patch Mining & Bank-Saturation
Audit on the `1,468` Stubborn Open Words (`BEST_CKPT_pb2_unbnd_full_unbounded.npz`).

1. Evaluates `BEST_CKPT_pb2_unbnd_full_unbounded.npz` (`1,468` open words across `d = 5..9`)
   with `cpp_eval_words_per_shift` against `unified_pured_r14_bank_alldeg.txt` (`11,667` configs).
2. Pipes the top `250` stratified stubborn witness shells (`50` per degree across `d = 5..9`)
   into the native 8-thread C++17 exhaustive `B2Host` sub-disk Pure-D miner `mine_b2_pured_r14`
   (`max_m = 15`, `r <= 14`).
3. Independently cross-verifies every `FOUND` hit in Python with Lean-ported `pt.rot_full_ok`
   and `pt.kempe_fixpoint_2cone` / `kempe_fixpoint_3cone` (`pure_tangle_kempe_exact.py`).
"""
from __future__ import annotations

import collections
import json
import math
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[4]
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
MINER_BIN = REPO_ROOT / "NewIdeas" / "active_spine" / "front1_pured_zeroloop" / "r14_full_closure" / "mine_b2_pured_r14"

for p_str in (str(HERE), str(ROUTE2_DIR)):
    if p_str not in sys.path:
        sys.path.insert(0, p_str)

import pure_tangle_kempe_exact as pt  # noqa: E402
import solve_r14_compact_jt_lp as sjt  # noqa: E402


def audit_existing_bank(bank_path: Path) -> Dict[str, Any]:
    toks = bank_path.read_text().split()
    ptr = 0
    n_cfg = int(toks[ptr]); ptr += 1
    by_r: Dict[int, int] = collections.Counter()
    by_max_deg: Dict[int, int] = collections.Counter()
    n_min_int_deg_ge_2 = 0
    for _ in range(n_cfg):
        _cid = int(toks[ptr]); r = int(toks[ptr + 1]); m = int(toks[ptr + 2]); ptr += 3
        max_g = 0
        min_int_d = 99
        for _a in range(m):
            g = int(toks[ptr]); ptr += 1
            max_g = max(max_g, g)
            int_d = 0
            for _k in range(g):
                ir = int(toks[ptr]); _v = int(toks[ptr + 1]); ptr += 2
                if ir == 0:
                    int_d += 1
            min_int_d = min(min_int_d, int_d)
        if min_int_d >= 2:
            n_min_int_deg_ge_2 += 1
        by_r[r] += 1
        by_max_deg[max_g] += 1
    return {
        "n_configs": n_cfg,
        "n_with_min_interior_deg_ge_2": n_min_int_deg_ge_2,
        "by_ring_r": {str(k): by_r[k] for k in sorted(by_r)},
        "by_max_int_deg": {str(k): by_max_deg[k] for k in sorted(by_max_deg)},
    }


def kempe_fixpoint_3cone(fctx: pt.FastCtx, mask: int) -> int:
    cur = mask
    while cur:
        nxt = pt.kempe_step_3cone(fctx, cur)
        if nxt == cur:
            return cur
        cur = nxt
    return 0


def parse_and_verify_found_line(line: str) -> Dict[str, Any]:
    parts = line.split("|")
    hdr = parts[0].split()
    wid = int(hdr[1]); r = int(hdr[2]); m = int(hdr[3])
    s0_cnt = int(hdr[4]); rounds = int(hdr[5])
    rot: List[List[Tuple[int, int]]] = []
    ring_adj: List[List[int]] = []
    int_adj: List[List[int]] = []
    for seg in parts[1:]:
        toks = [int(x) for x in seg.split()]
        g = toks[0]
        ra: List[Tuple[int, int]] = []
        r_nb: List[int] = []
        i_nb: List[int] = []
        for k in range(g):
            ir = toks[1 + 2 * k]
            v = toks[2 + 2 * k]
            ra.append((ir, v))
            if ir == 1:
                r_nb.append(v)
            else:
                i_nb.append(v)
        rot.append(ra)
        ring_adj.append(sorted(set(r_nb)))
        int_adj.append(sorted(set(i_nb)))

    cf = pt.Conf(f"mined_w{wid}_r{r}_m{m}", r, m, ring_adj, int_adj)
    rot_valid = pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot)
    if not rot_valid:
        rot_rev = [list(reversed(ra)) for ra in rot]
        rot_valid = pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot_rev)
        if rot_valid:
            rot = rot_rev
    assert rot_valid, f"Invalid rotation on FOUND line: {line}"

    fctx = pt.build_fast_ctx(r)
    g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf))
    u0 = fctx.prop & (fctx.prop ^ g0)
    is_2c = (pt.kempe_fixpoint_2cone(fctx, u0) == 0)
    is_3c = True if is_2c else (kempe_fixpoint_3cone(fctx, u0) == 0)
    assert is_3c, f"C++ FOUND patch failed Python 3-cone verification: {line}"
    return {
        "wid": wid,
        "r": r,
        "m": m,
        "cpp_s0": s0_cnt,
        "cpp_rounds": rounds,
        "verified_2cone_d": is_2c,
        "verified_3cone_d": is_3c,
        "degs": [len(ra) for ra in rot],
        "rot": rot,
    }


def main() -> int:
    t0 = time.time()
    print("=" * 98, flush=True)
    print("DIRECTION D2: TARGETED r <= 14 (max_m=15) D-CONFIG MINING ON 1,468 STUBBORN OPEN WORDS", flush=True)
    print("=" * 98, flush=True)
    assert MINER_BIN.exists(), f"Missing compiled C++ miner: {MINER_BIN}"

    bank_stats = audit_existing_bank(sjt.BANK_TXT)
    print(
        f"[Bank Baseline] {sjt.BANK_TXT.name}: {bank_stats['n_configs']:,} D-configs "
        f"(min_int_deg>=2: {bank_stats['n_with_min_interior_deg_ge_2']:,}/{bank_stats['n_configs']:,}) | "
        f"by_max_deg={bank_stats['by_max_int_deg']}",
        flush=True,
    )

    ctx = sjt.load_all_context(t0)
    ckpt_path = HERE / "vulcan_results" / "BEST_CKPT_pb2_unbnd_full_unbounded.npz"
    ck = np.load(ckpt_path, allow_pickle=True)
    w_lo, w_hi, *_ = sjt.build_regime_bounds(ctx, "full_unbounded")
    w_v = np.clip(ck["w_loc"].astype(np.float64), w_lo, w_hi)
    f_all_i = [int(x) for x in ck["f8_int"].tolist()] + [int(x) for x in ck["f9_int"].tolist()] + [int(x) for x in ck["fb_int"].tolist()]

    eks, fks, ep_data = ctx["eks"], ctx["fks"], ctx["ep_data"]
    a_ck = ck["alpha"].astype(np.float64)
    a_v = np.zeros(len(ep_data), dtype=np.float64)
    a_v[:min(len(ep_data), len(a_ck))] = a_ck[:min(len(ep_data), len(a_ck))]
    a_v = np.maximum(0.0, a_v); a_v /= max(1e-15, a_v.sum())

    be = np.zeros(len(eks)); bf = np.zeros(len(fks)); tau = np.zeros(3)
    for m_idx, am in enumerate(a_v):
        if am > 1e-12:
            be += float(am) * ep_data[m_idx]["be"]
            bf += float(am) * ep_data[m_idx]["bf"]
            tau += float(am) * ep_data[m_idx]["tau"]
    seam_theta = (
        {eks[i]: int(math.ceil(float(be[i]) * sjt.SCALE_FIN)) + 1 for i in range(len(eks))},
        {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * sjt.SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
        [max(0, int(math.ceil(float(v) * sjt.SCALE_FIN)) + 1) for v in tau.tolist()],
    )

    _, adj_rls = sjt.lp.build_int_rules_from_weights(ctx["loc_basis"], list(w_v), sjt.SCALE_FIN)
    comb_rls = ctx["rsst8_rls_S"] + adj_rls
    cp5_live, m5g_live = sjt.cpp_cp5(comb_rls, sjt.SCALE_FIN)

    combined_crown_cnt = ctx["combined_crown_cnt"]
    wB_raw = (
        [(5, list(w)) for w in sjt.gfp.gen_expected_words(5) if max(w) >= 8]
        + [(6, list(w)) for w in sjt.gfp.gen_expected_words(6) if max(w) >= 8]
        + [(7, list(w)) for w in sjt.gfp.gen_expected_words(7) if max(w) >= 8]
    )
    ws_B = [(d, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(d, lk).items())) for d, lk in wB_raw]
    all_op: List[Dict[str, Any]] = []
    for i in range(0, len(ws_B), 4000):
        op, _ = sjt.cpp_eval_words_per_shift(
            sjt.BANK_TXT, comb_rls, sjt.SCALE_FIN, ws_B[i:i + 4000],
            n_threads=8, max_wits=1, seam_theta=seam_theta,
        )
        all_op.extend(op)

    w8_all = [list(w) for w in sjt.gfp.gen_expected_words(8)]
    ws_H = [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8_all]
    m5g_gen = min(m5g_live, int(0.5999 * sjt.SCALE_FIN))
    wh = sjt.s2k.gen_words_from_cp5_shifted(cp5_live, m5g_gen, sjt.SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    for dh in range(9, 15):
        ws_H.extend([(dh, list(w), 0) for w in wh[dh]])
    for i in range(0, len(ws_H), 6000):
        op, _ = sjt.cpp_eval_words_per_shift(
            sjt.BANK_TXT, comb_rls, sjt.SCALE_FIN, ws_H[i:i + 6000],
            n_threads=8, max_wits=1, seam_theta=seam_theta,
        )
        all_op.extend(op)

    by_d_counts = collections.Counter(int(r["d"]) for r in all_op)
    print(f"[Open Words Extracted] total={len(all_op)} by_d={dict(sorted(by_d_counts.items()))} m5g={m5g_live/sjt.SCALE_FIN:.6f} [{time.time()-t0:.1f}s]", flush=True)

    # Select top 250 stubborn witness shells stratified across d = 5..9 (top 50 per degree!)
    by_d_buckets: Dict[int, List[Dict[str, Any]]] = collections.defaultdict(list)
    for rec in all_op:
        by_d_buckets[int(rec["d"])].append(rec)
    selected_shells: List[Dict[str, Any]] = []
    for d_val in sorted(by_d_buckets):
        b_sorted = sorted(by_d_buckets[d_val], key=lambda x: -int(x.get("witness_q_with_seam", 0)))
        selected_shells.extend(b_sorted[:50])

    # Pipe into native C++17 `mine_b2_pured_r14` (4 threads, max_m=15, stop_on_first=1)
    lines_in: List[str] = []
    for wid, w in enumerate(selected_shells):
        sh_fin = [(int(vc), int(g)) for vc, g in sorted(w["witness_shell"].items()) if 5 <= int(g) <= 8]
        toks = [str(wid), str(w["d"])] + [str(x) for x in w["link"]] + [str(len(sh_fin))]
        for vc, g in sh_fin:
            toks.extend([str(vc), str(g)])
        lines_in.append(" ".join(toks))

    print(f"[C++17 Native Miner] Probing {len(selected_shells)} stratified stubborn shells (`mine_b2_pured_r14 8 15 1`)...", flush=True)
    t_mine = time.time()
    proc = subprocess.run(
        [str(MINER_BIN), "8", "15", "1"],
        input="\n".join(lines_in) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    dt_mine = time.time() - t_mine

    n_killed = 0
    total_cands = 0
    total_tested = 0
    killed_by_d: Dict[int, int] = collections.Counter()
    verified_hits: List[Dict[str, Any]] = []

    for ln in proc.stdout.splitlines():
        if ln.startswith("WIT "):
            ps = ln.split()
            wid = int(ps[1])
            status = ps[2]
            kv = dict(tok.split("=") for tok in ps[4:] if "=" in tok)
            total_tested += int(kv.get("tested", 0))
            total_cands += int(kv.get("cands", 0))
            if status == "KILLED":
                n_killed += 1
                killed_by_d[int(selected_shells[wid]["d"])] += 1
        elif ln.startswith("FOUND "):
            hit = parse_and_verify_found_line(ln)
            w_src = selected_shells[hit["wid"]]
            hit["source_d"] = int(w_src["d"])
            hit["source_link"] = list(w_src["link"])
            verified_hits.append(hit)

    n_2cone = sum(1 for h in verified_hits if h["verified_2cone_d"])
    summary = {
        "bank_baseline": bank_stats,
        "checkpoint": ckpt_path.name,
        "n_total_open_words": len(all_op),
        "open_words_by_d": {str(k): by_d_counts[k] for k in sorted(by_d_counts)},
        "n_probed_stubborn_shells": len(selected_shells),
        "cpp_miner_elapsed_s": round(dt_mine, 2),
        "total_b2host_subdisks_enumerated": total_cands,
        "total_subdisks_kempe_tested": total_tested,
        "n_stubborn_shells_killed_by_new_r14_d_patch": n_killed,
        "killed_by_d": {str(k): killed_by_d[k] for k in sorted(killed_by_d)},
        "n_verified_3cone_hits": len(verified_hits),
        "n_verified_2cone_hits": n_2cone,
        "verified_hits_sample": verified_hits[:15],
        "elapsed_s": round(time.time() - t0, 2),
    }

    out_path = HERE / "mine_stubborn_d_configs_summary.json"
    out_path.write_text(json.dumps(summary, indent=2))
    print("-" * 98, flush=True)
    print(
        f"[Direction D2 Result] Enumerated {total_cands:,} B2Host sub-disks ({total_tested:,} Kempe-tested in {dt_mine:.2f}s C++): "
        f"killed = {n_killed}/{len(selected_shells)} stubborn shells (by_d={dict(sorted(killed_by_d.items()))})",
        flush=True,
    )
    print(
        f"[Direction D2 Result] Python-verified new r<=14 D-configs: 3-Cone={len(verified_hits)}, 2-Cone={n_2cone} "
        f"[total {summary['elapsed_s']:.2f}s]",
        flush=True,
    )
    print(f"Saved: {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
