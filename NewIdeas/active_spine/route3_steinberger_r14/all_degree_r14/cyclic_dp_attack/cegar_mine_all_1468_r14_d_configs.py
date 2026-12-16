#!/usr/bin/env python3
"""
Wave 1A — Full-Universe Iterative Adversarial CEGAR `r <= 14` Two-Cone D-Patch Mining
(`NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/cegar_mine_all_1468_r14_d_configs.py`)

Upgrades our initial 250-shell probe into a full multi-round adversarial CEGAR loop:
  1. Pools open positive-charge witness shells across ALL stubborn open words from the three
     best checkpoints (`BEST_CKPT_pb2_unbnd_full_unbounded.npz` [1,468],
     `BEST_CKPT_pb0_full_full.npz` [1,554], `BEST_CKPT_pb1_bool2r_bool2ring.npz` [1,665])
     with `max_wits = 3` distinct adversarial shells per open word.
  2. Mines all uncached finite 2-balls using our 64-bit 12-thread native C++17 miner
     `mine_b2_pured_r14_64` (`nf < 64`, eliminating the 32-vertex fan truncation on `d = 8, 9`).
  3. Cross-verifies every discovered subdisk in Python via `pt.check_conf_shape`,
     `pt.pure_check_sym`, `pt.rot_full_ok`, and strict Two-Cone (`w_3 = 0`)
     `pt.kempe_fixpoint_2cone(fctx, u0) == 0`.
  4. Appends verified new Two-Cone `r <= 14` D-configs to `unified_pured_r14_bank_cegar.txt`
     (leaving baseline `unified_pured_r14_bank_alldeg.txt` untouched), re-queries C++ Multi-Cut
     B&B (`cpp_eval_words_per_shift`) to measure exact word-level closure (`all 3^d outer fans <= 0`)
     and uncover the next adversarial witness shells, iterating until saturation + a final
     `max_m = 16, max_rm_diff = 6` deep pass on surviving `d = 7..9` shells.
"""
from __future__ import annotations

import collections
import json
import math
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[4]
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"
MINER64_BIN = HERE / "mine_b2_pured_r14_64"
CEGAR_BANK_OUT = HERE / "unified_pured_r14_bank_cegar.txt"
SUMMARY_JSON = HERE / "cegar_mine_all_1468_summary.json"

for p_str in (str(HERE), str(ROUTE2_DIR)):
    if p_str not in sys.path:
        sys.path.insert(0, p_str)

import pure_tangle_kempe_exact as pt  # noqa: E402
import solve_r14_compact_jt_lp as sjt  # noqa: E402


def canonical_disk_key(r: int, m: int, rot: List[List[Tuple[int, int]]]) -> Tuple[Any, ...]:
    """Exact 2*r dihedral planar-map canonical rotation key rooted at boundary edge (0, 1)."""
    best = None
    for flip in (1, -1):
        for shift in range(r):
            def map_ring(t: int) -> int:
                return ((t if flip == 1 else (r - 1 - t)) + shift) % r

            t_rows: List[List[Tuple[int, int]]] = []
            for ra in rot:
                seq = ra if flip == 1 else list(reversed(ra))
                t_rows.append([(1, map_ring(v)) if ir == 1 else (0, v) for ir, v in seq])

            # Seed at the unique interior triangle incident to boundary edge (0, 1)
            old_to_new: Dict[int, int] = {}
            start_slot: Dict[int, int] = {}
            order: List[int] = []
            for rt in range(r):
                rt_nxt = (rt + 1) % r
                for a, ra in enumerate(t_rows):
                    if a in old_to_new:
                        continue
                    g = len(ra)
                    found_k = -1
                    for k in range(g):
                        if ra[k] == (1, rt) and (ra[(k + 1) % g] == (1, rt_nxt) or ra[(k - 1) % g] == (1, rt_nxt)):
                            found_k = k
                            break
                    if found_k >= 0:
                        old_to_new[a] = len(order)
                        start_slot[a] = found_k
                        order.append(a)
                        q_idx = len(order) - 1
                        while q_idx < len(order):
                            u = order[q_idx]
                            q_idx += 1
                            ru = t_rows[u]
                            gu = len(ru)
                            ks = start_slot[u]
                            for off in range(gu):
                                ir_nb, v_nb = ru[(ks + off) % gu]
                                if ir_nb == 0 and v_nb not in old_to_new:
                                    old_to_new[v_nb] = len(order)
                                    rv = t_rows[v_nb]
                                    k_back = next((idx for idx, p in enumerate(rv) if p == (0, u)), 0)
                                    start_slot[v_nb] = k_back
                                    order.append(v_nb)
                        break
                if len(order) == m:
                    break
            if len(order) < m:
                for a in range(m):
                    if a not in old_to_new:
                        old_to_new[a] = len(order)
                        start_slot[a] = 0
                        order.append(a)

            relabeled = tuple(
                tuple(
                    (1, v) if ir == 1 else (0, old_to_new[v])
                    for ir, v in (t_rows[u][(start_slot[u] + off) % len(t_rows[u])] for off in range(len(t_rows[u])))
                )
                for u in order
            )
            cand = (r, m, relabeled)
            if best is None or cand < best:
                best = cand
    return best  # type: ignore[return-value]


def load_bank_entries(bank_path: Path) -> Tuple[List[Tuple[int, int, int, List[List[Tuple[int, int]]]]], Set[Tuple[Any, ...]]]:
    toks = bank_path.read_text().split()
    ptr = 0
    n_cfg = int(toks[ptr]); ptr += 1
    entries: List[Tuple[int, int, int, List[List[Tuple[int, int]]]]] = []
    sigs: Set[Tuple[Any, ...]] = set()
    for _ in range(n_cfg):
        cid = int(toks[ptr]); r = int(toks[ptr + 1]); m = int(toks[ptr + 2]); ptr += 3
        rot: List[List[Tuple[int, int]]] = []
        for _a in range(m):
            g = int(toks[ptr]); ptr += 1
            ra: List[Tuple[int, int]] = []
            for _k in range(g):
                ir = int(toks[ptr]); v = int(toks[ptr + 1]); ptr += 2
                ra.append((ir, v))
            rot.append(ra)
        entries.append((cid, r, m, rot))
        sigs.add(canonical_disk_key(r, m, rot))
    return entries, sigs


def write_bank_entries(out_path: Path, entries: List[Tuple[int, int, int, List[List[Tuple[int, int]]]]]) -> None:
    lines = [str(len(entries))]
    for cid, r, m, rot in entries:
        lines.append(f"{cid} {r} {m}")
        for ra in rot:
            parts = [str(len(ra))]
            for ir, v in ra:
                parts.append(str(ir))
                parts.append(str(v))
            lines.append(" ".join(parts))
    out_path.write_text("\n".join(lines) + "\n")


def load_checkpoint_eval_bundle(ctx: Dict[str, Any], ckpt_name: str, regime: str) -> Dict[str, Any]:
    ckpt_path = HERE / "vulcan_results" / ckpt_name
    if not ckpt_path.exists():
        ckpt_path = HERE / ckpt_name
    ck = np.load(ckpt_path, allow_pickle=True)
    w_lo, w_hi, *_ = sjt.build_regime_bounds(ctx, regime)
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
    w8_all = [list(w) for w in sjt.gfp.gen_expected_words(8)]
    ws_H = [(8, lk, sum(m * f_all_i[c] for c, m in combined_crown_cnt(8, lk).items())) for lk in w8_all]
    m5g_gen = min(m5g_live, int(0.5999 * sjt.SCALE_FIN))
    wh = sjt.s2k.gen_words_from_cp5_shifted(cp5_live, m5g_gen, sjt.SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    for dh in range(9, 15):
        ws_H.extend([(dh, list(w), 0) for w in wh[dh]])

    return {
        "name": ckpt_name,
        "regime": regime,
        "comb_rls": comb_rls,
        "seam_theta": seam_theta,
        "m5g": m5g_live / sjt.SCALE_FIN,
        "ws_B": ws_B,
        "ws_H": ws_H,
        "active_B": list(ws_B),
        "active_H": list(ws_H),
    }


def eval_bundle_open_words(bundle: Dict[str, Any], bank_path: Path, max_wits: int = 1, use_active_subset: bool = False) -> Tuple[List[Dict[str, Any]], Dict[int, int]]:
    ws_B = bundle["active_B"] if use_active_subset else bundle["ws_B"]
    ws_H = bundle["active_H"] if use_active_subset else bundle["ws_H"]
    all_op: List[Dict[str, Any]] = []
    for i in range(0, len(ws_B), 4000):
        op, _ = sjt.cpp_eval_words_per_shift(
            bank_path, bundle["comb_rls"], sjt.SCALE_FIN, ws_B[i:i + 4000],
            n_threads=10, max_wits=max_wits, seam_theta=bundle["seam_theta"],
        )
        all_op.extend(op)
    for i in range(0, len(ws_H), 6000):
        op, _ = sjt.cpp_eval_words_per_shift(
            bank_path, bundle["comb_rls"], sjt.SCALE_FIN, ws_H[i:i + 6000],
            n_threads=10, max_wits=max_wits, seam_theta=bundle["seam_theta"],
        )
        all_op.extend(op)

    # Deduplicate word count (since max_wits > 1 emits multiple O lines per open word)
    unique_open_words: Set[Tuple[int, Tuple[int, ...]]] = set()
    for rec in all_op:
        unique_open_words.add((int(rec["d"]), tuple(rec["link"])))

    # Shrink active_B and active_H monotonically for fast CEGAR re-evaluations
    open_set = unique_open_words
    bundle["active_B"] = [(d, lk, qs) for (d, lk, qs) in ws_B if (d, tuple(lk)) in open_set]
    bundle["active_H"] = [(d, lk, qs) for (d, lk, qs) in ws_H if (d, tuple(lk)) in open_set]

    by_d = collections.Counter(d for d, _ in unique_open_words)
    return all_op, dict(sorted(by_d.items()))


def parse_and_verify_2cone_found(line: str, fctx_cache: Dict[int, pt.FastCtx]) -> Dict[str, Any] | None:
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

    cf = pt.Conf(f"cegar_w{wid}_r{r}_m{m}", r, m, ring_adj, int_adj)
    rot_valid = pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot)
    if not rot_valid:
        rot_rev = [list(reversed(ra)) for ra in rot]
        rot_valid = pt.check_conf_shape(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot_rev)
        if rot_valid:
            rot = rot_rev
    if not rot_valid:
        return None

    if r not in fctx_cache:
        fctx_cache[r] = pt.build_fast_ctx(r)
    fctx = fctx_cache[r]
    g0 = pt.eval_k3_prog_mask(fctx, pt.synth_d_prog(cf))
    u0 = fctx.prop & (fctx.prop ^ g0)
    if pt.kempe_fixpoint_2cone(fctx, u0) != 0:
        return None
    return {
        "wid": wid,
        "r": r,
        "m": m,
        "cpp_s0": s0_cnt,
        "cpp_rounds": rounds,
        "degs": [len(ra) for ra in rot],
        "rot": rot,
    }


def main() -> int:
    t0 = time.time()
    assert MINER64_BIN.exists(), f"Missing 64-bit C++ miner: {MINER64_BIN}"
    print("=" * 100, flush=True)
    print("WAVE 1A: FULL-UNIVERSE ITERATIVE CEGAR r <= 14 TWO-CONE D-CONFIG MINING (64-BIT, 12 THREADS)", flush=True)
    print("=" * 100, flush=True)

    entries, known_sigs = load_bank_entries(sjt.BANK_TXT)
    n_base_cfg = len(entries)
    next_cid = max(cid for cid, _, _, _ in entries) + 1
    write_bank_entries(CEGAR_BANK_OUT, entries)
    print(f"[Baseline Bank] Loaded {n_base_cfg:,} configs ({len(known_sigs):,} distinct structural signatures) -> {CEGAR_BANK_OUT.name}", flush=True)

    ctx = sjt.load_all_context(t0)
    bundles = [
        load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb2_unbnd_full_unbounded.npz", "full_unbounded"),
        load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb0_full_full.npz", "full"),
        load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb1_bool2r_bool2ring.npz", "bool2ring"),
    ]

    baseline_counts: Dict[str, Any] = {}
    for b in bundles:
        _, by_d = eval_bundle_open_words(b, CEGAR_BANK_OUT, max_wits=1, use_active_subset=False)
        tot = sum(by_d.values())
        baseline_counts[b["regime"]] = {"total": tot, "by_d": by_d, "m5g": round(b["m5g"], 6)}
        print(f"[Round 0 Baseline | {b['regime']:14s}] open_words={tot:4d} by_d={by_d} m5g={b['m5g']:.6f}", flush=True)

    alive_shell_cache: Dict[Tuple[int, int], Set[Tuple[int, Tuple[int, ...], Tuple[Tuple[int, int], ...]]]] = collections.defaultdict(set)
    fctx_cache: Dict[int, pt.FastCtx] = {}
    round_logs: List[Dict[str, Any]] = []
    all_new_configs_meta: List[Dict[str, Any]] = []

    # CEGAR Schedule: Rounds 1..5 at (max_m=15, max_rm_diff=5) with max_wits=1 + streaming 350-shell chunks,
    # mining `full_unbounded` first and updating bank before evaluating `full` & `bool2ring` (zero duplicate mining!),
    # then Round 6 deep pass at (max_m=16, max_rm_diff=6) on surviving d>=8 shells.
    schedule = [
        (1, 15, 5, 18000, [9, 8, 7, 6, 5]),
        (2, 15, 5, 18000, [9, 8, 7, 6, 5]),
        (3, 15, 5, 18000, [9, 8, 7, 6, 5]),
        (4, 15, 5, 18000, [9, 8, 7, 6, 5]),
        (5, 15, 5, 18000, [9, 8, 7, 6, 5]),
        (6, 16, 6, 25000, [9, 8]),
    ]
    CHUNK_SIZE = 150

    for rnd, max_m, max_rm_diff, cands_cap, allowed_ds in schedule:
        t_rnd = time.time()
        mode_key = (max_m, max_rm_diff)
        known_alive = alive_shell_cache[mode_key]

        n_probed_round = 0
        n_shells_killed = 0
        killed_by_d: Dict[int, int] = collections.Counter()
        n_cands_tot = 0
        n_tested_tot = 0
        max_nf_seen = 0
        n_added_unique = 0
        n_2cone_verified_raw = 0
        dt_cpp_round = 0.0

        # Evaluate and mine regime-by-regime so configs mined on `full_unbounded` immediately kill shells in `full` & `bool2ring`!
        for b in bundles:
            op_list, _ = eval_bundle_open_words(b, CEGAR_BANK_OUT, max_wits=1, use_active_subset=True)
            # Sort by allowed_ds priority (d=9, 8, 7 first!)
            d_rank = {dv: idx for idx, dv in enumerate(allowed_ds)}
            op_filtered = [rec for rec in op_list if int(rec["d"]) in d_rank]
            op_filtered.sort(key=lambda rec: d_rank[int(rec["d"])])

            reg_shells: List[Tuple[int, List[int], List[Tuple[int, int]]]] = []
            reg_keys: List[Tuple[int, Tuple[int, ...], Tuple[Tuple[int, int], ...]]] = []
            queued_reg: Set[Tuple[int, Tuple[int, ...], Tuple[Tuple[int, int], ...]]] = set()
            for rec in op_filtered:
                d_val = int(rec["d"])
                sh_fin = tuple(sorted((int(vc), int(g)) for vc, g in rec["witness_shell"].items() if 5 <= int(g) <= 8))
                skey = (d_val, tuple(rec["link"]), sh_fin)
                if skey in known_alive or skey in queued_reg:
                    continue
                queued_reg.add(skey)
                reg_shells.append((d_val, list(rec["link"]), list(sh_fin)))
                reg_keys.append(skey)

            if not reg_shells:
                continue

            for c_start in range(0, len(reg_shells), CHUNK_SIZE):
                chunk_sh = reg_shells[c_start:c_start + CHUNK_SIZE]
                chunk_ky = reg_keys[c_start:c_start + CHUNK_SIZE]
                n_probed_round += len(chunk_sh)

                lines_in: List[str] = []
                for wid, (d_val, lk, sh_fin) in enumerate(chunk_sh):
                    toks = [str(wid), str(d_val)] + [str(x) for x in lk] + [str(len(sh_fin))]
                    for vc, g in sh_fin:
                        toks.extend([str(vc), str(g)])
                    lines_in.append(" ".join(toks))

                t_cpp = time.time()
                proc = subprocess.run(
                    [str(MINER64_BIN), "10", str(max_m), "1", str(cands_cap), str(max_rm_diff)],
                    input="\n".join(lines_in) + "\n",
                    capture_output=True,
                    text=True,
                    check=True,
                )
                dt_chunk = time.time() - t_cpp
                dt_cpp_round += dt_chunk

                chunk_killed = 0
                chunk_added = 0
                for ln in proc.stdout.splitlines():
                    if ln.startswith("WIT "):
                        ps = ln.split()
                        wid = int(ps[1])
                        status = ps[2]
                        kv = dict(tok.split("=") for tok in ps[4:] if "=" in tok)
                        n_tested_tot += int(kv.get("tested", 0))
                        n_cands_tot += int(kv.get("cands", 0))
                        max_nf_seen = max(max_nf_seen, int(kv.get("nf", 0)))
                        if status == "KILLED":
                            n_shells_killed += 1
                            chunk_killed += 1
                            killed_by_d[chunk_sh[wid][0]] += 1
                        else:
                            known_alive.add(chunk_ky[wid])
                    elif ln.startswith("FOUND "):
                        hit = parse_and_verify_2cone_found(ln, fctx_cache)
                        if hit is None:
                            continue
                        n_2cone_verified_raw += 1
                        sig = canonical_disk_key(hit["r"], hit["m"], hit["rot"])
                        if sig not in known_sigs:
                            known_sigs.add(sig)
                            cid_new = next_cid
                            next_cid += 1
                            entries.append((cid_new, hit["r"], hit["m"], hit["rot"]))
                            n_added_unique += 1
                            chunk_added += 1
                            src_d, src_lk, _ = chunk_sh[hit["wid"]]
                            all_new_configs_meta.append({
                                "cid": cid_new,
                                "round": rnd,
                                "r": hit["r"],
                                "m": hit["m"],
                                "cpp_s0": hit["cpp_s0"],
                                "cpp_rounds": hit["cpp_rounds"],
                                "source_d": src_d,
                                "source_link": src_lk,
                                "degs": hit["degs"],
                            })

                if chunk_added > 0:
                    write_bank_entries(CEGAR_BANK_OUT, entries)
                print(
                    f"  [R{rnd} | {b['regime']:14s} chunk {c_start//CHUNK_SIZE + 1}/{(len(reg_shells)+CHUNK_SIZE-1)//CHUNK_SIZE}] "
                    f"probed={len(chunk_sh)} killed={chunk_killed} (+{chunk_added} new 2-Cone cfgs, bank={len(entries):,}) [{dt_chunk:.1f}s]",
                    flush=True,
                )

        if n_probed_round == 0:
            print(f"[Round {rnd} (max_m={max_m}, rm_diff={max_rm_diff})] 0 uncached witness shells remaining — skipping.", flush=True)
            continue
        dt_cpp = dt_cpp_round
        batch_shells = [None] * n_probed_round  # length proxy for summary logging

        # Re-evaluate active open words on all 3 checkpoints
        post_round_counts: Dict[str, Any] = {}
        for b in bundles:
            _, by_d = eval_bundle_open_words(b, CEGAR_BANK_OUT, max_wits=1, use_active_subset=True)
            post_round_counts[b["regime"]] = {"total": sum(by_d.values()), "by_d": by_d}

        rlog = {
            "round": rnd,
            "max_m": max_m,
            "max_rm_diff": max_rm_diff,
            "probed_shells": len(batch_shells),
            "cpp_elapsed_s": round(dt_cpp, 2),
            "subdisks_enumerated": n_cands_tot,
            "subdisks_kempe_tested": n_tested_tot,
            "max_nf_seen": max_nf_seen,
            "shells_killed": n_shells_killed,
            "shells_killed_by_d": {str(k): killed_by_d[k] for k in sorted(killed_by_d)},
            "verified_2cone_hits": n_2cone_verified_raw,
            "unique_configs_added": n_added_unique,
            "bank_size_now": len(entries),
            "open_words_after_round": post_round_counts,
            "round_elapsed_s": round(time.time() - t_rnd, 2),
        }
        round_logs.append(rlog)
        pb2_now = post_round_counts["full_unbounded"]
        print(
            f"  -> [Round {rnd} Done in {rlog['round_elapsed_s']:.1f}s (C++ {dt_cpp:.1f}s, max_nf={max_nf_seen})] "
            f"killed_shells={n_shells_killed}/{len(batch_shells)} by_d={dict(sorted(killed_by_d.items()))} | "
            f"+{n_added_unique} unique 2-Cone configs (bank={len(entries):,}) | "
            f"full_unbounded open_w={pb2_now['total']} {pb2_now['by_d']}",
            flush=True,
        )
        # Checkpoint summary after every round!
        SUMMARY_JSON.write_text(json.dumps({
            "status": f"RUNNING_AFTER_ROUND_{rnd}",
            "n_base_configs": n_base_cfg,
            "n_final_configs": len(entries),
            "n_new_unique_2cone_configs": len(entries) - n_base_cfg,
            "baseline_open_words": baseline_counts,
            "rounds": round_logs,
        }, indent=2))

        if n_shells_killed == 0 and max_m == 15:
            # Jump straight to Round 6 (max_m = 16) if max_m = 15 saturated early!
            if rnd < 5:
                print(f"  [Saturation] max_m=15 saturated at Round {rnd}; advancing directly to max_m=16 deep pass.", flush=True)
                # Let loop continue until rnd == 6
                for skip_r in range(rnd + 1, 6):
                    alive_shell_cache[(15, 5)] = known_alive
            continue

    # Final full-universe verification pass (use_active_subset=False) across all canonical words d=5..14!
    final_counts: Dict[str, Any] = {}
    for b in bundles:
        _, by_d = eval_bundle_open_words(b, CEGAR_BANK_OUT, max_wits=1, use_active_subset=False)
        tot = sum(by_d.values())
        base_tot = baseline_counts[b["regime"]]["total"]
        final_counts[b["regime"]] = {
            "baseline_total": base_tot,
            "final_total": tot,
            "words_closed_combinatorially": base_tot - tot,
            "reduction_pct": round(100.0 * (base_tot - tot) / max(1, base_tot), 2),
            "by_d": by_d,
        }
        print(
            f"[FINAL FULL VERIFICATION | {b['regime']:14s}] open_words: {base_tot} -> {tot} "
            f"(-{base_tot - tot} entire canonical words closed at fixed LP weights! {final_counts[b['regime']]['reduction_pct']:.1f}%) "
            f"by_d={by_d}",
            flush=True,
        )

    final_summary = {
        "status": "COMPLETED_EXIT_0",
        "n_base_configs": n_base_cfg,
        "n_final_configs": len(entries),
        "n_new_unique_2cone_configs": len(entries) - n_base_cfg,
        "cegar_bank_path": str(CEGAR_BANK_OUT),
        "baseline_open_words": baseline_counts,
        "final_open_words": final_counts,
        "rounds": round_logs,
        "new_configs_by_ring_r": dict(sorted(collections.Counter(c["r"] for c in all_new_configs_meta).items())),
        "new_configs_by_m": dict(sorted(collections.Counter(c["m"] for c in all_new_configs_meta).items())),
        "new_configs_by_source_d": dict(sorted(collections.Counter(c["source_d"] for c in all_new_configs_meta).items())),
        "new_configs_sample": all_new_configs_meta[:25],
        "elapsed_s": round(time.time() - t0, 2),
    }
    SUMMARY_JSON.write_text(json.dumps(final_summary, indent=2))
    print(f"[Wave 1A Complete in {final_summary['elapsed_s']:.1f}s] Saved bank -> {CEGAR_BANK_OUT.name} ({len(entries):,} configs) and {SUMMARY_JSON.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
