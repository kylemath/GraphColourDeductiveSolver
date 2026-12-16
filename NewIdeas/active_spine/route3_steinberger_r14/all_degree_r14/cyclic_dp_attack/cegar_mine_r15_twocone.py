#!/usr/bin/env python3
"""
Iterative Adversarial CEGAR `r = 15` Two-Cone (`w_3 = 0`) Pure-D Configuration Miner
(`NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack/cegar_mine_r15_twocone.py`)

Tests whether stepping from `r <= 14` (`12,940` configs, `1,276` open words, where 97.5% of surviving
finite cores were proved `r <= 14` D-free by `probe_cegar_1276_anatomy.py`) to `r <= 15` breaks the
`9+`-Wall Isolation boundary and collapses the remaining open words using ONLY pure static Two-Cone
(`w_3 = 0`) linear Farkas D-configurations (`0` C-configurations, beating Steinberger 2010's `r = 16`!).
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[4]
ROUTE2_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route2_sub586_extremal"

for p_str in (str(HERE), str(ROUTE2_DIR)):
    if p_str not in sys.path:
        sys.path.insert(0, p_str)

import cegar_mine_all_1468_r14_d_configs as cm  # noqa: E402
import pure_tangle_kempe_exact as pt  # noqa: E402
import solve_r14_compact_jt_lp as sjt  # noqa: E402

R14_CEGAR_BANK = HERE / "unified_pured_r14_bank_cegar.txt"
R15_CEGAR_BANK = HERE / "unified_pured_r15_bank_cegar.txt"
SUMMARY_JSON = HERE / "cegar_mine_r15_summary.json"
MINER15_CPP = HERE / "mine_b2_pured_r15_64.cpp"
VERIFIER15_CPP = HERE / "verify_r15_2cone_standalone.cpp"


def check_conf_shape_r15(cf: pt.Conf) -> bool:
    return (
        0 < cf.m < 500
        and 2 <= cf.r <= 15
        and len(cf.ring_adj) == cf.m
        and len(cf.int_adj) == cf.m
        and all(0 <= t < cf.r for row in cf.ring_adj for t in row)
        and all(0 <= b < cf.m for row in cf.int_adj for b in row)
    )


def parse_and_verify_r15_2cone_found(line: str, ver_bin: Path) -> Dict[str, Any] | None:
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
    rot_valid = check_conf_shape_r15(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot)
    if not rot_valid:
        rot_rev = [list(reversed(ra)) for ra in rot]
        rot_valid = check_conf_shape_r15(cf) and pt.pure_check_sym(cf) and pt.rot_full_ok(cf, rot_rev)
        if rot_valid:
            rot = rot_rev
    if not rot_valid:
        return None

    # Reconstruct edge list independently from `rot_full_ok`-verified `cf` and verify Two-Cone (`w_3 = 0`)
    # in < 25 MB RAM via standalone `verify_r15_2cone_standalone` (0 multi-GB Python big-ints!).
    edges_set = set()
    for a in range(m):
        for t in ring_adj[a]:
            edges_set.add((t, r + a))
        for b in int_adj[a]:
            u, v = r + a, r + b
            edges_set.add((min(u, v), max(u, v)))
    edges_sorted = sorted(edges_set)
    inp = f"{r} {m} {len(edges_sorted)}" + "".join(f" {u} {v}" for u, v in edges_sorted) + "\n"
    vres = subprocess.run([str(ver_bin)], input=inp, capture_output=True, text=True, check=True)
    out_ln = vres.stdout.strip()
    if not out_ln.startswith("OK "):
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


def compile_miner15() -> Tuple[Path, Path]:
    assert MINER15_CPP.is_file(), f"Missing {MINER15_CPP}"
    assert VERIFIER15_CPP.is_file(), f"Missing {VERIFIER15_CPP}"
    out_bin = Path(tempfile.gettempdir()) / f"mine_b2_pured_r15_64_{os.getpid()}"
    ver_bin = Path(tempfile.gettempdir()) / f"verify_r15_2cone_{os.getpid()}"
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-pthread", str(MINER15_CPP), "-o", str(out_bin)],
        check=True,
    )
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", str(VERIFIER15_CPP), "-o", str(ver_bin)],
        check=True,
    )
    return out_bin, ver_bin


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-time-sec", type=float, default=4200.0)
    args = ap.parse_args()

    t0 = time.time()
    miner_bin, ver_bin = compile_miner15()
    try:
        print("=" * 100, flush=True)
        print(f"ROUTE 3 R=15 TWO-CONE (w_3=0) CEGAR MINING ON SURVIVING 1,276 OPEN WORDS ({args.threads} THREADS)", flush=True)
        print("=" * 100, flush=True)

        entries, known_sigs = cm.load_bank_entries(R14_CEGAR_BANK)
        n_base_cfg = len(entries)
        next_cid = max(cid for cid, _, _, _ in entries) + 1
        cm.write_bank_entries(R15_CEGAR_BANK, entries)
        print(f"[Seed r<=14 CEGAR Bank] Loaded {n_base_cfg:,} configs -> {R15_CEGAR_BANK.name}", flush=True)

        ctx = sjt.load_all_context(t0)
        bundles = [
            cm.load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb2_unbnd_full_unbounded.npz", "full_unbounded"),
            cm.load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb0_full_full.npz", "full"),
            cm.load_checkpoint_eval_bundle(ctx, "BEST_CKPT_pb1_bool2r_bool2ring.npz", "bool2ring"),
        ]

        baseline_counts: Dict[str, Any] = {}
        for b in bundles:
            _, by_d = cm.eval_bundle_open_words(b, R15_CEGAR_BANK, max_wits=1, use_active_subset=False)
            tot = sum(by_d.values())
            baseline_counts[b["regime"]] = {"total": tot, "by_d": by_d, "m5g": round(b["m5g"], 6)}
            print(f"[Round 0 r<=14 Baseline | {b['regime']:14s}] open_words={tot:4d} by_d={by_d}", flush=True)

        alive_shell_cache: Dict[Tuple[int, int], Set[Tuple[int, Tuple[int, ...], Tuple[Tuple[int, int], ...]]]] = collections.defaultdict(set)
        fctx_cache: Dict[int, pt.FastCtx] = {}
        round_logs: List[Dict[str, Any]] = []
        all_new_configs_meta: List[Dict[str, Any]] = []

        schedule = [
            (1, 17, 6, 35000, [9, 8, 7, 6, 5]),
            (2, 17, 6, 35000, [9, 8, 7, 6, 5]),
            (3, 17, 6, 35000, [9, 8, 7, 6, 5]),
            (4, 18, 7, 45000, [9, 8, 7]),
        ]
        CHUNK_SIZE = 120

        for rnd, max_m, max_rm_diff, cands_cap, allowed_ds in schedule:
            if time.time() - t0 > args.max_time_sec:
                print(f"[TimeCap] Reached {args.max_time_sec}s mining budget; moving to final verification.", flush=True)
                break
            t_rnd = time.time()
            known_alive = alive_shell_cache[(max_m, max_rm_diff)]
            n_probed_round = 0
            n_shells_killed = 0
            killed_by_d: Dict[int, int] = collections.Counter()
            n_cands_tot = 0
            n_tested_tot = 0
            max_nf_seen = 0
            n_added_unique = 0
            n_2cone_verified_raw = 0
            dt_cpp_round = 0.0

            for b in bundles:
                if time.time() - t0 > args.max_time_sec:
                    break
                op_list, _ = cm.eval_bundle_open_words(b, R15_CEGAR_BANK, max_wits=1, use_active_subset=True)
                d_rank = {dv: idx for idx, dv in enumerate(allowed_ds)}
                op_filtered = [rec for rec in op_list if int(rec["d"]) in d_rank]
                op_filtered.sort(key=lambda rec: d_rank[int(rec["d"])])

                reg_shells: List[Tuple[int, List[int], List[Tuple[int, int]]]] = []
                for rec in op_filtered:
                    dv = int(rec["d"])
                    lk = [int(x) for x in rec["link"]]
                    sh_fin = sorted((int(vc), int(g)) for vc, g in rec["witness_shell"].items() if 5 <= int(g) <= 8)
                    # Note: an r = 15 disk with m >= 9 requires at least nf >= 9 finite vertices!
                    nf_est = (1 if dv <= 14 else 0) + sum(1 for x in lk if x <= 8) + len(sh_fin)
                    if nf_est < 8:
                        continue
                    s_key = (dv, tuple(lk), tuple(sh_fin))
                    if s_key not in known_alive:
                        known_alive.add(s_key)
                        reg_shells.append((dv, lk, sh_fin))

                if not reg_shells:
                    continue

                for c_start in range(0, len(reg_shells), CHUNK_SIZE):
                    if time.time() - t0 > args.max_time_sec:
                        break
                    chunk_sh = reg_shells[c_start:c_start + CHUNK_SIZE]
                    n_probed_round += len(chunk_sh)
                    lines_in = []
                    for wid, (dv, lk, sh_fin) in enumerate(chunk_sh):
                        toks = [str(wid), str(dv)] + [str(x) for x in lk] + [str(len(sh_fin))]
                        for vc, g in sh_fin:
                            toks.extend([str(vc), str(g)])
                        lines_in.append(" ".join(toks))

                    t_cpp = time.time()
                    proc = subprocess.run(
                        [str(miner_bin), str(args.threads), str(max_m), "1", str(cands_cap), str(max_rm_diff), "15", "15"],
                        input="\n".join(lines_in) + "\n",
                        capture_output=True, text=True, check=True,
                    )
                    dt_chunk = time.time() - t_cpp
                    dt_cpp_round += dt_chunk

                    chunk_killed = 0
                    chunk_added = 0
                    for ln in proc.stdout.splitlines():
                        if ln.startswith("WIT "):
                            pts = ln.split()
                            wid = int(pts[1])
                            status = pts[2]
                            tested = int(pts[4].split("=")[1])
                            cands_n = int(pts[5].split("=")[1])
                            nf_v = int(pts[6].split("=")[1])
                            n_tested_tot += tested
                            n_cands_tot += cands_n
                            if nf_v > max_nf_seen:
                                max_nf_seen = nf_v
                            if status == "KILLED":
                                n_shells_killed += 1
                                chunk_killed += 1
                                killed_by_d[chunk_sh[wid][0]] += 1
                        elif ln.startswith("FOUND "):
                            hit = parse_and_verify_r15_2cone_found(ln, ver_bin)
                            if hit is None:
                                continue
                            n_2cone_verified_raw += 1
                            sig = cm.canonical_disk_key(hit["r"], hit["m"], hit["rot"])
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
                        cm.write_bank_entries(R15_CEGAR_BANK, entries)
                    print(
                        f"  [R{rnd} r=15 | {b['regime']:14s} chunk {c_start//CHUNK_SIZE+1}/{(len(reg_shells)+CHUNK_SIZE-1)//CHUNK_SIZE}] "
                        f"probed={len(chunk_sh)} killed={chunk_killed} (+{chunk_added} new r=15 2-Cone cfgs, bank={len(entries):,}) [{dt_chunk:.1f}s]",
                        flush=True,
                    )

            post_counts: Dict[str, Any] = {}
            for b in bundles:
                _, by_d = cm.eval_bundle_open_words(b, R15_CEGAR_BANK, max_wits=1, use_active_subset=True)
                post_counts[b["regime"]] = {"total": sum(by_d.values()), "by_d": by_d}

            rlog = {
                "round": rnd,
                "max_m": max_m,
                "max_rm_diff": max_rm_diff,
                "probed_shells": n_probed_round,
                "cpp_elapsed_s": round(dt_cpp_round, 2),
                "subdisks_enumerated": n_cands_tot,
                "subdisks_kempe_tested": n_tested_tot,
                "max_nf_seen": max_nf_seen,
                "shells_killed": n_shells_killed,
                "shells_killed_by_d": {str(k): killed_by_d[k] for k in sorted(killed_by_d)},
                "verified_2cone_hits": n_2cone_verified_raw,
                "unique_r15_configs_added": n_added_unique,
                "bank_size_now": len(entries),
                "open_words_after_round": post_counts,
                "round_elapsed_s": round(time.time() - t_rnd, 2),
            }
            round_logs.append(rlog)
            pb2_now = post_counts["full_unbounded"]
            print(
                f"  -> [Round {rnd} r=15 Done in {rlog['round_elapsed_s']:.1f}s] killed={n_shells_killed}/{n_probed_round} "
                f"+{n_added_unique} r=15 2-Cone cfgs (bank={len(entries):,}) | full_unbounded open_w={pb2_now['total']} {pb2_now['by_d']}",
                flush=True,
            )
            SUMMARY_JSON.write_text(json.dumps({
                "status": f"RUNNING_AFTER_ROUND_{rnd}",
                "n_r14_seed_configs": n_base_cfg,
                "n_total_configs": len(entries),
                "n_new_r15_2cone_configs": len(entries) - n_base_cfg,
                "baseline_open_words": baseline_counts,
                "rounds": round_logs,
            }, indent=2))
            if n_shells_killed == 0 and max_m == 17:
                break

        final_counts: Dict[str, Any] = {}
        for b in bundles:
            _, by_d = cm.eval_bundle_open_words(b, R15_CEGAR_BANK, max_wits=1, use_active_subset=False)
            tot = sum(by_d.values())
            base_tot = baseline_counts[b["regime"]]["total"]
            final_counts[b["regime"]] = {
                "r14_baseline_total": base_tot,
                "r15_final_total": tot,
                "words_closed_by_r15": base_tot - tot,
                "by_d": by_d,
            }
            print(f"[FINAL r<=15 VERIFICATION | {b['regime']:14s}] open_words: {base_tot} -> {tot} (-{base_tot-tot}) by_d={by_d}", flush=True)

        SUMMARY_JSON.write_text(json.dumps({
            "status": "COMPLETED_EXIT_0",
            "n_r14_seed_configs": n_base_cfg,
            "n_total_configs": len(entries),
            "n_new_r15_2cone_configs": len(entries) - n_base_cfg,
            "r15_bank_path": str(R15_CEGAR_BANK),
            "baseline_open_words": baseline_counts,
            "final_open_words": final_counts,
            "rounds": round_logs,
            "new_r15_configs_by_m": dict(sorted(collections.Counter(c["m"] for c in all_new_configs_meta).items())),
            "new_r15_configs_by_source_d": dict(sorted(collections.Counter(c["source_d"] for c in all_new_configs_meta).items())),
            "sample_r15_configs": all_new_configs_meta[:25],
            "elapsed_s": round(time.time() - t0, 2),
        }, indent=2))
        print(f"[r=15 CEGAR Complete in {time.time()-t0:.1f}s] -> {R15_CEGAR_BANK.name} ({len(entries):,} cfgs)", flush=True)
        return 0
    finally:
        miner_bin.unlink(missing_ok=True)
        ver_bin.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
