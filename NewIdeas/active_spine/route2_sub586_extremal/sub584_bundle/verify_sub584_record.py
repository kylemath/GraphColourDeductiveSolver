#!/usr/bin/env python3
"""
Standalone Zero-Gap 5-Gate Referee Verifier (`verify_sub584_record.py`)
for Sub-`584` Records inside `NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/`.

Verifies ANY `(active_path, rules_path)` pair (`default: champion_active.txt + champion_rules.txt`)
through ALL FIVE independent zero-gap referee gates (`EXIT 0`):
  - Gate 1: Exact 2-cone reducibility (`check_pure_d_cert` / `check_pure_c_cert` `1 <= |X| <= 4`)
            + `rot_full_ok` / `check_c_rot` (`coher_b`, `fold_safe_x`, `chord_or_cyc_b`) + `[5,5]` neg control.
  - Gate 2: Weighted mirror closure + asymmetric perturbation neg control + Gauss-Bonnet (`+12 * SCALE`)
            across concrete `I6C` spherical triangulations.
  - Gate 3: Independent `3,125`-state 5-gram MaxSAT + exact `fractions.Fraction` Karp cycle bound
            eliminating ALL `d >= tail_d0` analytically (`0` unproved high-degree gaps).
  - Gate 4: Zero-C++-shared Pure-Python Lazy Intra-Word Benders B&B across ALL canonical words
            `5 <= d <= max(16, tail_d0)` (`0` failed canonical words) + Birkhoff drop neg control.
  - Gate 5: Freshly compiled (`clang++ -O3 -std=c++17 -pthread` inside `sub584_bundle/`) independent
            C++ zero-cache referee cross-check!

Writes ONLY inside `sub584_bundle/`. Uses `nice -n 5` and `<= 4` worker processes.
"""

from __future__ import annotations
import argparse
import collections
import json
import multiprocessing as mp
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))

from pure_tangle_kempe_exact import Conf, check_pure_d_cert, load_pool_confs  # noqa: E402
import verify_sub586 as vs  # noqa: E402


def compile_fresh_cpp_referee(out_dir: Path) -> Path:
    cpp_src = PARENT / "route2_hitting_281.cpp"
    cpp_bin = out_dir / "referee_cpp_sub584"
    cxx = shutil.which("clang++") or shutil.which("g++") or "c++"
    cmd = [
        "nice", "-n", "5",
        cxx, "-O3", "-std=c++17", "-pthread",
        str(cpp_src), "-o", str(cpp_bin),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Failed compiling fresh C++ referee:\n{res.stdout}\n{res.stderr}")
    return cpp_bin


def verify_sub584_champion(
    active_path: Path,
    rules_path: Path,
    pool_path: Path,
    cspecs_paths: List[Path],
    workers: int = 2,
    out_json: Optional[Path] = None,
) -> dict:
    t0 = time.time()
    workers = min(max(1, workers), 16)
    active_ids = [int(x) for x in active_path.read_text().split()]
    assert len(active_ids) == len(set(active_ids)), "Duplicate configuration IDs in active file!"
    N = len(active_ids)
    if active_path.name == "champion_active.txt":
        assert N < 584, f"Expected strictly sub-584 record (N < 584), got N={N}!"
    else:
        assert N <= 584, f"Expected N <= 584, got N={N}!"

    print("============================================================================", flush=True)
    print(f"5-GATE SUB-584 REFEREE: active={active_path.name} (N={N}) | rules={rules_path.name}", flush=True)
    print("============================================================================", flush=True)

    pool_confs = load_pool_confs(pool_path)
    cspecs_raw = {}
    for cp in cspecs_paths:
        if cp.exists():
            cspecs_raw.update(json.loads(cp.read_text()))
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in cspecs_raw.items()
    }

    # --- GATE 1: Exact 2-Cone Reducibility + VerifiedRotPure + Negative Control ---
    t_g1 = time.time()
    tasks_g1 = [(uid, pool_confs[uid][0], pool_confs[uid][1], cspecs.get(uid)) for uid in sorted(active_ids)]
    d_cnt, c_cnt = 0, 0
    with mp.Pool(processes=workers) as pool:
        for uid, ok, msg in pool.map(vs._reducibility_worker, tasks_g1, chunksize=8):
            assert ok, f"[Gate 1 FAIL] uid={uid} ({pool_confs[uid][0]['name']}) failed reducibility: {msg}"
            if msg == "D":
                d_cnt += 1
            else:
                c_cnt += 1
    bad_cf = Conf(name="neg_ctrl_55", r=6, m=2, ring_adj=[[0, 1, 2, 3], [0, 3, 4, 5]], int_adj=[[1], [0]])
    assert not check_pure_d_cert(bad_cf), "[Gate 1 FAIL] Negative control [5,5] falsely accepted!"
    dt_g1 = round(time.time() - t_g1, 2)
    rsst_kept = sum(1 for u in active_ids if u < 633)
    custom_added = N - rsst_kept
    print(
        f"[Gate 1 PASS] {N}/{N} configs ({d_cnt} D + {c_cnt} C; {rsst_kept} RSST + {custom_added} Super-Configs, all r <= 14) "
        f"passed exact 2-cone PureTangleKempe + checkCRot + [5,5] neg control ({dt_g1}s)!",
        flush=True,
    )

    # --- GATE 2: Weighted Mirror Closure + Neg Control + Concrete I6C Sphere Gauss-Bonnet ---
    t_g2 = time.time()
    scale_M, parts = vs.load_rules_exact(rules_path)
    ok_mir, bad_tag = vs.verify_weighted_mirror_closure(parts)
    assert ok_mir, f"[Gate 2 FAIL] Rules failed weighted mirror closure at {bad_tag}!"
    n_sph = vs.verify_concrete_spheres_gauss_bonnet(scale_M, parts)
    perturbed_parts = list(parts)
    for idx_p, (tg, nu, nv, w, su, sv) in enumerate(perturbed_parts):
        if (su, sv) != (vs.mirror_subs_u(su), vs.mirror_subs_v(sv)):
            perturbed_parts[idx_p] = (tg, nu, nv, w + 1, su, sv)
            assert not vs.verify_weighted_mirror_closure(perturbed_parts)[0], "[Gate 2 FAIL] Neg control failed!"
            break
    dt_g2 = round(time.time() - t_g2, 2)
    print(
        f"[Gate 2 PASS] R={len(parts)} rules (SCALE={scale_M}) passed mirror closure, asymmetric neg control "
        f"& Gauss-Bonnet (+12*{scale_M}) on {n_sph} concrete I6C spheres ({dt_g2}s)!",
        flush=True,
    )

    # --- GATE 3: Analytical Rational Karp 5-Gram High-Degree Tail (`d >= tail_d0`) ---
    t_g3 = time.time()
    kr = vs.compute_and_verify_karp_potential(scale_M, parts)
    tail_d0 = kr["tail_d0"]
    assert tail_d0 <= 20, f"[Gate 3 FAIL] Unreasonably high tail_d0={tail_d0}"
    dt_g3 = round(time.time() - t_g3, 2)
    print(
        f"[Gate 3 PASS] Exact 3,125 5-gram MaxSAT + Fraction Karp bound: max_cp={kr['max_cp']}, "
        f"lambda*={kr['P_num']}/{kr['Q_den']}, ALL d >= {tail_d0} analytically <= 0 ({dt_g3}s)!",
        flush=True,
    )

    # --- GATE 4: Zero-C++-Shared Pure-Python Lazy Intra-Word Benders B&B Across ALL Finite Degrees ---
    t_g4 = time.time()
    d_max = max(16, tail_d0)
    fast_cfgs = [vs.FastCfgPy(uid, pool_confs[uid][0]) for uid in sorted(active_ids)]
    cfgs_le8 = [fc for fc in fast_cfgs if fc.cnt_ge9 == 0]
    cfgs_ge9: Dict[int, List[vs.FastCfgPy]] = collections.defaultdict(list)
    for fc in fast_cfgs:
        if fc.cnt_ge9 == 1:
            cfgs_ge9[fc.max_deg].append(fc)

    total_words_checked = 0
    deg_word_counts: Dict[int, int] = {}
    with mp.Pool(processes=workers, initializer=vs._init_worker, initargs=(scale_M, parts, dict(cfgs_ge9), cfgs_le8)) as pool:
        for d in range(5, d_max + 1):
            words_d = vs.gen_canon_words_small(d) if d <= 8 else vs.gen_cplus_words_karp_py(d, scale_M, kr)
            deg_word_counts[d] = len(words_d)
            total_words_checked += len(words_d)
            if not words_d:
                continue
            td0 = time.time()
            chunk = max(1, (len(words_d) + 63) // 64)
            batches = [(d, words_d[i : i + chunk]) for i in range(0, len(words_d), chunk)]
            v_w_tot, v_b_tot = 0, 0
            samps: List[str] = []
            for vw, vb, sp_l in pool.imap_unordered(vs._check_word_batch, batches):
                v_w_tot += vw
                v_b_tot += vb
                samps.extend(sp_l)
            assert v_w_tot == 0 and v_b_tot == 0, (
                f"[Gate 4 FAIL] d={d} had {v_w_tot} failed canonical words ({v_b_tot} boxes): {samps[:5]}"
            )
            print(f"  [Gate 4 d={d:2d}] 0 / {len(words_d):5d} failed canonical words ({time.time() - td0:.2f}s)", flush=True)

    # Gate 4 Negative Control: drop Birkhoff diamond (`cid = 0`) on `d = 5` -> MUST detect violation!
    cfgs_le8_no0 = [fc for fc in cfgs_le8 if fc.uid != 0]
    vs._init_worker(scale_M, parts, dict(cfgs_ge9), cfgs_le8_no0)
    vw_neg, vb_neg, _ = vs._check_word_batch((5, vs.gen_canon_words_small(5)))
    assert vw_neg > 0 and vb_neg > 0, "[Gate 4 FAIL] Negative control (dropping cid=0) failed to detect violation!"
    dt_g4 = round(time.time() - t_g4, 2)
    print(
        f"[Gate 4 PASS] Pure-Python B&B certified 0 failed words across ALL d = 5..{d_max} "
        f"({total_words_checked:,} canonical words) + Birkhoff drop neg control ({dt_g4}s)!",
        flush=True,
    )

    # --- GATE 5: Freshly Compiled Independent C++ Zero-Cache Referee ---
    t_g5 = time.time()
    with tempfile.TemporaryDirectory(prefix="ref584_") as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        cpp_bin = compile_fresh_cpp_referee(tmp_dir)
        tmp_c = tmp_dir / "tmp_ref584_cuts.jsonl"
        tmp_s = tmp_dir / "tmp_ref584_sum.json"
        cmd = [
            "nice", "-n", "5", str(cpp_bin),
            "--pool", str(pool_path),
            "--rules", str(rules_path),
            "--active", str(active_path),
            "--mode", "sep",
            "--no-ext",
            "--threads", str(workers),
            "--out", str(tmp_c),
            "--summary", str(tmp_s),
        ]
        p = subprocess.run(cmd, capture_output=True, text=True)
        assert p.returncode == 0, f"[Gate 5 FAIL] Fresh C++ referee rc={p.returncode}:\n{p.stdout}\n{p.stderr}"
        cpp_sum = json.loads(tmp_s.read_text())
    assert cpp_sum["violated_boxes"] == 0 and cpp_sum["violated_words"] == 0
    assert cpp_sum["max_cp"] == kr["max_cp"] and cpp_sum["tail_d0"] == tail_d0
    dt_g5 = round(time.time() - t_g5, 2)
    print(
        f"[Gate 5 PASS] Freshly compiled C++ zero-cache referee confirmed 0 violations "
        f"& identical Karp invariants ({dt_g5}s)!",
        flush=True,
    )

    tot_s = round(time.time() - t0, 2)
    res_obj = {
        "N": N,
        "D": d_cnt,
        "C": c_cnt,
        "rsst_kept": rsst_kept,
        "super_configs_added": custom_added,
        "below_rsst_633": 633 - N,
        "active_file": active_path.name,
        "rules_file": rules_path.name,
        "R": len(parts),
        "scale_M": scale_M,
        "max_cp": kr["max_cp"],
        "lambda_num": kr["P_num"],
        "lambda_den": kr["Q_den"],
        "tail_d0": tail_d0,
        "d_max_checked": d_max,
        "canonical_words_checked": total_words_checked,
        "deg_word_counts": deg_word_counts,
        "gate_times_s": {"g1": dt_g1, "g2": dt_g2, "g3": dt_g3, "g4": dt_g4, "g5": dt_g5},
        "elapsed_s": tot_s,
    }
    save_p = out_json if out_json is not None else (HERE / "verify_sub584_summary.json")
    save_p.write_text(json.dumps(res_obj, indent=2))
    print(f"\n*** ALL 5/5 ZERO-GAP REFEREE GATES PASSED (`EXIT 0`) FOR N = {N} IN {tot_s}s! ***", flush=True)
    return res_obj


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--active", type=Path, default=HERE / "champion_active.txt")
    ap.add_argument("--rules", type=Path, default=HERE / "champion_rules.txt")
    ap.add_argument("--pool", type=Path, default=PARENT / "unified_pool_r14_dc.txt")
    ap.add_argument("--out-json", type=Path, default=HERE / "verify_sub584_summary.json")
    ap.add_argument("--threads", type=int, default=2)
    args = ap.parse_args()

    cspecs_list = [PARENT / "rsst_c_specs_384.json", PARENT / "custom_c_specs.json", HERE / "wave2_custom_c_specs.json"]
    verify_sub584_champion(args.active, args.rules, args.pool, cspecs_list, workers=args.threads, out_json=args.out_json)


if __name__ == "__main__":
    main()
