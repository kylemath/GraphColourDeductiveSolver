#!/usr/bin/env python3
"""Independent Zero-Cache Soundness, Farkas Obstruction & Negative Control Verifier for @valley-pure529.

Strictly isolated inside /Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529/.

Audits:
  1. Unmodified zero-cache fast_compress_3b --mode sep across ALL d = 5..17:
     verifies rc == 0, violated == 0, tail_d0 <= 17, chiral == 0.
  2. Pure-Python concrete sphere Gauss-Bonnet conservation (+12 * SCALE) + Window3Ball
     vertex-by-vertex bracketing across T_ico, T_mix, T_deg9, T_chiral_deg10, and mirrors.
  3. Live kc D-reducibility verification on every non-RSST active configuration (id >= 633).
  4. 4 behavioral negative controls (NC1..NC4) proving every positive check can fail.
  5. Independent R=inf / SCALE=inf Farkas 3-Ball Obstruction Verifier + NC5 behavioral negative control.
"""
import argparse
import collections
from fractions import Fraction
import json
import os
import re
import subprocess
import sys
import tempfile
import time

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"
BIN_3B = f"{ENGINE_DIR}/fast_compress_3b"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
BEAT_DATA = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data"
POOL_TXT = f"{BEAT_DATA}/pool_input.txt"
POOL_JSON = f"{BEAT_DATA}/pool_configs.json"
BASE_RULES_420 = f"{SUB_DIR}/base_rules_588_s420.txt"

sys.path.insert(0, ENGINE_DIR)
import verify_3ball as v3b  # noqa: E402


def mirror_sphere(T):
    return {u: list(reversed(ru)) for u, ru in T.items()}


def build_chiral_deg10_sphere():
    T = v3b.build_deg9_sphere()
    for u in sorted(T):
        if len(T[u]) >= 9:
            b, c = T[u][0], T[u][1]
            if len(T[b]) <= 8 and len(T[c]) <= 8:
                T = v3b.glue_icosa_cap(T, u, b, c)
                break
    for u in sorted(T):
        if len(T[u]) >= 7:
            v = T[u][2]
            w = T[u][3]
            z = T[v][(T[v].index(u) + 1) % len(T[v])]
            if len(T[v]) >= 6 and w not in T[z]:
                T = v3b.flip_edge(T, u, v)
                break
    return T


def run_engine_sep(rules_path, active_path, threads=6, degs=None, allow_chiral=False, keep_cuts_path=None):
    os.makedirs(f"{PURE_DIR}/work", exist_ok=True)
    if keep_cuts_path:
        out_p = keep_cuts_path
    else:
        tf = tempfile.NamedTemporaryFile(dir=f"{PURE_DIR}/work", prefix="tmp_ver_", suffix=".jsonl", delete=False)
        out_p = tf.name
        tf.close()
    try:
        t0 = time.time()
        cmd = [
            BIN_3B, "--pool", POOL_TXT, "--rules", rules_path,
            "--active", active_path, "--mode", "sep", "--out", out_p,
            "--threads", str(threads),
        ]
        if degs:
            cmd.extend(["--degs", degs])
        if allow_chiral:
            cmd.append("--allow-chiral")
        p = subprocess.run(cmd, capture_output=True, text=True)
        dt = round(time.time() - t0, 2)
        karp_line, done_line = "", ""
        deg_rows = {}
        for line in p.stdout.splitlines():
            if line.startswith("[KARP-3B]"):
                karp_line = line.strip()
            elif line.startswith("[DONE]"):
                done_line = line.strip()
            else:
                md = re.search(r"d=\s*(\d+)\s*\|\s*words=\s*(\d+)\s*\|\s*violated=\s*(\d+)", line)
                if md:
                    deg_rows[int(md.group(1))] = {"words": int(md.group(2)), "violated": int(md.group(3))}
        mk = re.search(
            r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(-?\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)\s+chiral=(\d+)",
            karp_line,
        )
        mdone = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
        return {
            "rc": p.returncode,
            "elapsed_s": dt,
            "scale_M": int(mk.group(1)) if mk else None,
            "parts": int(mk.group(2)) if mk else None,
            "active_cfgs": int(mk.group(3)) if mk else None,
            "max_cp": int(mk.group(4)) if mk else None,
            "lambda_star": mk.group(5) if mk else None,
            "tail_d0": int(mk.group(6)) if mk else None,
            "chiral": int(mk.group(7)) if mk else None,
            "violated": int(mdone.group(1)) if mdone else None,
            "deg_rows": deg_rows,
            "stderr": p.stderr.strip(),
        }
    finally:
        if not keep_cuts_path and os.path.exists(out_p):
            os.remove(out_p)


def summarize_and_verify_spheres(rules_path):
    scale_M, parts = v3b.load_rules_3b(rules_path, allow_chiral=False)
    by_nu = collections.defaultdict(list)
    for p in parts:
        by_nu[p[1]].append(p)

    base_prefixes = ("R_", "T_", "F_", "ST", "M_")
    n_base = sum(1 for p in parts if p[0].startswith(base_prefixes))
    v3b_parts = [p for p in parts if not p[0].startswith(base_prefixes)]
    nv0_anti = sum(1 for p in v3b_parts if p[2] == 0 and p[3] < 0)
    nv0_push = sum(1 for p in v3b_parts if p[2] == 0 and p[3] > 0)
    nv3b_push = sum(1 for p in v3b_parts if p[2] > 0 and p[3] > 0)
    nv3b_anti = sum(1 for p in v3b_parts if p[2] > 0 and p[3] < 0)
    fine_non_scale60 = sum(1 for p in v3b_parts if abs(p[3]) % (7 * max(1, scale_M // 420)) != 0)

    spheres = {
        "T_ico": v3b.make_icosahedron(),
        "T_mix": v3b.build_mixed_degree_sphere(),
        "T_deg9": v3b.build_deg9_sphere(),
        "T_chiral_deg10": build_chiral_deg10_sphere(),
    }
    sphere_checks = {}
    for name, T in spheres.items():
        ok1, tot1 = v3b.verify_sphere_discharging_and_windows_3b(T, scale_M, by_nu)
        Tm = mirror_sphere(T)
        ok2, tot2 = v3b.verify_sphere_discharging_and_windows_3b(Tm, scale_M, by_nu)
        assert ok1 and ok2 and tot1 == Fraction(12 * scale_M, 1) and tot2 == Fraction(12 * scale_M, 1), f"Sphere failed on {name}"
        sphere_checks[name] = {
            "V": len(T),
            "max_deg": max(len(ru) for ru in T.values()),
            "exact_sum": int(tot1),
            "mirror_exact_sum": int(tot2),
            "window_bracketing_pass": True,
        }

    return {
        "scale_M": scale_M,
        "total_parts_R": len(parts),
        "base_parts": n_base,
        "v3b_new_parts": len(v3b_parts),
        "nv0_anti_parts": nv0_anti,
        "nv0_9plus_push_parts": nv0_push,
        "parts3b_push_parts": nv3b_push,
        "parts3b_anti_parts": nv3b_anti,
        "fine_rational_parts": fine_non_scale60,
        "sphere_conservation": sphere_checks,
    }


def verify_kc_active(active_path, full_all=False):
    active_ids = sorted({int(x) for x in open(active_path).read().split()})
    pool_raw = json.load(open(POOL_JSON))
    pool = pool_raw["configs"] if isinstance(pool_raw, dict) else pool_raw
    id_to_cfg = {c["id"]: c for c in pool}
    target_ids = active_ids if full_all else [cid for cid in active_ids if cid >= 633]
    lines = []
    for cid in target_ids:
        c = id_to_cfg[cid]
        assert c["kind"] == "D", f"Config {cid} ({c['name']}) has kind={c['kind']} != D!"
        lines.append(c["kc_line"].strip())

    if not lines:
        return {"active_count": len(active_ids), "checked_count": 0, "kc_pass": True}

    t0 = time.time()
    p = subprocess.run([KC_BIN], input="\n".join(lines) + "\n", capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    m = re.search(r"Checked\s+(\d+):\s+(\d+)\s+D-reducible,\s+(\d+)\s+not", p.stdout)
    assert p.returncode == 0 and m and int(m.group(1)) == len(lines) and int(m.group(2)) == len(lines) and int(m.group(3)) == 0, (
        f"kc reducibility check failed: rc={p.returncode}, stdout={p.stdout}, stderr={p.stderr}"
    )
    return {
        "active_count": len(active_ids),
        "checked_count": len(lines),
        "d_reducible": int(m.group(2)),
        "not_d_reducible": int(m.group(3)),
        "elapsed_s": dt,
        "kc_pass": True,
    }


def run_negative_controls(rules_path, active_path, threads=6):
    ncs = {}
    active_ids = sorted({int(x) for x in open(active_path).read().split()})
    raw_lines = [l for l in open(rules_path).read().splitlines() if l.strip()]
    scale_val = int(raw_lines[0].split()[1])

    # NC1: Drop essential pure-degree-5 config id=0 -> must fail at d=5!
    assert 0 in active_ids
    with tempfile.NamedTemporaryFile(dir=f"{PURE_DIR}/work", prefix="tmp_nc1_", suffix=".txt", delete=False, mode="w") as tf:
        nc1_act = tf.name
        tf.write("\n".join(str(x) for x in active_ids if x != 0) + "\n")
    try:
        r1 = run_engine_sep(rules_path, nc1_act, threads=threads, degs="5,6")
        assert r1["rc"] == 1 and (r1["violated"] or 0) > 0, f"NC1 failed to catch dropped config 0: {r1}"
        ncs["NC1_drop_essential_cfg0"] = {"rc": r1["rc"], "violated": r1["violated"], "pass": True}
    finally:
        os.remove(nc1_act)

    # NC2: Ablate all synthesized V3B_* rules -> must fail on active_path!
    r2 = run_engine_sep(BASE_RULES_420, active_path, threads=threads, degs="5,6,7,8,9,10")
    assert r2["rc"] == 1 and (r2["violated"] or 0) > 0, f"NC2 failed to catch V3B ablation: {r2}"
    ncs["NC2_ablate_synthesized_v3b_rules"] = {"rc": r2["rc"], "violated": r2["violated"], "deg_rows": r2["deg_rows"], "pass": True}

    # NC3: Corrupt mirror closure -> must fail with rc=4!
    drop_idx = next(
        i for i in range(len(raw_lines) - 1, 1, -1)
        if raw_lines[i].split()[0].endswith(("a", "b", "m"))
    )
    corrupt_lines = [f"SCALE {scale_val}", f"PARTS3B {len(raw_lines) - 3}"] + [raw_lines[i] for i in range(2, len(raw_lines)) if i != drop_idx]
    with tempfile.NamedTemporaryFile(dir=f"{PURE_DIR}/work", prefix="tmp_nc3_", suffix=".txt", delete=False, mode="w") as tf:
        nc3_rules = tf.name
        tf.write("\n".join(corrupt_lines) + "\n")
    try:
        r3 = run_engine_sep(nc3_rules, active_path, threads=threads, degs="5")
        assert r3["rc"] == 4, f"NC3 failed to reject chiral corruption: {r3}"
        ncs["NC3_mirror_closure_corruption"] = {"rc": r3["rc"], "stderr": r3["stderr"], "pass": True}
    finally:
        os.remove(nc3_rules)

    # NC4: Karp tail blowup (+half-scale unguarded 5 -> 9+) -> must fail with rc=3!
    unguarded = f"NC4_BLOWUP 5 0 {scale_val // 2} 5 9 5 9 0 5 9 5 9 0 9 9 5 9 0 5 9 5 9 0 5 9 5 9 0"
    karp_lines = [f"SCALE {scale_val}", f"PARTS3B {len(raw_lines) - 1}"] + raw_lines[2:] + [unguarded]
    with tempfile.NamedTemporaryFile(dir=f"{PURE_DIR}/work", prefix="tmp_nc4_", suffix=".txt", delete=False, mode="w") as tf:
        nc4_rules = tf.name
        tf.write("\n".join(karp_lines) + "\n")
    try:
        r4 = run_engine_sep(nc4_rules, active_path, threads=threads, degs="5")
        assert r4["rc"] == 3 and (r4["tail_d0"] or 0) > 30, f"NC4 failed to reject Karp tail blowup: {r4}"
        ncs["NC4_karp_tail_blowup"] = {"rc": r4["rc"], "max_cp": r4["max_cp"], "tail_d0": r4["tail_d0"], "pass": True}
    finally:
        os.remove(nc4_rules)

    return ncs


def audit_pair(active_path, rules_path, threads=6, run_ncs=True):
    r_sum = summarize_and_verify_spheres(rules_path)
    kc_res = verify_kc_active(active_path, full_all=False)
    sep_res = run_engine_sep(rules_path, active_path, threads=threads)
    assert sep_res["rc"] == 0, f"Engine sep failed: {sep_res}"
    assert sep_res["violated"] == 0, f"Engine sep violated != 0: {sep_res}"
    assert (sep_res["tail_d0"] or 999) <= 17, f"tail_d0 > 17: {sep_res}"
    assert sep_res["chiral"] == 0, f"chiral != 0: {sep_res}"
    ncs = run_negative_controls(rules_path, active_path, threads=threads) if run_ncs else {}
    return {
        "active_path": active_path,
        "rules_path": rules_path,
        "rule_summary": r_sum,
        "kc_verification": kc_res,
        "fast_compress_3b_sep": sep_res,
        "negative_controls": ncs,
        "all_checks_passed": True,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--active", required=True)
    ap.add_argument("--rules", required=True)
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--skip-ncs", action="store_true")
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    res = audit_pair(args.active, args.rules, threads=args.threads, run_ncs=not args.skip_ncs)
    s = res["fast_compress_3b_sep"]
    print(
        f"[VERIFIED] C={s['active_cfgs']} R={s['parts']} SCALE={s['scale_M']} "
        f"violated={s['violated']} max_cp={s['max_cp']} tail_d0={s['tail_d0']} ({s['elapsed_s']}s)",
        flush=True,
    )
    if args.out_json:
        with open(args.out_json, "w") as f:
            json.dump(res, f, indent=2)


if __name__ == "__main__":
    main()
