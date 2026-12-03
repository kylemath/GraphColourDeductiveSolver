#!/usr/bin/env python3
"""
Step 1a: Audit all archived sub-586 active configuration sets and rule tables in
~/GraphColouringAssorted/GraphColourScratchArchive/.
"""

import collections
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ARCHIVE = Path("/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive")
REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
OUT_DIR = REPO / "NewIdeas/active_spine/route2_sub586_extremal"

POOL_TXT = ARCHIVE / "backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
POOL_JSON = ARCHIVE / "backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
BIN_3B = ARCHIVE / "dissipation/swarm_3ball/engine/fast_compress_3b"
ENGINE_DIR = ARCHIVE / "dissipation/swarm_3ball/engine"

sys.path.insert(0, str(ENGINE_DIR))
import verify_3ball as v3b  # noqa: E402


def load_pool():
    raw = json.loads(POOL_JSON.read_text())
    cfgs = raw["configs"] if isinstance(raw, dict) else raw
    return {c["id"]: c for c in cfgs}


def load_active(path: Path):
    return sorted({int(x) for x in path.read_text().split()})


def inspect_rules(path: Path):
    try:
        scale_M, parts = v3b.load_rules_3b(str(path), allow_chiral=True)
    except Exception as e:
        return {"error": str(e)}
    mc_ok, bad_tag = v3b.check_weighted_mirror_closed_3b(parts)
    nv0 = sum(1 for p in parts if p[2] == 0)
    nv_pos = sum(1 for p in parts if p[2] > 0)
    w_pos = sum(1 for p in parts if p[3] > 0)
    w_neg = sum(1 for p in parts if p[3] < 0)
    return {
        "scale_M": scale_M,
        "parts": len(parts),
        "nv0": nv0,
        "nv_3b": nv_pos,
        "pos": w_pos,
        "neg": w_neg,
        "mirror_closed": mc_ok,
        "bad_tag": bad_tag,
    }


def run_sep_3b(rules_path: Path, active_path: Path, threads: int = 4, allow_chiral: bool = False, degs: str = None):
    with tempfile.NamedTemporaryFile(dir=str(OUT_DIR), prefix="tmp_sep_", suffix=".jsonl", delete=False) as tf:
        out_p = Path(tf.name)
    try:
        t0 = time.time()
        cmd = [
            "nice", "-n", "5",
            str(BIN_3B),
            "--pool", str(POOL_TXT),
            "--rules", str(rules_path),
            "--active", str(active_path),
            "--mode", "sep",
            "--out", str(out_p),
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
        sample_cuts = []
        distinct_words_by_deg = collections.defaultdict(set)
        if out_p.exists():
            with out_p.open() as f:
                for idx, line in enumerate(f):
                    if line.strip():
                        r = json.loads(line)
                        distinct_words_by_deg[r["d"]].add(r["link"])
                        if len(sample_cuts) < 10:
                            sample_cuts.append(r)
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
            "deg_rows": {k: v for k, v in sorted(deg_rows.items()) if v["violated"] > 0},
            "all_degs_checked": sorted(deg_rows.keys()),
            "distinct_violated_words": {k: sorted(list(v))[:10] for k, v in sorted(distinct_words_by_deg.items())},
            "distinct_violated_word_counts": {k: len(v) for k, v in sorted(distinct_words_by_deg.items())},
            "sample_cuts": sample_cuts[:5],
            "stderr": p.stderr.strip(),
        }
    finally:
        if out_p.exists():
            out_p.unlink()


def main():
    pool = load_pool()
    print(f"Loaded pool: {len(pool)} configs (RSST <633: {sum(1 for k in pool if k < 633)}, Ext >=633: {sum(1 for k in pool if k >= 633)})")

    sub = ARCHIVE / "archive/4ct_studio/sub586"
    evo = ARCHIVE / "GCOct26/team_valley/evo_568_deep"
    exp = ARCHIVE / "GCOct26/overnight_campaign/expedition_v2"
    fr = ARCHIVE / "dissipation/swarm_3ball/frontier"
    pure = ARCHIVE / "archive/4ct_studio/pure529"

    active_files = {
        "587_drop619": fr / "active_587_drop619.txt",
        "586_drop593": sub / "active_586_drop593.txt",
        "585_drop593_627": sub / "active_585_drop593_627.txt",
        "584_drop3": sub / "active_584_drop593_627_604.txt",
        "584_sk2457": sub / "active_584_sk2457.txt",
        "583_cand": pure / "candidates/cand_583.txt",
        "573_disjoint": sub / "active_573_disjoint.txt",
    }

    s587 = set(load_active(active_files["587_drop619"]))
    print("\n=== Active Configuration Sets ===")
    for name, p in active_files.items():
        ids = load_active(p)
        s = set(ids)
        ext = [i for i in ids if i >= 633]
        dropped_from_587 = sorted(s587 - s)
        added_over_587 = sorted(s - s587)
        ext_info = [(i, pool[i]["name"], f"r={pool[i]['ring']}", pool[i]["kind"]) for i in ext]
        print(f"  {name:18s}: C={len(ids):3d} (RSST={len(ids)-len(ext):3d}, Ext={len(ext):2d}) | -587={dropped_from_587} | +587={ext_info}")

    rule_candidates = [
        ("586_pb_mc_281", exp / "verified/rules_pb_c586_drop1_mc.txt", active_files["586_drop593"]),
        ("585_pb_drop2_mc", exp / "out/rules_pb_c585_drop2_mc.txt", active_files["585_drop593_627"]),
        ("585_pb_finished_mc", exp / "out/rules_pb_c585_finished_mc.txt", active_files["585_drop593_627"]),
        ("585_s420_825", sub / "rules_585_s420.txt", active_files["585_drop593_627"]),
        ("584_s420_670_on_sk2457", sub / "rules_584_s420.txt", active_files["584_sk2457"]),
        ("584_s420_670_on_drop3", sub / "rules_584_s420.txt", active_files["584_drop3"]),
        ("584_pb_sniper_ch", exp / "out/rules_pb_c584_sk2457_sniper_ch.txt", active_files["584_sk2457"]),
        ("584_ta2_drop3", exp / "out/rules_ta2_c584_drop3.txt", active_files["584_drop3"]),
        ("584_tc_drop3_box2h", exp / "out/rules_tc_c584_drop3_box2h.txt", active_files["584_drop3"]),
        ("583_surg", pure / "work/rules_surg_583.txt", active_files["583_cand"]),
        ("573_s420_756", evo / "rules_573_s420.txt", active_files["573_disjoint"]),
        ("573_surg", pure / "work/rules_surg_573.txt", pure / "candidates/cand_573.txt"),
    ]

    print("\n=== Rule Table Structural Summary ===")
    for label, rp, ap in rule_candidates:
        info = inspect_rules(rp)
        print(f"  {label:24s}: {info}")

    if "--run-sep" in sys.argv:
        targets = sys.argv[sys.argv.index("--run-sep") + 1:]
        results = {}
        for label, rp, ap in rule_candidates:
            if targets and label not in targets:
                continue
            info = inspect_rules(rp)
            allow_ch = not info["mirror_closed"]
            print(f"\n>>> Running fast_compress_3b --mode sep (threads=4) on {label} (allow_chiral={allow_ch})...", flush=True)
            res = run_sep_3b(rp, ap, threads=4, allow_chiral=allow_ch)
            print(
                f"    rc={res['rc']} | C={res['active_cfgs']} R={res['parts']} SCALE={res['scale_M']} | "
                f"violated={res['violated']} | max_cp={res['max_cp']} lambda*={res['lambda_star']} tail_d0={res['tail_d0']} | "
                f"deg_viol={res['deg_rows']} | words_by_deg={res['distinct_violated_word_counts']} ({res['elapsed_s']}s)",
                flush=True,
            )
            if res["distinct_violated_words"]:
                print(f"    violated words sample: {res['distinct_violated_words']}", flush=True)
            results[label] = res
        out_json = OUT_DIR / "archive_audit_results.json"
        existing = json.loads(out_json.read_text()) if out_json.exists() else {}
        existing.update(results)
        out_json.write_text(json.dumps(existing, indent=2))
        print(f"\nSaved audit results to {out_json}")


if __name__ == "__main__":
    main()
