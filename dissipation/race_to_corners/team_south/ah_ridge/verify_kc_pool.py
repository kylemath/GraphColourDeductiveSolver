#!/usr/bin/env python3
"""Run kc on all ring <= 14 configurations in pool_configs.json in parallel."""
import concurrent.futures
import json
import os
import re
import subprocess
import time

POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge"


def run_kc_chunk(chunk):
    lines = "\n".join(c["kc_line"] for c in chunk) + "\n"
    p = subprocess.run([KC_BIN], input=lines, text=True, capture_output=True)
    res = []
    out_lines = p.stdout.strip().splitlines()
    assert len(out_lines) == len(chunk), f"len mismatch {len(out_lines)} vs {len(chunk)}"
    for c, line in zip(chunk, out_lines):
        m_d = re.search(r"D=(true|false)", line)
        m_cl = re.search(r"classes=(\d+)", line)
        m_ext = re.search(r"ext=(\d+)", line)
        m_rch = re.search(r"reached=(\d+)", line)
        m_pas = re.search(r"passes=(\d+)", line)
        res.append({
            "id": c["id"],
            "name": c["name"],
            "ring": c["ring"],
            "m": c["m"],
            "tier": c.get("tier"),
            "kind": c.get("kind"),
            "source": c.get("source"),
            "d_reducible": (m_d.group(1) == "true") if m_d else False,
            "classes": int(m_cl.group(1)) if m_cl else 0,
            "ext": int(m_ext.group(1)) if m_ext else 0,
            "reached": int(m_rch.group(1)) if m_rch else 0,
            "passes": int(m_pas.group(1)) if m_pas else 0,
            "kc_out": line,
        })
    return res


def main():
    t0 = time.time()
    with open(POOL_JSON) as f:
        cfgs = json.load(f)["configs"]
    ring14 = [c for c in cfgs if c["ring"] <= 14]
    chunk_size = 50
    chunks = [ring14[i:i + chunk_size] for i in range(0, len(ring14), chunk_size)]
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        for r in ex.map(run_kc_chunk, chunks):
            results.extend(r)
    results.sort(key=lambda x: x["id"])
    dt = time.time() - t0
    rsst_ids = [r["id"] for r in results if r["id"] < 633]
    ext_d = [r["id"] for r in results if r["id"] >= 633 and r["d_reducible"]]
    all_d = [r["id"] for r in results if r["d_reducible"]]
    out_path = os.path.join(OUT_DIR, "kc_pool_ring14.json")
    with open(out_path, "w") as f:
        json.dump({
            "elapsed_s": round(dt, 2),
            "total_ring14": len(results),
            "total_d_reducible": len(all_d),
            "rsst_count": len(rsst_ids),
            "ext_d_reducible_count": len(ext_d),
            "ext_d_reducible_ids": ext_d,
            "results": results,
        }, f)
    print(f"Done in {dt:.2f}s: ring<=14={len(results)}, D=true={len(all_d)} (ext_D={len(ext_d)}, rsst={len(rsst_ids)})")


if __name__ == "__main__":
    main()
