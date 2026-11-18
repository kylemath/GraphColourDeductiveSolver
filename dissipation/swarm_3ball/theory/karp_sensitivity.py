"""Measure Karp 9+ tail sensitivity and Window3Ball Karp limits."""
import subprocess
import re
import json
import os

FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/theory"

def run_karp_only(rules_path, active_path=ACTIVE_588):
    cmd = [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path, "--mode", "degs", "--degs", "5", "--threads", "4"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    kline = [l for l in (p.stdout + p.stderr).splitlines() if "[KARP]" in l or "FAIL" in l]
    return p.returncode, kline

def main():
    lines = open(RULES_588).read().splitlines()
    hdr = lines[:2]
    parts = lines[2:]
    rsst = [l for l in parts if l.startswith("drule")]
    st = [l for l in parts if l.startswith("ST")]
    sp = [l for l in parts if l.startswith("SP_")]
    print(f"588 rules: total={len(parts)}, drule={len(rsst)}, ST={len(st)}, SP={len(sp)}")

    variants = {
        "full_604": parts,
        "no_ST_564": rsst + sp,
        "no_SP_111": rsst + st,
        "rsst_71": rsst,
    }
    for name, plist in variants.items():
        rpath = os.path.join(OUT_DIR, f"_tmp_{name}.txt")
        with open(rpath, "w") as f:
            f.write(f"SCALE 60\nPARTS {len(plist)}\n" + "\n".join(plist) + "\n")
        rc, kl = run_karp_only(rpath)
        print(f"  {name}: rc={rc} | {' | '.join(kl)}")
        os.remove(rpath)

    # Also print Karp tail_d0 table for M=60 as a function of lambda*
    print("\nKarp tail_d0 vs lambda* (at M=60):")
    for lam in [24, 30, 36, 40, 42, 45, 48, 50, 54, 57, 60]:
        if lam >= 60:
            d0 = "INF (fails)"
        else:
            d0 = (360 + (60 - lam) - 1) // (60 - lam)
        print(f"  lambda*={lam:2d}/60 ({lam/60:.2f}M) -> tail_d0 = {d0}")

if __name__ == "__main__":
    main()
