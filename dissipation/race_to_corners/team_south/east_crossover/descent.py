#!/usr/bin/env python3
"""South-East descent: fixed rules (R=604 base_rules_588_s420), prune configs C: 1400 -> ... -> 573.
Each step: profile(k-thin 1, d=5..8) -> zero-unique-killer configs -> drop batch (highest id first)
-> screen sep d=5..8 -> halve batch on violation. At milestones: full sep d=5..11 verification.
"""
import collections, json, os, shutil, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profile_prune import run_3b, load_active, save_active

D = os.path.dirname(os.path.abspath(__file__))
RULES = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/base_rules_588_s420.txt"
OUT = f"{D}/descent_r604"
MILESTONES = [1200, 1000, 900, 750, 700, 633, 588, 584, 573]
T = 10


def run(mode, act, out, degs, k_thin=1):
    return run_3b(mode, RULES, act, out, threads=T, k_thin=k_thin, degs=degs)


def main():
    cur = load_active(f"{D}/active_1400.txt")
    log = json.load(open(f"{OUT}/log.json")) if os.path.exists(f"{OUT}/log.json") else []
    ms = list(MILESTONES)
    while ms:
        goal = ms[0]
        while len(cur) > goal:
            cp = f"{OUT}/cur.txt"; save_active(cp, cur)
            pp = f"{OUT}/prof.jsonl"
            r = run("profile", cp, pp, "5,6,7,8")
            u = collections.Counter()
            for l in open(pp):
                x = json.loads(l)
                if len(x["kS"]) == 1: u[x["kS"][0]] += 1
            zero = sorted([c for c in cur if u[c] == 0], reverse=True)
            if not zero:
                print(f"STALL at C={len(cur)}", flush=True); log.append({"stall": len(cur)}); break
            n = min(len(zero), len(cur) - goal, max(1, len(zero) // 2))
            ok = False
            while n >= 1:
                drop = set(zero[:n]); new = [c for c in cur if c not in drop]
                np_ = f"{OUT}/try.txt"; save_active(np_, new)
                s = run("sep", np_, f"{OUT}/try_sep.jsonl", "5,6,7,8")
                print(f"  try drop {n} -> C={len(new)} viol={s['violated']} rc={s['rc']} ({s['elapsed_s']}s)", flush=True)
                if s["rc"] == 0 and s["violated"] == 0:
                    cur = new; ok = True; break
                n //= 2
            if not ok:
                print(f"STALL(no safe drop) at C={len(cur)}", flush=True); log.append({"stall": len(cur)}); break
        if len(cur) != goal:
            break
        cp = f"{OUT}/active_{len(cur)}.txt"; save_active(cp, cur)
        s = run("sep", cp, f"{OUT}/sep_{len(cur)}.jsonl", "5,6,7,8,9,10,11")
        print(f"MILESTONE C={len(cur)} R={s['parts']} viol={s['violated']} rc={s['rc']} tail_d0={s['tail_d0']} ({s['elapsed_s']}s)", flush=True)
        log.append({"C": len(cur), **s})
        json.dump(log, open(f"{OUT}/log.json", "w"), indent=1)
        if s["violated"] != 0:
            print("milestone failed full verification; stop", flush=True); break
        shutil.copy(RULES, f"{D}/rules_c{len(cur)}_{s['parts']}.txt")
        ms.pop(0)


main()
