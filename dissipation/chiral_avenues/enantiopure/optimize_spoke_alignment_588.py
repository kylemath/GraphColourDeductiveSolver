#!/usr/bin/env python3
"""Optimize choice of passing w=6 spoke s for each of the 72 split ledgers to maximize FABLE box-merge compression at 588 configs."""
import collections as C
import json
import os
import random
import re
import subprocess
import sys
import time

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code/fable")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge")

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import parts as parts_mod
import common, merge, rules_io
from step2_mirror_and_caveat import merge_mirror_closed
import verify_compact_4ct as v4

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
LEDGER_META = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json"
SPLIT_RES = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/split_results.jsonl"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure"


def rotate_to_target(canon_slots, tgt_idx):
    h = len(canon_slots)
    r = (tgt_idx - 2) % h
    return tuple(canon_slots[r:] + canon_slots[:r])


def clean_slots_raw(slots):
    out = []
    for sp_lo, sp_hi, h_lo, h_hi, fans in slots:
        out.append((int(sp_lo), int(sp_hi), int(h_lo), int(h_hi), tuple((int(a), int(b)) for a, b in fans)))
    return tuple(out)


def mirror_slots_raw(slots):
    n = len(slots)
    return tuple(
        (
            slots[(4 - k) % n][0],
            slots[(4 - k) % n][1],
            slots[(5 - k) % n][2],
            slots[(5 - k) % n][3],
            tuple(reversed(slots[(4 - k) % n][4])),
        )
        for k in range(n)
    )


def make_fable_part(tag, hub, w, raw_slots):
    return {"tag": tag, "pre": tag[:3], "hub": hub, "w": w, "slots": raw_slots}


def main():
    sc, P_orig = parts_mod.parse(RULES_588)
    tag_to_idx = {p["tag"]: i for i, p in enumerate(P_orig)}
    ledgers = json.load(open(LEDGER_META))
    rows = [json.loads(l) for l in open(SPLIT_RES) if l.strip()]

    by_lid = C.defaultdict(dict)
    for r in rows:
        m = re.search(r"_L(\d+)", r["label"])
        lid = int(m.group(1))
        by_lid[lid][r["label"]] = r

    split_ledgers = [L for L in ledgers if len(L["orig_weights"]) > 1]
    choices = {}  # lid -> list of (s, [fable_part, ...])
    dropped_indices = set()

    for L in split_ledgers:
        lid = L["id"]
        h = L["hub"]
        c_slots = clean_slots_raw(L["canon_slots"])
        res = by_lid[lid]
        if L["is_sym"]:
            opts = []
            for k, v in sorted(res.items()):
                if k.startswith("sym_chiral_") and v["status"] == "PASS":
                    s = int(k.split("_s")[-1])
                    rot_s = rotate_to_target(c_slots, s)
                    opts.append((s, [make_fable_part(f"SYM6_L{lid}_s{s}", h, 6, rot_s)]))
            choices[lid] = opts
            dropped_indices.update(tag_to_idx[t] for t in L["orig_tags"])
        else:
            opts = []
            for k, v in sorted(res.items()):
                if k.startswith("asym_mc6_") and v["status"] == "PASS":
                    m = re.search(r"_s(\d+)_", k)
                    s = int(m.group(1))
                    rot_s = rotate_to_target(c_slots, s)
                    m_s = mirror_slots_raw(rot_s)
                    p1 = make_fable_part(f"MC6_L{lid}_s{s}", h, 6, rot_s)
                    p2 = make_fable_part(f"MC6_L{lid}_s{s}m", h, 6, m_s)
                    is_orig = 0 if k.endswith("_orig") else 1
                    opts.append(((is_orig, s), [p1, p2]))
            opts.sort(key=lambda x: x[0])
            if opts:
                choices[lid] = [(s, ps) for (_, s), ps in opts]
                dropped_indices.update(tag_to_idx[t] for t in L["orig_tags"])

    base_P = [p for i, p in enumerate(P_orig) if i not in dropped_indices]
    multi_lids = [lid for lid, opts in sorted(choices.items()) if len(opts) > 1]
    print(f"Base fixed parts: {len(base_P)}, split ledgers with w=6 choices: {len(choices)}, multi-choice ledgers: {len(multi_lids)}")

    # Coordinate descent to minimize merge.reduce count
    cur_sel = {lid: 0 for lid in choices}

    def build_P(sel):
        P = list(base_P)
        for lid, idx in sorted(sel.items()):
            P.extend(choices[lid][idx][1])
        return P

    def eval_sel(sel, n_seeds=8):
        P = build_P(sel)
        best = 10**9
        for s in range(n_seeds):
            _, W = merge.reduce(P, s)
            if len(W) < best:
                best = len(W)
        return best

    cur_val = eval_sel(cur_sel, n_seeds=8)
    print(f"Initial spoke selection FABLE unrestricted count: {cur_val}")

    for rnd in range(1, 5):
        improved = False
        for lid in multi_lids:
            best_idx = cur_sel[lid]
            for idx in range(len(choices[lid])):
                if idx == cur_sel[lid]:
                    continue
                cur_sel[lid] = idx
                v = eval_sel(cur_sel, n_seeds=6)
                if v < cur_val:
                    cur_val = v
                    best_idx = idx
                    improved = True
                    print(f"  [rnd {rnd}] L{lid} -> choice {idx} (spoke s={choices[lid][idx][0]}): fable_u = {cur_val}", flush=True)
            cur_sel[lid] = best_idx
        if not improved:
            break

    # Final evaluation across 64 seeds
    P_opt = build_P(cur_sel)
    best_u = None
    for s in range(64):
        _, W = merge.reduce(P_opt, s)
        if best_u is None or len(W) < len(best_u):
            best_u = W
    best_mc = None
    for s in range(64):
        W = merge_mirror_closed(P_opt, s)
        if best_mc is None or len(W) < len(best_mc):
            best_mc = W
    print(f"Final spoke-aligned P_opt={len(P_opt)} parts -> fable_mc={len(best_mc)}, fable_u={len(best_u)}")

    # Export P_opt and best_u and verify with fast_compress --mode sep on both R and mirror(R)
    W_raw = {}
    raw_list = []
    for p in P_opt:
        raw_list.append((p["tag"], p["hub"], p["w"], rules_io.clean_slots(common.norm(p)[1])))
    opt_raw_path = f"{OUT_DIR}/spoke_aligned_459_rules.txt"
    rules_io.export_txt(raw_list, sc, opt_raw_path)

    u_list = rules_io.parts_dict_to_list(best_u, "SAU")
    opt_u_path = f"{OUT_DIR}/spoke_aligned_fable_u_{len(u_list)}_rules.txt"
    rules_io.export_txt(u_list, sc, opt_u_path)

    # Also build strictly mirror-closed version (replacing SYM6 on L26, L118, L164 with 2-part RAC33)
    P_opt_mc = list(base_P)
    for lid, idx in sorted(cur_sel.items()):
        L = ledgers[lid]
        if L["is_sym"]:
            c_slots = clean_slots_raw(L["canon_slots"])
            s0 = sorted(int(k) for k in L["orig_weights"].keys())[0]
            rot_s0 = rotate_to_target(c_slots, s0)
            m_s0 = mirror_slots_raw(rot_s0)
            P_opt_mc.append(make_fable_part(f"RAC33_L{lid}a", L["hub"], 3, rot_s0))
            P_opt_mc.append(make_fable_part(f"RAC33_L{lid}b", L["hub"], 3, m_s0))
        else:
            P_opt_mc.extend(choices[lid][idx][1])
    best_mc_strict = None
    for s in range(64):
        W = merge_mirror_closed(P_opt_mc, s)
        if best_mc_strict is None or len(W) < len(best_mc_strict):
            best_mc_strict = W
    mc_strict_list = rules_io.parts_dict_to_list(best_mc_strict, "SAMC")
    opt_mc_path = f"{OUT_DIR}/spoke_aligned_fable_mc_{len(mc_strict_list)}_rules.txt"
    rules_io.export_txt(mc_strict_list, sc, opt_mc_path)
    print(f"Strictly mirror-closed spoke-aligned P_opt_mc={len(P_opt_mc)} -> fable_mc={len(mc_strict_list)}")

    json.dump({str(k): choices[k][v][0] for k, v in cur_sel.items()}, open(f"{OUT_DIR}/spoke_aligned_choices.json", "w"), indent=2)


if __name__ == "__main__":
    main()
