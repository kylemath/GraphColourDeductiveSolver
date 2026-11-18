#!/usr/bin/env python3
"""Test joint simultaneous replacement of 3+3 split ledgers with w=6 single-spoke rules at 588 configs."""
import collections as C
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
from parts import parse

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
SWEEP_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fast_ledger_sweep"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
LEDGER_META = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json"
SPLIT_RES = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/split_results.jsonl"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure"


def mirror_slots(slots):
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


def rotate_to_target(canon_slots, tgt_idx):
    h = len(canon_slots)
    r = (tgt_idx - 2) % h
    return tuple(canon_slots[r:] + canon_slots[:r])


def clean_slots(slots):
    out = []
    for sp_lo, sp_hi, h_lo, h_hi, fans in slots:
        out.append((int(sp_lo), int(sp_hi), int(h_lo), int(h_hi), tuple((int(a), int(b)) for a, b in fans)))
    return tuple(out)


def format_part(tag, hub, w, slots):
    toks = [tag, str(hub), str(w)]
    for sp_lo, sp_hi, h_lo, h_hi, fans in slots:
        toks.extend([str(sp_lo), str(sp_hi), str(h_lo), str(h_hi), str(len(fans))])
        for flo, fhi in fans:
            toks.extend([str(flo), str(fhi)])
    return " ".join(toks)


def main():
    sc, P = parse(RULES_588)
    tag_to_idx = {p["tag"]: i for i, p in enumerate(P)}
    ledgers = json.load(open(LEDGER_META))
    rows = [json.loads(l) for l in open(SPLIT_RES) if l.strip()]

    by_lid = C.defaultdict(dict)
    for r in rows:
        m = re.search(r"_L(\d+)", r["label"])
        lid = int(m.group(1))
        by_lid[lid][r["label"]] = r

    # Collect passing w=6 single-spoke choices for each split ledger
    split_ledgers = [L for L in ledgers if len(L["orig_weights"]) > 1]
    mc6_choices = {}  # lid -> list of (s, add_lines_mc, add_lines_sym_chiral)
    chiral6_choices = {}  # lid -> list of (lbl, add_line)

    for L in split_ledgers:
        lid = L["id"]
        h = L["hub"]
        c_slots = clean_slots(L["canon_slots"])
        res = by_lid[lid]
        if L["is_sym"]:
            # Symmetric split ledgers: L026, L118, L164
            opts = []
            for k, v in sorted(res.items()):
                if k.startswith("sym_chiral_") and v["status"] == "PASS":
                    s = int(k.split("_s")[-1])
                    rot_s = rotate_to_target(c_slots, s)
                    line1 = format_part(f"SYM6_L{lid}_s{s}", h, 6, rot_s)
                    opts.append((s, [line1]))
            mc6_choices[lid] = opts
            chiral6_choices[lid] = opts
        else:
            opts_mc = []
            for k, v in sorted(res.items()):
                if k.startswith("asym_mc6_") and v["status"] == "PASS":
                    m = re.search(r"_s(\d+)_", k)
                    s = int(m.group(1))
                    rot_s = rotate_to_target(c_slots, s)
                    m_s = mirror_slots(rot_s)
                    l1 = format_part(f"MC6_L{lid}_s{s}", h, 6, rot_s)
                    l2 = format_part(f"MC6_L{lid}_s{s}m", h, 6, m_s)
                    # Prefer original split spokes first
                    is_orig = 0 if k.endswith("_orig") else 1
                    opts_mc.append(((is_orig, s), [l1, l2]))
            opts_mc.sort(key=lambda x: x[0])
            if opts_mc:
                mc6_choices[lid] = [(s, lines) for (_, s), lines in opts_mc]

            opts_ch = []
            for k, v in sorted(res.items()):
                if k.startswith("asym_chiral6_") and v["status"] == "PASS":
                    m = re.search(r"asym_chiral6_(pos|mir)_L\d+_s(\d+)", k)
                    pm, s = m.group(1), int(m.group(2))
                    rot_s = rotate_to_target(c_slots, s)
                    m_s = mirror_slots(rot_s)
                    slots_use = rot_s if pm == "pos" else m_s
                    l1 = format_part(f"CH6_{pm}_L{lid}_s{s}", h, 6, slots_use)
                    opts_ch.append((f"{pm}_s{s}", [l1]))
            if opts_ch:
                chiral6_choices[lid] = opts_ch

    print(f"Split ledgers with >=1 passing w=6 choice (sym_chiral + asym_mc6): {len(mc6_choices)}/75")
    print(f"Split ledgers with >=1 passing 1-part chiral w=6 choice: {len(chiral6_choices)}/75")

    # Test 1: Apply ALL 72 passing (69 asym_mc6 + 3 sym_chiral) simultaneously!
    all_drops = []
    all_adds = []
    for lid, opts in sorted(mc6_choices.items()):
        L = ledgers[lid]
        all_drops.extend(tag_to_idx[t] for t in L["orig_tags"])
        all_adds.extend(opts[0][1])

    # Also test applying only the 69 asym_mc6 (strictly mirror-closed) + deduplicating L026, L118
    mc_only_drops = []
    mc_only_adds = []
    for lid, opts in sorted(mc6_choices.items()):
        L = ledgers[lid]
        mc_only_drops.extend(tag_to_idx[t] for t in L["orig_tags"])
        if L["is_sym"]:
            # Dedup to 2 parts of w=3
            c_slots = clean_slots(L["canon_slots"])
            s0 = sorted(int(k) for k in L["orig_weights"].keys())[0]
            rot_s0 = rotate_to_target(c_slots, s0)
            m_s0 = mirror_slots(rot_s0)
            mc_only_adds.append(format_part(f"RAC33_L{lid}a", L["hub"], 3, rot_s0))
            mc_only_adds.append(format_part(f"RAC33_L{lid}b", L["hub"], 3, m_s0))
        else:
            mc_only_adds.extend(opts[0][1])

    # Test 2: Apply ALL 65 passing 1-part chiral w=6 choices simultaneously!
    ch_drops = []
    ch_adds = []
    for lid, opts in sorted(chiral6_choices.items()):
        L = ledgers[lid]
        ch_drops.extend(tag_to_idx[t] for t in L["orig_tags"])
        ch_adds.extend(opts[0][1])

    cases_path = os.path.join(OUT_DIR, "joint_test_cases.txt")
    out_jsonl = os.path.join(OUT_DIR, "joint_test_results.jsonl")
    test_cases = [
        ("joint_72_symchiral_asymmc6", 1, all_drops, all_adds),
        ("joint_69_asymmc6_symrac33", 1, mc_only_drops, mc_only_adds),
        ("joint_65_all_chiral6_1part", 1, ch_drops, ch_adds),
    ]
    with open(cases_path, "w") as f:
        f.write(f"CASES {len(test_cases)}\n")
        for label, mult, drops, adds in test_cases:
            drop_str = " ".join(str(x) for x in drops)
            f.write(f"CASE {label} {mult} {len(drops)} {drop_str} {len(adds)}\n")
            for a in adds:
                f.write(a + "\n")

    cmd = [
        SWEEP_BIN,
        "--pool", POOL_TXT,
        "--rules", RULES_588,
        "--active", ACTIVE_588,
        "--cache", f"{BEAT_DIR}/data/word_embs_cache_v1.bin",
        "--cases", cases_path,
        "--out", out_jsonl,
        "--mono",
        "--threads", "8",
    ]
    subprocess.run(cmd, check=True)
    for l in open(out_jsonl):
        print(l.strip())


if __name__ == "__main__":
    main()
