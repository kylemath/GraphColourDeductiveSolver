#!/usr/bin/env python3
"""Test eliminating 3+3 splits across all 75 split SP ledgers in synth_rules_588.txt.

Tests both:
1. Mirror-closed single-spoke tie-breaking (2 parts of w=6 instead of 4 parts of w=3) on each eligible spoke of the 72 asymmetric split ledgers.
2. Enantiopure chiral tie-breaking (1 part of w=6 instead of 2/4 parts of w=3) on the 3 reflection-symmetric split ledgers (L026, L118, L164) and on the 72 asymmetric split ledgers.
"""
import collections as C
import json
import os
import subprocess
import sys

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
from parts import parse

RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
LEDGER_META = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/ledger_meta.json"
SWEEP_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track2_overflow/fast_ledger_sweep"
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

    split_ledgers = [L for L in ledgers if len(L["orig_weights"]) > 1]
    print(f"Total ledgers: {len(ledgers)}, Split ledgers: {len(split_ledgers)}")

    cases = []
    for L in split_ledgers:
        lid = L["id"]
        h = L["hub"]
        c_slots = clean_slots(L["canon_slots"])
        drop_idxs = [tag_to_idx[t] for t in L["orig_tags"]]
        orig_spokes = sorted(int(k) for k in L["orig_weights"].keys())
        elig_spokes = sorted(int(e["spoke"]) for e in L["elig"])

        # For reflection-symmetric split ledgers (L026, L118, L164):
        # Test enantiopure chiral tie-break: 1 part of weight 6 on s1 (and 1 part of weight 6 on s2 = refl(s1))
        if L["is_sym"]:
            for s in orig_spokes:
                rot_s = rotate_to_target(c_slots, s)
                p_line = format_part(f"CHIRAL_L{lid}_s{s}", h, 6, rot_s)
                cases.append((f"sym_chiral_L{lid}_s{s}", 1, drop_idxs, [p_line]))
            # Also test deduplicated racemic 3+3 (2 parts of w=3 instead of 4 duplicate parts on L026, L118)
            s0 = orig_spokes[0]
            rot_s0 = rotate_to_target(c_slots, s0)
            m_s0 = mirror_slots(rot_s0)
            cases.append((
                f"sym_racemic33_L{lid}",
                1,
                drop_idxs,
                [
                    format_part(f"RAC33_L{lid}a", h, 3, rot_s0),
                    format_part(f"RAC33_L{lid}b", h, 3, m_s0),
                ],
            ))
        else:
            # Asymmetric split ledger:
            # 1. Test mirror-closed single-spoke w=6 on each of the two original split spokes (and any other elig spoke)
            for s in elig_spokes:
                rot_s = rotate_to_target(c_slots, s)
                m_s = mirror_slots(rot_s)
                tag_kind = "orig" if s in orig_spokes else "other"
                cases.append((
                    f"asym_mc6_L{lid}_s{s}_{tag_kind}",
                    1,
                    drop_idxs,
                    [
                        format_part(f"MC6_L{lid}_s{s}", h, 6, rot_s),
                        format_part(f"MC6_L{lid}_s{s}m", h, 6, m_s),
                    ],
                ))
            # 2. Test enantiopure chiral single-part w=6 (only rot_s or only m_s, 1 part instead of 4!) on orig_spokes
            for s in orig_spokes:
                rot_s = rotate_to_target(c_slots, s)
                m_s = mirror_slots(rot_s)
                cases.append((
                    f"asym_chiral6_pos_L{lid}_s{s}",
                    1,
                    drop_idxs,
                    [format_part(f"CH6P_L{lid}_s{s}", h, 6, rot_s)],
                ))
                cases.append((
                    f"asym_chiral6_mir_L{lid}_s{s}",
                    1,
                    drop_idxs,
                    [format_part(f"CH6M_L{lid}_s{s}m", h, 6, m_s)],
                ))
            # 3. Test enantiopure chiral 3+3 (dropping the mirror pair of the 3+3 split, i.e. 2 parts instead of 4)
            s1, s2 = orig_spokes[0], orig_spokes[1]
            rot_1 = rotate_to_target(c_slots, s1)
            rot_2 = rotate_to_target(c_slots, s2)
            m_1 = mirror_slots(rot_1)
            m_2 = mirror_slots(rot_2)
            cases.append((
                f"asym_chiral33_pos_L{lid}",
                1,
                drop_idxs,
                [
                    format_part(f"CH33P_L{lid}_1", h, 3, rot_1),
                    format_part(f"CH33P_L{lid}_2", h, 3, rot_2),
                ],
            ))
            cases.append((
                f"asym_chiral33_mir_L{lid}",
                1,
                drop_idxs,
                [
                    format_part(f"CH33M_L{lid}_1m", h, 3, m_1),
                    format_part(f"CH33M_L{lid}_2m", h, 3, m_2),
                ],
            ))

    cases_path = os.path.join(OUT_DIR, "split_cases.txt")
    out_jsonl = os.path.join(OUT_DIR, "split_results.jsonl")
    with open(cases_path, "w") as f:
        f.write(f"CASES {len(cases)}\n")
        for label, mult, drops, adds in cases:
            drop_str = " ".join(str(x) for x in drops)
            f.write(f"CASE {label} {mult} {len(drops)} {drop_str} {len(adds)}\n")
            for a in adds:
                f.write(a + "\n")
    print(f"Wrote {len(cases)} test cases to {cases_path}")

    BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
    cmd = [
        SWEEP_BIN,
        "--pool", f"{BEAT_DIR}/data/pool_input.txt",
        "--rules", RULES_588,
        "--active", "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt",
        "--cache", f"{BEAT_DIR}/data/word_embs_cache_v1.bin",
        "--cases", cases_path,
        "--out", out_jsonl,
        "--mono",
        "--stop-on-case",
        "--threads", "8",
    ]
    subprocess.run(cmd, check=True)


if __name__ == "__main__":
    main()
