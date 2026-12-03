#!/usr/bin/env python3
"""
Prefix-tree shard generator for pure-kernel (`by decide +kernel`, `0 native_decide`)
Signed Circular FST DP proofs (`SignedH9DP586`) over the `586`-config / `rules281` system.

For each requested degree `d`, emits:
  - `SignedH9Deg{d:02d}Base.lean` (pre-normalized Nat literal rule tables + `cid_asc`-sorted
    `topoEmbs` + `embs` + `embEntries` + `outPos_ok`, `outNegClq_ok`, `posTbl_ok`, `negTbl_ok`, `ok_embs`)
  - `SignedH9Deg{d:02d}_{0..K-1}.lean` (load-balanced prefix-tree leaf shards by exact B&B node cost;
    all pruned leaves packed into `pruned_ok` in shard 0)
  - `SignedH9Deg{d:02d}.lean` (O(1) reassembly via `enumDegSignedDPAux_of_vals` +
    `enumTryValSigned_of_cont`, exporting `ok_dp` and `#print axioms ok_dp`).
"""

from __future__ import annotations
import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

OUT_DIR = Path(__file__).resolve().parent
REPO_ROOT = OUT_DIR.parent.parent.parent
sys.path.insert(0, str(OUT_DIR))

import verify_586_subset_and_rules as v
import prototype_signed_h9_586 as p

LEAN = "/Users/kylemathewson/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean"
LEAN_PATH = (
    f"{REPO_ROOT}/FourColor/Discharging/.build:"
    f"{REPO_ROOT}/FourColor/Immersion/.build:"
    f"{OUT_DIR}/.build"
)


def fmt_conds(cs) -> str:
    return "[" + ", ".join(f"({k}, {lo}, {hi})" for k, lo, hi in cs) + "]"


def fmt_item(it) -> str:
    cid = it["cid"]
    phi = "[" + ", ".join(str(x) for x in it["phi"]) + "]"
    is_pos = "true" if it["isPos"] else "false"
    shifts = "[" + ", ".join(str(x) for x in it["shifts"]) + "]"
    sp = fmt_conds(it["sp"])
    b2 = fmt_conds(it["b2"])
    return f"  ({cid}, {phi}, {is_pos}, {shifts}, {sp}, {b2})"


def dump_lean_tables(d: int) -> Tuple[str, str, str, str]:
    """Use Lean #eval to emit exact normal-form literal reprs of outPos281, outNegClq281, posTbl, negTbl."""
    code = f"""
import SignedH9DP586
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

def fmtV5 {{α : Type}} (f : α → String) (v : Vec5 α) : String :=
  "(" ++ f v.1 ++ ", " ++ f v.2.1 ++ ", " ++ f v.2.2.1 ++ ", " ++ f v.2.2.2.1 ++ ", " ++ f v.2.2.2.2 ++ ")"
def fmtG {{α : Type}} (f : α → String) (g : Vec5 (Vec5 α)) : String :=
  fmtV5 (fmtV5 f) g
def fmtT {{α : Type}} (f : α → String) (t : Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α)) : String :=
  "(" ++ fmtG f t.1 ++ ",\\n  " ++ fmtG f t.2.1 ++ ",\\n  " ++ fmtG f t.2.2.1 ++ ",\\n  " ++ fmtG f t.2.2.2 ++ ")"

#eval IO.println "===OUTPOS==="
#eval IO.println (reprStr (outPos281 {d}))
#eval IO.println "===OUTNEG==="
#eval IO.println (reprStr (outNegClq281 {d}))
#eval IO.println "===POSTBL==="
#eval IO.println (fmtT reprStr (buildPosSubTable281 {d}))
#eval IO.println "===NEGTBL==="
#eval IO.println (fmtT reprStr (buildNegSubTable281 {d}))
#eval IO.println "===END==="
"""
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    r = subprocess.run([LEAN, "--stdin"], input=code, text=True, capture_output=True, env=env, check=True)
    out = r.stdout

    def between(a: str, b: str) -> str:
        return out.split(a, 1)[1].split(b, 1)[0].strip()

    return (
        between("===OUTPOS===", "===OUTNEG==="),
        between("===OUTNEG===", "===POSTBL==="),
        between("===POSTBL===", "===NEGTBL==="),
        between("===NEGTBL===", "===END==="),
    )


# Exact Python mirror of SignedH9DP586.cp3Upper281 / cp3Deg8 / maxCpMinForDeg281 / maxCpBCForDeg281 / canonPrefixOk
def cp3_upper_281(b: int, c: int, dd: int) -> int:
    beta5 = lambda x: 4 if x == 0 else (2 if x == 1 else 0)
    beta6 = lambda x: 6 if x == 0 else (4 if x == 1 else 0)
    if c == 0:
        return 4 + beta5(b) + beta5(dd)
    if c == 1:
        return beta6(b) + beta6(dd)
    if c == 2:
        if b <= 1 and dd <= 1:
            return beta6(b) + beta6(dd)
        if (b <= 1 and dd == 2) or (dd <= 1 and b == 2):
            return 6
        if b <= 1 or dd <= 1:
            return 4
        return 0
    if c == 3:
        if b == 0 and dd == 0:
            return 8
        if (b == 0 and dd <= 2) or (b <= 2 and dd == 0):
            return 2
        return 0
    return 0


def cp3_deg8(b: int, c: int, dd: int) -> int:
    if c == 1:
        if b == 0 and dd == 0: return 14
        if (b == 0 and dd == 1) or (b == 1 and dd == 0): return 12
        if (b == 0 and dd >= 2) or (b >= 2 and dd == 0): return 8
        if b == 1 and dd == 1: return 10
        if (b == 1 and dd >= 2) or (b >= 2 and dd == 1): return 6
        return 2
    if c == 2:
        if b == 0 and dd == 0: return 14
        if (b == 0 and dd == 1) or (b == 1 and dd == 0): return 12
        if (b == 0 and dd == 2) or (b == 2 and dd == 0): return 8
        if (b == 0 and dd >= 3) or (b >= 3 and dd == 0): return 6
        if b == 1 and dd == 1: return 10
        if (b == 1 and dd == 2) or (b == 2 and dd == 1): return 8
        if (b == 1 and dd >= 3) or (b >= 3 and dd == 1): return 6
        if b == 2 and dd == 2: return 2
        return 0
    return cp3_upper_281(b, c, dd)


def cp3_for_deg_281(d: int, b: int, c: int, dd: int) -> int:
    return cp3_deg8(b, c, dd) if d == 8 else cp3_upper_281(b, c, dd)


def max_cp_min_281(m: int) -> int:
    return 12 if m == 0 else (8 if m == 1 else 0)


def max_cp_min_for_deg_281(d: int, m: int) -> int:
    if d == 8:
        return 14 if m == 0 else (10 if m == 1 else 0)
    return max_cp_min_281(m)


def max_cp_bc_281(b: int, c: int) -> int:
    if c == 0:
        return 12 if b == 0 else (10 if b == 1 else 8)
    if c == 1:
        return 12 if b == 0 else (10 if b == 1 else 6)
    if c == 2:
        return 12 if b == 0 else (10 if b == 1 else (6 if b == 2 else 4))
    if c == 3:
        return 8 if b == 0 else (2 if b <= 2 else 0)
    return 0


def max_cp_bc_for_deg_281(d: int, b: int, c: int) -> int:
    if d == 8:
        if c == 1:
            return 14 if b == 0 else (12 if b == 1 else 8)
        if c == 2:
            return 14 if b == 0 else (12 if b == 1 else (8 if b == 2 else 6))
    return max_cp_bc_281(b, c)


def canon_prefix_ok(pref: List[int], k: int, val: int) -> bool:
    """Exact mirror of H9CircularDP.canonPrefixOk."""
    if not pref:
        return True
    w0 = pref[0]
    if val < w0:
        return False
    if k <= 1:
        return True
    for s in range(1, k):
        if pref[s] == w0:
            # Compare pref[s..k-1] + [val] against pref[0..k-s]
            decided = False
            for j in range(k - s):
                a = pref[s + j]
                b = pref[j]
                if a < b:
                    return False
                if b < a:
                    decided = True
                    break
            if not decided:
                if val < pref[k - s]:
                    return False
    return True


def is_pruned_step(d: int, thresh_nat: int, rem: int, pref: List[int], cur_cp: int, val: int) -> Tuple[bool, int]:
    """Exact mirror of SignedH9DP586.enumTryValSigned pruning and nc update."""
    k = d - 1 - rem
    lo = 5 if k == 0 else pref[0]
    if val < lo:
        return True, cur_cp
    if rem == 0 and k >= 2 and val < pref[1]:
        return True, cur_cp
    if d >= 8 and k >= 2:
        nc = cur_cp + cp3_for_deg_281(d, pref[k - 2] - 5, pref[k - 1] - 5, val - 5)
    else:
        nc = cur_cp
    pruned = False
    if d >= 8:
        if k == 0:
            ub = d * max_cp_min_for_deg_281(d, val - 5)
        elif k == 1:
            ub = max_cp_bc_for_deg_281(d, val - 5, lo - 5) + (d - 1) * max_cp_min_for_deg_281(d, lo - 5)
        else:
            w0 = lo
            w1 = pref[1]
            p1 = pref[k - 1]
            if rem == 0:
                ub = nc + cp3_for_deg_281(d, p1 - 5, val - 5, w0 - 5) + cp3_for_deg_281(d, val - 5, w0 - 5, w1 - 5)
            else:
                ub = (
                    nc
                    + max_cp_bc_for_deg_281(d, w1 - 5, w0 - 5)
                    + max_cp_bc_for_deg_281(d, p1 - 5, val - 5)
                    + rem * max_cp_min_for_deg_281(d, lo - 5)
                )
        pruned = ub <= thresh_nat
    if pruned:
        return True, nc
    if not canon_prefix_ok(pref, k, val):
        return True, nc
    return False, nc


def generate_sharded_degree(
    d: int,
    num_shards: int,
    split_thresh: int,
    rules281_s20,
    cp3125_s20,
    topo_items: List[dict],
) -> dict:
    t0 = time.time()
    # Sort topoEmbs by (cid, len(b2)) ascending (cuts B&B nodes by ~20-40%!)
    sorted_items = sorted(topo_items, key=lambda it: (it["cid"], len(it["b2"])))
    tup_items = [
        (
            it["cid"],
            tuple(it["phi"]),
            it["isPos"],
            tuple(it["shifts"]),
            tuple(tuple(c) for c in it["sp"]),
            tuple(tuple(c) for c in it["b2"]),
        )
        for it in sorted_items
    ]
    solver = p.SignedH9Solver(d, rules281_s20, cp3125_s20)
    entries = solver.prepare_emb_entries(tup_items)
    thresh_nat = 20 * (d - 6) if d >= 6 else 0

    # Pass 1: walk the EXACT enumDegSignedDPAux tree, computing exact B&B node cost + leaf count per prefix
    word_cost: Dict[Tuple[int, ...], int] = {}
    subtree_cost: Dict[Tuple[int, ...], int] = {}
    subtree_words: Dict[Tuple[int, ...], int] = {}

    def walk_cost(rem: int, pref: Tuple[int, ...], cur_cp: int) -> Tuple[int, int]:
        if rem == 0:
            if not v.is_canon_link(pref):
                subtree_cost[pref] = 0
                subtree_words[pref] = 0
                return 0, 0
            ok, nd, _ = solver.check_word(pref, entries, max_fuel=60)
            if not ok:
                raise RuntimeError(f"FAIL on d={d} word={pref}")
            # Give even 0-node words a small weight=1 so pure fast-close leaves don't all pile into 1 shard
            w_cost = max(1, nd)
            word_cost[pref] = nd
            subtree_cost[pref] = w_cost
            subtree_words[pref] = 1
            return w_cost, 1
        tot_c = 0
        tot_w = 0
        pref_l = list(pref)
        for val in range(5, 10):
            pruned, nc = is_pruned_step(d, thresh_nat, rem - 1, pref_l, cur_cp, val)
            if pruned:
                continue
            c, w = walk_cost(rem - 1, pref + (val,), nc)
            tot_c += c
            tot_w += w
        subtree_cost[pref] = tot_c
        subtree_words[pref] = tot_w
        return tot_c, tot_w

    total_weighted_cost, total_words = walk_cost(d, (), 0)
    total_bb_nodes = sum(word_cost.values())
    max_word_nodes = max(word_cost.values()) if word_cost else 0

    # Pass 2: build the split tree so every active leaf has cost <= split_thresh (or is a full-length word)
    # Each split node (rem, pref, cur_cp) produces 5 children v=5..9.
    # Each child is either:
    #   - ("pruned", rem_child, pref, cur_cp, v)
    #   - ("leaf", rem_child, pref, cur_cp, v, cost, bb_nodes, n_words)
    #   - ("split", rem_child, pref, cur_cp, v, nc, sub_node)
    pruned_leaves = []
    active_leaves = []
    split_nodes = []  # post-order for clean `have h_...` emission

    def build_split(rem: int, pref: Tuple[int, ...], cur_cp: int):
        # rem >= 1
        pref_l = list(pref)
        children = []
        for val in range(5, 10):
            pruned, nc = is_pruned_step(d, thresh_nat, rem - 1, pref_l, cur_cp, val)
            child_pref = pref + (val,)
            if pruned:
                item = ("pruned", rem - 1, pref, cur_cp, val)
                pruned_leaves.append(item)
                children.append(item)
            else:
                c = subtree_cost.get(child_pref, 0)
                nw = subtree_words.get(child_pref, 0)
                if rem - 1 > 0 and c > split_thresh:
                    sub = build_split(rem - 1, child_pref, nc)
                    item = ("split", rem - 1, pref, cur_cp, val, nc, sub)
                    children.append(item)
                else:
                    # Exact BB nodes under child_pref
                    item = ("leaf", rem - 1, pref, cur_cp, val, c, nw)
                    active_leaves.append(item)
                    children.append(item)
        node = (rem, pref, cur_cp, children)
        split_nodes.append(node)
        return node

    root_node = build_split(d, (), 0)

    # Bin-pack active_leaves into `num_shards` shards using LPT (Longest Processing Time first)
    # Shard 0 also carries `pruned_ok` (tiny cost ~5)
    shard_loads = [0] * num_shards
    shard_items: List[List[tuple]] = [[] for _ in range(num_shards)]
    for leaf in sorted(active_leaves, key=lambda x: -x[5]):
        j = min(range(num_shards), key=lambda idx: shard_loads[idx])
        shard_items[j].append(leaf)
        shard_loads[j] += leaf[5]

    # Sort leaves inside each shard lexicographically by prefix+val for readability
    for j in range(num_shards):
        shard_items[j].sort(key=lambda x: x[2] + (x[4],))

    # Dump pre-normalized rule tables via Lean #eval
    out_pos_s, out_neg_s, pos_tbl_s, neg_tbl_s = dump_lean_tables(d)

    ns = f"SignedH9D{d:02d}"
    base_name = f"SignedH9Deg{d:02d}Base"

    # 1. Write Base file
    base_lines = [
        "import SignedH9DP586",
        "",
        f"/-! Pre-normalized rule tables and `cid_asc`-sorted `topoEmbs` for degree `{d}` (`586` configs, `{len(sorted_items)}` topoEmbs). -/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586",
        "",
        f"def outPos : List OutRule := {out_pos_s}",
        f"def outNegClq : List InClique := {out_neg_s}",
        f"def posTbl : PosSubTable := {pos_tbl_s}",
        f"def negTbl : NegSubTable := {neg_tbl_s}",
        "",
        f"theorem outPos_ok : (outPos281 {d} == outPos) = true := by decide +kernel",
        f"theorem outNegClq_ok : (outNegClq281 {d} == outNegClq) = true := by decide +kernel",
        f"theorem posTbl_ok : beqPosSubTable (buildPosSubTable281 {d}) posTbl = true := by decide +kernel",
        f"theorem negTbl_ok : beqNegSubTable (buildNegSubTable281 {d}) negTbl = true := by decide +kernel",
        "",
        "def topoEmbs : List EmbWildItem := [",
    ]
    for idx, it in enumerate(sorted_items):
        comma = "," if idx + 1 < len(sorted_items) else ""
        base_lines.append(fmt_item(it) + comma)
    base_lines += [
        "]",
        f"def embs : List EmbWildItem := expandTopoEmbs {d} topoEmbs",
        "def embEntries : List EmbEntry := embs.map entryOfEmbItem",
        "",
        f"theorem ok_embs : checkEmbsActive586 {d} embs = true := by decide +kernel",
        "",
        f"end {ns}",
        "",
    ]
    (OUT_DIR / f"{base_name}.lean").write_text("\n".join(base_lines))

    def thm_name(pref: Tuple[int, ...], val: int) -> str:
        return "ok_" + "".join(str(x) for x in pref) + str(val)

    def fmt_pref(pref: Tuple[int, ...]) -> str:
        return "[" + ", ".join(str(x) for x in pref) + "]"

    def fmt_try_stmt(rem_c: int, pref: Tuple[int, ...], cur_cp: int, val: int) -> str:
        return (
            f"enumTryValSigned {d} {thresh_nat} {rem_c} {fmt_pref(pref)} {cur_cp} {val} "
            f"(enumDegSignedDPAux {d} outPos outNegClq posTbl negTbl embEntries {thresh_nat} {rem_c}) = true"
        )

    # 2. Write Shard files 0..num_shards-1
    for j in range(num_shards):
        sh_lines = [
            f"import {base_name}",
            "",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace {ns}",
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586",
            "",
        ]
        if j == 0 and pruned_leaves:
            sh_lines.append("private theorem pruned_ok :")
            for idx, (_, rem_c, pref, cur_cp, val) in enumerate(pruned_leaves):
                sep = " ∧" if idx + 1 < len(pruned_leaves) else " := by decide +kernel"
                sh_lines.append("    " + fmt_try_stmt(rem_c, pref, cur_cp, val) + sep)
            sh_lines.append("")
            n_pr = len(pruned_leaves)
            for idx, (_, rem_c, pref, cur_cp, val) in enumerate(pruned_leaves):
                proj = "pruned_ok" + (".2" * idx) + (".1" if idx + 1 < n_pr else "")
                sh_lines.append(
                    f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := {proj}"
                )
            sh_lines.append("")

        for _, rem_c, pref, cur_cp, val, cost, nw in shard_items[j]:
            sh_lines.append(
                f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := by decide +kernel"
            )
        sh_lines += ["", f"end {ns}", ""]
        (OUT_DIR / f"SignedH9Deg{d:02d}_{j}.lean").write_text("\n".join(sh_lines))

    # 3. Write Master reassembly file SignedH9Deg{d:02d}.lean
    mast_lines = [f"import SignedH9Deg{d:02d}_{j}" for j in range(num_shards)]
    mast_lines += [
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586",
        "",
        f"theorem ok_dp : checkDegSignedDP {d} outPos outNegClq posTbl negTbl embs = true := by",
        f"  change enumDegSignedDPAux {d} outPos outNegClq posTbl negTbl embEntries {thresh_nat} {d} [] 0 = true",
    ]
    for node_idx, (rem, pref, cur_cp, children) in enumerate(split_nodes):
        args = []
        for ch in children:
            kind = ch[0]
            if kind in ("pruned", "leaf"):
                args.append(thm_name(ch[2], ch[4]))
            else:
                # ("split", rem_c, pref, cur_cp, val, nc, sub)
                sub_pref = ch[2] + (ch[4],)
                hname = "h_" + "".join(str(x) for x in sub_pref)
                args.append(f"(enumTryValSigned_of_cont {hname})")
        call = "enumDegSignedDPAux_of_vals " + " ".join(args)
        if node_idx + 1 == len(split_nodes):
            mast_lines.append(f"  exact {call}")
        else:
            hname = "h_" + "".join(str(x) for x in pref)
            mast_lines.append(
                f"  have {hname} : enumDegSignedDPAux {d} outPos outNegClq posTbl negTbl embEntries {thresh_nat} {rem} {fmt_pref(pref)} {cur_cp} = true :="
            )
            mast_lines.append(f"    {call}")
    mast_lines += [
        "",
        "#print axioms outPos_ok",
        "#print axioms posTbl_ok",
        "#print axioms ok_embs",
        "#print axioms ok_dp",
        f"end {ns}",
        "",
    ]
    (OUT_DIR / f"SignedH9Deg{d:02d}.lean").write_text("\n".join(mast_lines))

    info = {
        "d": d,
        "topo_embs": len(sorted_items),
        "words": total_words,
        "total_bb_nodes": total_bb_nodes,
        "max_word_nodes": max_word_nodes,
        "num_shards": num_shards,
        "split_thresh": split_thresh,
        "pruned_leaves": len(pruned_leaves),
        "active_leaves": len(active_leaves),
        "split_nodes": len(split_nodes),
        "shard_loads": shard_loads,
        "gen_time_s": round(time.time() - t0, 2),
    }
    print(
        f"Generated d={d:2d}: {num_shards} shards, {len(active_leaves)} active leaves, "
        f"{len(pruned_leaves)} pruned leaves, total_bb_nodes={total_bb_nodes}, "
        f"shard_loads={shard_loads} ({info['gen_time_s']}s)",
        flush=True,
    )
    return info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec", nargs="+", default=["12:4:1200", "11:8:1200", "10:16:2200"],
                    help="Degree specs as d:num_shards:split_thresh")
    args = ap.parse_args()

    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    rules281 = v.decode_rules_hex(v.extract_lean_string(data586_src, "rules281Hex"))
    rules281_s20 = [v.Part3B(p.nU, p.nV, p.weight // 126, p.subsU, p.subsV) for p in rules281]
    cp3125_s20 = [x // 126 for x in v.decode_signed_hex6_array(v.extract_lean_string(data586_src, "cp3125Hex"))]
    topo = json.loads((OUT_DIR / "signed_h9_586_topo_embs.json").read_text())

    summary = []
    for sp in args.spec:
        d_s, k_s, st_s = sp.split(":")
        info = generate_sharded_degree(int(d_s), int(k_s), int(st_s), rules281_s20, cp3125_s20, topo[d_s])
        summary.append(info)
    (OUT_DIR / "shard_plan_summary.json").write_text(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
