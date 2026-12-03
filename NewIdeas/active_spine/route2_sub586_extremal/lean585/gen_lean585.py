#!/usr/bin/env python3
"""
Deterministic generator for the pure-kernel `N = 585` (`227 D + 358 C`, `585 ⊂ 586 ⊂ 633`)
Lean 4 proof inside `NewIdeas/active_spine/route2_sub586_extremal/lean585/`.

Reads `NewIdeas/active_spine/route1_586_kernel/` strictly READ-ONLY and emits all `lean585/*.lean`
modules with ZERO `sorry`, ZERO `native_decide`, ZERO `633` proof imports, and ZERO references
to dropped `cid = 299` (`496.22803`).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

LEAN585_DIR = Path(__file__).resolve().parent
ROUTE2_DIR = LEAN585_DIR.parent
REPO_ROOT = ROUTE2_DIR.parents[2]
ROUTE1_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route1_586_kernel"

sys.path.insert(0, str(ROUTE1_DIR))
import verify_586_subset_and_rules as v  # noqa: E402
import prototype_signed_h9_586 as p  # noqa: E402
import gen_signed_shards as gss  # noqa: E402


def write_if_changed(path: Path, content: str) -> None:
    if not path.is_file() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def gen_active585_data() -> None:
    content = """import SignedH9DP586

/-!
# Active585Data: Strictly `585`-Configuration Predicate (`585 ⊂ 586 ⊂ 633`, Dropping `cid = 299`)

Defines `isActive585 (cid : Nat) : Bool := Route1Proto586.isActive586 cid && !Nat.beq cid 299`,
excluding all `48` dropped RSST configurations (`47` from Route 1 plus `cid = 299` / `496.22803`),
and proves `active585_card_eq_585` in Lean 4's pure C++ kernel (`0` axioms).
-/

namespace Route2Sub585

open DampedB2Core Route1Proto586 SignedH9DP586

/-- Strictly `585` active RSST configurations (`227 D + 358 C`, `48` dropped = `false`). -/
def isActive585 (cid : Nat) : Bool :=
  Route1Proto586.isActive586 cid && !Nat.beq cid 299

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive585` selects strictly `585` of `0..632`. -/
theorem active585_card_eq_585 :
    ((List.range 633).filter isActive585).length = 585 := by
  decide +kernel

theorem isActive585_299_false : isActive585 299 = false := rfl

theorem isActive586_of_isActive585 {cid : Nat} (h : isActive585 cid = true) :
    Route1Proto586.isActive586 cid = true := by
  unfold isActive585 at h
  rw [Bool.and_eq_true] at h
  exact h.1

def checkEmbsActive585 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all (fun e => isActive585 e.1) && checkEmbListTrie d cfgTrie10 embs

theorem checkEmbsActive585_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive585 d embs = true) :
    (∀ e ∈ embs, isActive585 e.1 = true) ∧ checkEmbListTrie d cfgTrie10 embs = true := by
  unfold checkEmbsActive585 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem checkEmbsActive585_of_586 {d : Nat} {embs : List EmbWildItem}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll585 : embs.all (fun e => isActive585 e.1) = true) :
    checkEmbsActive585 d embs = true := by
  unfold checkEmbsActive586 at h586
  unfold checkEmbsActive585
  rw [Bool.and_eq_true] at h586 ⊢
  exact ⟨hAll585, h586.2⟩

end Route2Sub585
"""
    write_if_changed(LEAN585_DIR / "Active585Data.lean", content)


def gen_pure_certs585_19() -> None:
    batches = [
        [0, 44, 49, 99],
        [103],
        [122, 174],
        [183],
        [209],
        [231],
        [362, 365],
        [373],
        [421],
        [458],
        [489],
        [526],
        [543],
        [574],
        [611],
    ]
    assert all(299 not in b for b in batches)
    n_cfgs = sum(len(b) for b in batches)
    assert n_cfgs == 20
    list_expr = " ++ ".join("[" + ", ".join(str(x) for x in b) + "]" for b in batches)
    lines = [
        "import FastTangleData633",
        "",
        "/-! # PureCerts585_19 (20 active-585 configs, `cid = 299` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/",
        "",
        "namespace PureCerts585",
        "open FastTangleData633",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"def shardIds585_19 : List Nat := {list_expr}",
        "",
    ]
    sub_names = []
    for k, b in enumerate(batches):
        nm = f"sub585_19_{k}"
        sub_names.append(nm)
        b_str = "[" + ", ".join(str(x) for x in b) + "]"
        lines.append(f"private theorem {nm} : checkIds {b_str} = true := by decide +kernel")
    lines.append("")
    expr = sub_names[0]
    for nm in sub_names[1:]:
        expr = f"checkIds_append ({expr}) {nm}"
    lines.append("theorem shard585_19_ok : checkIds shardIds585_19 = true :=")
    lines.append(f"  {expr}")
    lines.append("")
    lines.append("end PureCerts585")
    lines.append("")
    write_if_changed(LEAN585_DIR / "PureCerts585_19.lean", "\n".join(lines))


def gen_fast_tangle_585() -> None:
    imps = []
    shard_id_refs = []
    shard_ok_refs = []
    for i in range(32):
        if i == 19:
            imps.append("import PureCerts585_19")
            shard_id_refs.append("PureCerts585.shardIds585_19")
            shard_ok_refs.append("shard585_19_ok")
        else:
            imps.append(f"import PureCerts586_{i:02d}")
            shard_id_refs.append(f"PureCerts586.shardIds586_{i:02d}")
            shard_ok_refs.append(f"shard586_{i:02d}_ok")
    imps.append("import Active585Data")

    cov_ids_expr = " ++\n  ".join(shard_id_refs)
    cov_ok_expr = f"({shard_ok_refs[0]})"
    for ref in shard_ok_refs[1:]:
        cov_ok_expr = f"checkIds_append ({cov_ok_expr}) {ref}"

    ftc_content = "\n".join(imps) + f"""

/-!
# FastTangleCerts585: Aggregated Pure-Kernel `585`-Configuration Certificate Theorem

Combines the `31` untouched active shards (`PureCerts586_00..18, 20..31`) plus `PureCerts585_19`
(`cid = 299` removed — `PureCerts586_19` is NOT imported!) into
`allSpecs585_ok : ∀ s ∈ allSpecs585, checkSpec s = true` with ZERO `native_decide`, ZERO `sorry`,
and ZERO references to `299` or `633` proof constants.
-/

namespace FastTangleCerts585
open FastTangleData633 PureCerts586 PureCerts585 Route2Sub585

set_option maxRecDepth 2000000

/-- The `585` active configuration IDs in canonical increasing order (`48` dropped excluded). -/
def activeIds585 : List Nat :=
  (List.range 633).filter isActive585

/-- The `585` active RSST configuration & contraction specifications (`227 D + 358 C`). -/
def allSpecs585 : List SpecEntry :=
  activeIds585.map getSpec

private theorem getSpec_pid_eq :
    (List.range 633).all (fun i => Nat.beq (getSpec i).1 i) = true := by
  decide +kernel

private theorem map_filter_eq_filter_map {{ns : List Nat}}
    (hpid : ∀ i ∈ ns, (getSpec i).1 = i) :
    (ns.filter isActive585).map getSpec =
      (ns.map getSpec).filter (fun s => isActive585 s.1) := by
  induction ns with
  | nil => rfl
  | cons i rest ih =>
      have hi : (getSpec i).1 = i := hpid i List.mem_cons_self
      have hrest : ∀ j ∈ rest, (getSpec j).1 = j := fun j hj => hpid j (List.mem_cons_of_mem _ hj)
      simp only [List.filter_cons, List.map_cons, hi]
      cases isActive585 i <;> simp [ih hrest]

theorem allSpecs585_eq_filter :
    allSpecs585 = allSpecs633.filter (fun s => isActive585 s.1) := by
  unfold allSpecs585 activeIds585 allSpecs633
  exact map_filter_eq_filter_map (fun i hi =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp getSpec_pid_eq i hi))

private def coveredIds585 : List Nat :=
  {cov_ids_expr}

private theorem checkIds_mem {{ids : List Nat}} (h : checkIds ids = true) {{cid : Nat}}
    (hm : cid ∈ ids) : checkSpec (getSpec cid) = true := by
  unfold checkIds at h
  exact List.all_eq_true.mp h cid hm

private theorem coveredIds585_ok : checkIds coveredIds585 = true :=
  {cov_ok_expr}

private def hasNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else hasNat x ys

private theorem mem_of_hasNat {{x : Nat}} : ∀ {{xs : List Nat}}, hasNat x xs = true → x ∈ xs
  | [], h => nomatch h
  | y :: ys, h => by
      unfold hasNat at h
      split at h
      · rename_i heq
        exact (Nat.eq_of_beq_eq_true heq) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_hasNat h)

private theorem all_active585_covered :
    activeIds585.all (fun i => hasNat i coveredIds585) = true := by
  decide +kernel

theorem checkSpec_getSpec_of_mem_activeIds585 {{i : Nat}} (hi : i ∈ activeIds585) :
    checkSpec (getSpec i) = true :=
  checkIds_mem coveredIds585_ok
    (mem_of_hasNat (List.all_eq_true.mp all_active585_covered i hi))

theorem allSpecs585_ok : ∀ s ∈ allSpecs585, checkSpec s = true := by
  intro s hs
  unfold allSpecs585 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec_of_mem_activeIds585 hi

end FastTangleCerts585
"""
    write_if_changed(LEAN585_DIR / "FastTangleCerts585.lean", ftc_content)

    # FastTangleRegistry585.lean (`227 D + 358 C = 585`)
    reg_src = (ROUTE1_DIR / "FastTangleRegistry586.lean").read_text(encoding="utf-8")
    reg_585 = (
        reg_src.replace("586", "585")
        .replace("359", "358")
        .replace("47", "48")
    )
    write_if_changed(LEAN585_DIR / "FastTangleRegistry585.lean", reg_585)

    # VerifiedRotPure585.lean
    vrp_src = (ROUTE1_DIR / "VerifiedRotPure586.lean").read_text(encoding="utf-8")
    vrp_585 = (
        vrp_src.replace("open Route1Proto586 ", "open Route2Sub585 ")
        .replace("586", "585")
        .replace("359", "358")
        .replace("47", "48")
    )
    write_if_changed(LEAN585_DIR / "VerifiedRotPure585.lean", vrp_585)

    # VerifiedRot585.lean
    vr_src = (ROUTE1_DIR / "VerifiedRot586.lean").read_text(encoding="utf-8")
    vr_585 = (
        vr_src.replace("open Route1Proto586 ", "open Route2Sub585 ")
        .replace("586", "585")
        .replace("359", "358")
        .replace("47", "48")
    )
    write_if_changed(LEAN585_DIR / "VerifiedRot585.lean", vr_585)


def gen_deg07_585_and_wrappers() -> dict:
    t0 = time.time()
    d = 7
    num_shards = 32
    split_thresh = 4000

    # Extract pre-normalized literal definitions outPos..negTbl from SignedH9Deg07Base.lean (READ-ONLY)
    b7_lines = (ROUTE1_DIR / "SignedH9Deg07Base.lean").read_text(encoding="utf-8").splitlines()
    idx_start = next(i for i, ln in enumerate(b7_lines) if ln.startswith("def outPos : List OutRule :="))
    idx_end = next(i for i, ln in enumerate(b7_lines) if ln.startswith("theorem outPos_ok :"))
    tables_block = "\n".join(b7_lines[idx_start:idx_end]).rstrip()

    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    rules281 = v.decode_rules_hex(v.extract_lean_string(data586_src, "rules281Hex"))
    rules281_s20 = [v.Part3B(r.nU, r.nV, r.weight // 126, r.subsU, r.subsV) for r in rules281]
    cp3125_s20 = [x // 126 for x in v.decode_signed_hex6_array(v.extract_lean_string(data586_src, "cp3125Hex"))]
    topo = json.loads((ROUTE1_DIR / "signed_h9_586_topo_embs.json").read_text(encoding="utf-8"))

    topo7_585 = [it for it in topo["7"] if it["cid"] != 299]
    assert len(topo7_585) == 523
    sorted_items = sorted(topo7_585, key=lambda it: (it["cid"], len(it["b2"])))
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
    thresh_nat = 20 * (d - 6)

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
                raise RuntimeError(f"FAIL on d=7 word={pref}")
            w_cost = max(1, nd)
            word_cost[pref] = nd
            subtree_cost[pref] = w_cost
            subtree_words[pref] = 1
            return w_cost, 1
        tot_c = 0
        tot_w = 0
        pref_l = list(pref)
        for val in range(5, 10):
            pruned, nc = gss.is_pruned_step(d, thresh_nat, rem - 1, pref_l, cur_cp, val)
            if pruned:
                continue
            c, w = walk_cost(rem - 1, pref + (val,), nc)
            tot_c += c
            tot_w += w
        subtree_cost[pref] = tot_c
        subtree_words[pref] = tot_w
        return tot_c, tot_w

    _, total_words = walk_cost(d, (), 0)
    assert total_words == 5895
    total_bb_nodes = sum(word_cost.values())

    pruned_leaves = []
    active_leaves = []
    split_nodes = []

    def build_split(rem: int, pref: Tuple[int, ...], cur_cp: int):
        pref_l = list(pref)
        children = []
        for val in range(5, 10):
            pruned, nc = gss.is_pruned_step(d, thresh_nat, rem - 1, pref_l, cur_cp, val)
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
                    item = ("leaf", rem - 1, pref, cur_cp, val, c, nw)
                    active_leaves.append(item)
                    children.append(item)
        node = (rem, pref, cur_cp, children)
        split_nodes.append(node)
        return node

    build_split(d, (), 0)

    shard_loads = [0] * num_shards
    shard_items: List[List[tuple]] = [[] for _ in range(num_shards)]
    for leaf in sorted(active_leaves, key=lambda x: -x[5]):
        j = min(range(num_shards), key=lambda idx: shard_loads[idx])
        shard_items[j].append(leaf)
        shard_loads[j] += leaf[5]
    for j in range(num_shards):
        shard_items[j].sort(key=lambda x: x[2] + (x[4],))

    ns = "SignedH9D07_585"
    base_name = "SignedH9Deg07_585Base"

    base_lines = [
        "import Active585Data",
        "",
        f"/-! Pre-normalized rule tables and `cid_asc`-sorted `topoEmbs` for degree `7` (`585` configs, `{len(sorted_items)}` topoEmbs, `0` occurrences of `299`). -/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585",
        "",
        tables_block,
        "",
        "theorem outPos_ok : (outPos281 7 == outPos) = true := by decide +kernel",
        "theorem outNegClq_ok : (outNegClq281 7 == outNegClq) = true := by decide +kernel",
        "theorem posTbl_ok : beqPosSubTable (buildPosSubTable281 7) posTbl = true := by decide +kernel",
        "theorem negTbl_ok : beqNegSubTable (buildNegSubTable281 7) negTbl = true := by decide +kernel",
        "",
        "def topoEmbs : List EmbWildItem := [",
    ]
    for idx, it in enumerate(sorted_items):
        comma = "," if idx + 1 < len(sorted_items) else ""
        base_lines.append(gss.fmt_item(it) + comma)
    base_lines += [
        "]",
        "def embs : List EmbWildItem := expandTopoEmbs 7 topoEmbs",
        "def embEntries : List EmbEntry := embs.map entryOfEmbItem",
        "",
        "theorem ok_embs : checkEmbsActive585 7 embs = true := by decide +kernel",
        "",
        f"end {ns}",
        "",
    ]
    write_if_changed(LEAN585_DIR / f"{base_name}.lean", "\n".join(base_lines))

    def thm_name(pref: Tuple[int, ...], val: int) -> str:
        return "ok_" + "".join(str(x) for x in pref) + str(val)

    def fmt_pref(pref: Tuple[int, ...]) -> str:
        return "[" + ", ".join(str(x) for x in pref) + "]"

    def fmt_try_stmt(rem_c: int, pref: Tuple[int, ...], cur_cp: int, val: int) -> str:
        return (
            f"enumTryValSigned 7 {thresh_nat} {rem_c} {fmt_pref(pref)} {cur_cp} {val} "
            f"(enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries {thresh_nat} {rem_c}) = true"
        )

    for j in range(num_shards):
        sh_lines = [
            f"import {base_name}",
            "",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace {ns}",
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585",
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
        for _, rem_c, pref, cur_cp, val, _cost, _nw in shard_items[j]:
            sh_lines.append(
                f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := by decide +kernel"
            )
        sh_lines += ["", f"end {ns}", ""]
        write_if_changed(LEAN585_DIR / f"SignedH9Deg07_585_{j}.lean", "\n".join(sh_lines))

    mast_lines = [f"import SignedH9Deg07_585_{j}" for j in range(num_shards)]
    mast_lines += [
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585",
        "",
        "theorem ok_dp : checkDegSignedDP 7 outPos outNegClq posTbl negTbl embs = true := by",
        f"  change enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries {thresh_nat} 7 [] 0 = true",
    ]
    for node_idx, (rem, pref, cur_cp, children) in enumerate(split_nodes):
        args = []
        for ch in children:
            kind = ch[0]
            if kind in ("pruned", "leaf"):
                args.append(thm_name(ch[2], ch[4]))
            else:
                sub_pref = ch[2] + (ch[4],)
                hname = "h_" + "".join(str(x) for x in sub_pref)
                args.append(f"(enumTryValSigned_of_cont {hname})")
        call = "enumDegSignedDPAux_of_vals " + " ".join(args)
        if node_idx + 1 == len(split_nodes):
            mast_lines.append(f"  exact {call}")
        else:
            hname = "h_" + "".join(str(x) for x in pref)
            mast_lines.append(
                f"  have {hname} : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries {thresh_nat} {rem} {fmt_pref(pref)} {cur_cp} = true :="
            )
            mast_lines.append(f"    {call}")
    mast_lines += ["", f"end {ns}", ""]
    write_if_changed(LEAN585_DIR / "SignedH9Deg07_585.lean", "\n".join(mast_lines))

    # Wrappers for d = 5, 6, 8, 9, 10, 11, 12, 13, 14 (0 occurrences of cid=299)
    other_degs = [5, 6, 8, 9, 10, 11, 12, 13, 14]
    w_lines = ["import Active585Data"] + [f"import SignedH9Deg{dd:02d}" for dd in other_degs]
    w_lines += [
        "",
        "/-!",
        "# SignedH9DegWrappers585: Pure-Kernel `isActive585` Embedding Verification for `d ∈ {5, 6, 8..14}`",
        "",
        "Confirms via `decide +kernel` that `cid = 299` appears `0` times in `SignedH9D05, 06, 08..14.embs`,",
        "upgrading `SignedH9DXX.ok_embs` (`checkEmbsActive586`) to `checkEmbsActive585` in `< 1s` total.",
        "-/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 20000000",
        "",
    ]
    for dd in other_degs:
        ns_old = f"SignedH9D{dd:02d}"
        ns_new = f"SignedH9D{dd:02d}_585"
        w_lines += [
            f"namespace {ns_new}",
            "open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub585",
            f"private theorem all_585 : {ns_old}.embs.all (fun e => isActive585 e.1) = true := by decide +kernel",
            f"theorem ok_embs : checkEmbsActive585 {dd} {ns_old}.embs = true :=",
            f"  checkEmbsActive585_of_586 {ns_old}.ok_embs all_585",
            f"theorem ok_dp : checkDegSignedDP {dd} {ns_old}.outPos {ns_old}.outNegClq {ns_old}.posTbl {ns_old}.negTbl {ns_old}.embs = true :=",
            f"  {ns_old}.ok_dp",
            f"end {ns_new}",
            "",
        ]
    write_if_changed(LEAN585_DIR / "SignedH9DegWrappers585.lean", "\n".join(w_lines))

    return {
        "d": 7,
        "topo_embs": len(sorted_items),
        "words": total_words,
        "total_bb_nodes": total_bb_nodes,
        "num_shards": num_shards,
        "pruned_leaves": len(pruned_leaves),
        "active_leaves": len(active_leaves),
        "shard_loads": shard_loads,
        "gen_time_s": round(time.time() - t0, 2),
    }


def gen_soundness_and_main585() -> None:
    snd_src = (ROUTE1_DIR / "SignedH9DPSoundness586.lean").read_text(encoding="utf-8")
    # Preserve `SignedH9CoreSoundness586` and `SignedH9DP586.` references via temporary placeholders
    PLACEHOLDER_CORE = "__KEEP_CORE_SOUNDNESS_MOD__"
    PLACEHOLDER_DP_NS = "__KEEP_SIGNED_H9_DP_NS__"
    PLACEHOLDER_PROTO_NS = "__KEEP_ROUTE1_PROTO_NS__"

    s = snd_src
    s = s.replace("import VerifiedRot586", "import VerifiedRot585\nimport Active585Data")
    s = s.replace("import SignedH9CoreSoundness586", f"import {PLACEHOLDER_CORE}")
    s = s.replace("open Route1Proto586 SignedH9DP586", f"open {PLACEHOLDER_PROTO_NS} {PLACEHOLDER_DP_NS} Route2Sub585")
    s = s.replace("SignedH9DP586.checkEmbsActive586_sound", "Route2Sub585.checkEmbsActive585_sound")
    s = s.replace("SignedH9DP586.", f"{PLACEHOLDER_DP_NS}.")
    s = s.replace("586", "585")
    s = s.replace("359", "358")
    s = s.replace("47", "48")
    s = s.replace(PLACEHOLDER_CORE, "SignedH9CoreSoundness586")
    s = s.replace(PLACEHOLDER_DP_NS, "SignedH9DP586")
    s = s.replace(PLACEHOLDER_PROTO_NS, "Route1Proto586")
    # Strip `#print axioms` noise during normal compilation (run_585_kernel_audit.py checks all axioms)
    s = "\n".join(ln for ln in s.splitlines() if not ln.startswith("#print axioms ")) + "\n"
    write_if_changed(LEAN585_DIR / "SignedH9DPSoundness585.lean", s)

    ufc_lines = [
        "import SignedH9DPSoundness585",
        "import SignedH9Deg07_585",
        "import SignedH9DegWrappers585",
        "",
        "/-!",
        "# UnconditionalFourColor585: Zero-`native_decide`, Witness-Free `585`-Configuration Four-Color Theorem",
        "",
        "Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,",
        "`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY",
        "**`585` active reducible configurations** (`227 D + 358 C`, `585 ⊂ 586 ⊂ 633`, strictly `48` fewer than",
        "RSST's `633`, dropping `cid = 299` / `496.22803`) and **`281` mirror-closed signed discharging rules**",
        "(`SCALE = 20`, `max_cp = 12`, `tail_d0 = 15`).",
        "-/",
        "",
        "namespace UnconditionalFourColor585",
        "",
        "open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure",
        "open Route1Proto586 Route2Sub585",
        "",
    ]
    for dd in range(5, 15):
        if dd == 7:
            src_ns = "SignedH9D07_585"
            w_ns = "SignedH9D07_585"
        else:
            src_ns = f"SignedH9D{dd:02d}"
            w_ns = f"SignedH9D{dd:02d}_585"
        ufc_lines += [
            f"def cert{dd:02d} : DegreeCert585 {dd} :=",
            f"  ⟨{src_ns}.outPos, {src_ns}.outNegClq, {src_ns}.posTbl, {src_ns}.negTbl, {src_ns}.embs,",
            f"   {src_ns}.outPos_ok, {src_ns}.outNegClq_ok, {src_ns}.posTbl_ok, {src_ns}.negTbl_ok,",
            f"   {w_ns}.ok_embs, {w_ns}.ok_dp⟩",
            "",
        ]
    ufc_lines += [
        "/-- Complete `10 / 10` per-degree certificate family (`5 ≤ d ≤ 14`) for the `585`-configuration set. -/",
        "def allCerts585 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert585 d := fun d h5 h14 =>",
        "  match d, h5, h14 with",
        "  | 5, _, _ => cert05",
        "  | 6, _, _ => cert06",
        "  | 7, _, _ => cert07",
        "  | 8, _, _ => cert08",
        "  | 9, _, _ => cert09",
        "  | 10, _, _ => cert10",
        "  | 11, _, _ => cert11",
        "  | 12, _, _ => cert12",
        "  | 13, _, _ => cert13",
        "  | 14, _, _ => cert14",
        "",
        "/-- Pure-kernel proof (`[]` axioms) that `isActive585` selects strictly `585` of the `633` RSST configs (`48` dropped). -/",
        "theorem active585_card_eq_585 :",
        "    ((List.range 633).filter Route2Sub585.isActive585).length = 585 :=",
        "  Route2Sub585.active585_card_eq_585",
        "",
        "/-- **In-Kernel `585`-Configuration Reducibility Strata (`227 D + 358 C`)**. -/",
        "theorem fastTangleRegistry585_strata :",
        "    FastTangleRegistry585.fastTangleRegistry585.D.length = 227 ∧",
        "    FastTangleRegistry585.fastTangleRegistry585.C.length = 358 :=",
        "  FastTangleRegistry585.fastTangleRegistry585_strata",
        "",
        "/-- **In-Kernel `585`-Configuration Reducibility Total (`D + C = 585`)**. -/",
        "theorem fastTangleRegistry585_total :",
        "    FastTangleRegistry585.fastTangleRegistry585.D.length +",
        "    FastTangleRegistry585.fastTangleRegistry585.C.length = 585 :=",
        "  FastTangleRegistry585.fastTangleRegistry585_total",
        "",
        "/-- **Unconditional `585`-Configuration Unavoidability Theorem**:",
        "Every internally 6-connected spherical triangulation `T` (with `Internally6 T.mirror`) contains an",
        "embedding witness whose configuration ID satisfies `isActive585 ec.cfgId = true` and passes",
        "`verifyEmbPure` strictly against `VerifiedRot585.activeCfgs585` (`48` dropped slots = `none`). -/",
        "theorem unavoidable_active585 {m : ℕ} (T : SphericalMap m)",
        "    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :",
        "    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧",
        "      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),",
        "        T'.graph.degree D0.fst ≤ 14 ∧",
        "        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),",
        "          isActive585 ec.cfgId = true ∧",
        "          verifyEmbPure (T'.graph.degree D0.fst)",
        "            ((List.range (T'.graph.degree D0.fst)).map fun j =>",
        "              min (T'.graph.degree (oneRing T' D0 j)) 9)",
        "            VerifiedRot585.activeCfgs585 ec = some reqs ∧",
        "          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=",
        "  exists_active585_embPure_of_certs allCerts585 T hInt6 hInt6M",
        "",
        "/-- **Unconditional Four-Color Theorem (`SphericalMap`, `585` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_spherical_585 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=",
        "  four_color_spherical_of_signed585_dp allCerts585 M",
        "",
        "/-- **Unconditional Four-Color Theorem (`PlaneMap`, `585` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_planeMap_585 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=",
        "  four_color_planeMap_of_signed585_dp allCerts585 M",
        "",
        "/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem (`585` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_fintype_585 {V : Type*} [Fintype V]",
        "    (G : SimpleGraph V)",
        "    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))",
        "    (hFills : R.Fills) :",
        "    G.Colorable 4 := by",
        "  obtain ⟨c⟩ := four_color_spherical_585 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩",
        "  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩",
        "",
        "end UnconditionalFourColor585",
        "",
    ]
    write_if_changed(LEAN585_DIR / "UnconditionalFourColor585.lean", "\n".join(ufc_lines))

    main_src = (ROUTE1_DIR / "Main586.lean").read_text(encoding="utf-8")
    main_585 = main_src.replace("586", "585").replace("47", "48")
    main_585 = "\n".join(ln for ln in main_585.splitlines() if not ln.startswith("#print axioms ")) + "\n"
    write_if_changed(LEAN585_DIR / "Main585.lean", main_585)


def main() -> None:
    LEAN585_DIR.mkdir(parents=True, exist_ok=True)
    gen_active585_data()
    gen_pure_certs585_19()
    gen_fast_tangle_585()
    info7 = gen_deg07_585_and_wrappers()
    gen_soundness_and_main585()
    (LEAN585_DIR / "deg07_585_shard_plan.json").write_text(json.dumps(info7, indent=2), encoding="utf-8")
    print(f"[gen_lean585] Generated all lean585 modules! d=7 info: {info7}")


if __name__ == "__main__":
    main()
