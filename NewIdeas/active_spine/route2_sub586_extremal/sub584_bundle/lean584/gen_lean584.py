#!/usr/bin/env python3
"""
Deterministic generator for the pure-kernel `N = 584` (`226 D + 358 C`, `584 ⊂ 585 ⊂ 586 ⊂ 633`)
Lean 4 proof inside `NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/`.

Reads `lean585/` and `route1_586_kernel/` strictly READ-ONLY and emits all `lean584/*.lean`
modules with:
  - ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms,
  - ZERO `633` proof imports,
  - ZERO references to dropped `cid = 299` (`496.22803`) or dropped `cid = 315` (`1328.1032`),
  - `Rules293Data.lean` (`150` schemas / `293` rules = `rules281 ++ extra12_77`, all `12` added parts
    pure `7 <-> 7` Closed-B2 rules with `nU = 7`, `.sp 2 7 7`, `validRulePure = true`, `ruleNoR2 = true`),
  - `dartNet_φ293_eq_φ281_of_deg_ne_7` reusing `KarpPure281` (`d >= 15`) and ALL `9 / 10` degree
    certificates `SignedH9Deg05, 06, 08..14` (`0` occurrences of `299` or `315`) without recompiling
    a single `d != 7` shard!
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

LEAN584_DIR = Path(__file__).resolve().parent
SUB584_DIR = LEAN584_DIR.parent
ROUTE2_DIR = SUB584_DIR.parent
LEAN585_DIR = ROUTE2_DIR / "lean585"
REPO_ROOT = ROUTE2_DIR.parents[2]
ROUTE1_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route1_586_kernel"

sys.path.insert(0, str(ROUTE1_DIR))
sys.path.insert(0, str(ROUTE2_DIR))
import verify_586_subset_and_rules as v  # noqa: E402
import prototype_signed_h9_586 as p  # noqa: E402
import gen_signed_shards as gss  # noqa: E402
import verify_sub586 as vs  # noqa: E402


def find_lean_bin() -> Path:
    tc_slug = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
    tc = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", str(Path.home() / ".elan" / "toolchains" / tc_slug)))
    lean = tc / "bin" / "lean"
    if not lean.is_file():
        sys.exit(f"FAIL: Lean binary not found at {lean}")
    return lean


def write_if_changed(path: Path, content: str) -> None:
    if not path.is_file() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def gen_active584_data() -> None:
    content = """import Active585Data

/-!
# Active584Data: Strictly `584`-Configuration Predicate (`584 ⊂ 585 ⊂ 586 ⊂ 633`, Dropping `299, 315`)

Defines `isActive584 (cid : Nat) : Bool := Route2Sub585.isActive585 cid && !Nat.beq cid 315`,
excluding all `49` dropped RSST configurations (`47` from Route 1 plus `cid = 299` / `496.22803`
and `cid = 315` / `1328.1032`), and proves `active584_card_eq_584` in Lean 4's pure C++ kernel
(`0` axioms).
-/

namespace Route2Sub584

open DampedB2Core Route1Proto586 SignedH9DP586 Route2Sub585

/-- Strictly `584` active RSST configurations (`226 D + 358 C`, `49` dropped = `false`). -/
def isActive584 (cid : Nat) : Bool :=
  Route2Sub585.isActive585 cid && !Nat.beq cid 315

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive584` selects strictly `584` of `0..632`. -/
theorem active584_card_eq_584 :
    ((List.range 633).filter isActive584).length = 584 := by
  decide +kernel

theorem isActive584_299_false : isActive584 299 = false := rfl
theorem isActive584_315_false : isActive584 315 = false := rfl

theorem isActive585_of_isActive584 {cid : Nat} (h : isActive584 cid = true) :
    Route2Sub585.isActive585 cid = true := by
  unfold isActive584 at h
  rw [Bool.and_eq_true] at h
  exact h.1

theorem isActive586_of_isActive584 {cid : Nat} (h : isActive584 cid = true) :
    Route1Proto586.isActive586 cid = true :=
  Route2Sub585.isActive586_of_isActive585 (isActive585_of_isActive584 h)

def checkEmbsActive584 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all (fun e => isActive584 e.1) && checkEmbListTrie d cfgTrie10 embs

theorem checkEmbsActive584_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive584 d embs = true) :
    (∀ e ∈ embs, isActive584 e.1 = true) ∧ checkEmbListTrie d cfgTrie10 embs = true := by
  unfold checkEmbsActive584 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem checkEmbsActive584_of_586 {d : Nat} {embs : List EmbWildItem}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll584 : embs.all (fun e => isActive584 e.1) = true) :
    checkEmbsActive584 d embs = true := by
  unfold checkEmbsActive586 at h586
  unfold checkEmbsActive584
  rw [Bool.and_eq_true] at h586 ⊢
  exact ⟨hAll584, h586.2⟩

end Route2Sub584
"""
    write_if_changed(LEAN584_DIR / "Active584Data.lean", content)


def gen_pure_certs584_03() -> None:
    batches = [
        [8, 74, 144],
        [212],
        [261],
        [282],
        [343, 345, 405],
        [437],
        [461],
        [477],
        [508],
        [586],
        [614],
        [622],
    ]
    assert all(299 not in b and 315 not in b for b in batches)
    n_cfgs = sum(len(b) for b in batches)
    assert n_cfgs == 16
    list_expr = " ++ ".join("[" + ", ".join(str(x) for x in b) + "]" for b in batches)
    lines = [
        "import FastTangleData633",
        "",
        "/-! # PureCerts584_03 (16 active-584 configs, `cid = 315` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/",
        "",
        "namespace PureCerts584",
        "open FastTangleData633",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"def shardIds584_03 : List Nat := {list_expr}",
        "",
    ]
    sub_names = []
    for k, b in enumerate(batches):
        nm = f"sub584_03_{k}"
        sub_names.append(nm)
        b_str = "[" + ", ".join(str(x) for x in b) + "]"
        lines.append(f"private theorem {nm} : checkIds {b_str} = true := by decide +kernel")
    lines.append("")
    expr = sub_names[0]
    for nm in sub_names[1:]:
        expr = f"checkIds_append ({expr}) {nm}"
    lines.append("theorem shard584_03_ok : checkIds shardIds584_03 = true :=")
    lines.append(f"  {expr}")
    lines.append("")
    lines.append("end PureCerts584")
    lines.append("")
    write_if_changed(LEAN584_DIR / "PureCerts584_03.lean", "\n".join(lines))


def gen_fast_tangle_584() -> None:
    imps = []
    shard_id_refs = []
    shard_ok_refs = []
    for i in range(32):
        if i == 3:
            imps.append("import PureCerts584_03")
            shard_id_refs.append("PureCerts584.shardIds584_03")
            shard_ok_refs.append("shard584_03_ok")
        elif i == 19:
            imps.append("import PureCerts585_19")
            shard_id_refs.append("PureCerts585.shardIds585_19")
            shard_ok_refs.append("shard585_19_ok")
        else:
            imps.append(f"import PureCerts586_{i:02d}")
            shard_id_refs.append(f"PureCerts586.shardIds586_{i:02d}")
            shard_ok_refs.append(f"shard586_{i:02d}_ok")
    imps.append("import Active584Data")

    cov_ids_expr = " ++\n  ".join(shard_id_refs)
    cov_ok_expr = f"({shard_ok_refs[0]})"
    for ref in shard_ok_refs[1:]:
        cov_ok_expr = f"checkIds_append ({cov_ok_expr}) {ref}"

    ftc_content = "\n".join(imps) + f"""

/-!
# FastTangleCerts584: Aggregated Pure-Kernel `584`-Configuration Certificate Theorem

Combines the `30` untouched active shards (`PureCerts586_00..02, 04..18, 20..31`) plus
`PureCerts584_03` (`cid = 315` removed — `PureCerts586_03` is NOT imported!) and
`PureCerts585_19` (`cid = 299` removed — `PureCerts586_19` is NOT imported!) into
`allSpecs584_ok : ∀ s ∈ allSpecs584, checkSpec s = true` with ZERO `native_decide`, ZERO `sorry`,
and ZERO references to `299`, `315`, or `633` proof constants.
-/

namespace FastTangleCerts584
open FastTangleData633 PureCerts586 PureCerts585 PureCerts584 Route2Sub584

set_option maxRecDepth 2000000

/-- The `584` active configuration IDs in canonical increasing order (`49` dropped excluded). -/
def activeIds584 : List Nat :=
  (List.range 633).filter isActive584

/-- The `584` active RSST configuration & contraction specifications (`226 D + 358 C`). -/
def allSpecs584 : List SpecEntry :=
  activeIds584.map getSpec

private theorem getSpec_pid_eq :
    (List.range 633).all (fun i => Nat.beq (getSpec i).1 i) = true := by
  decide +kernel

private theorem map_filter_eq_filter_map {{ns : List Nat}}
    (hpid : ∀ i ∈ ns, (getSpec i).1 = i) :
    (ns.filter isActive584).map getSpec =
      (ns.map getSpec).filter (fun s => isActive584 s.1) := by
  induction ns with
  | nil => rfl
  | cons i rest ih =>
      have hi : (getSpec i).1 = i := hpid i List.mem_cons_self
      have hrest : ∀ j ∈ rest, (getSpec j).1 = j := fun j hj => hpid j (List.mem_cons_of_mem _ hj)
      simp only [List.filter_cons, List.map_cons, hi]
      cases isActive584 i <;> simp [ih hrest]

theorem allSpecs584_eq_filter :
    allSpecs584 = allSpecs633.filter (fun s => isActive584 s.1) := by
  unfold allSpecs584 activeIds584 allSpecs633
  exact map_filter_eq_filter_map (fun i hi =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp getSpec_pid_eq i hi))

private def coveredIds584 : List Nat :=
  {cov_ids_expr}

private theorem checkIds_mem {{ids : List Nat}} (h : checkIds ids = true) {{cid : Nat}}
    (hm : cid ∈ ids) : checkSpec (getSpec cid) = true := by
  unfold checkIds at h
  exact List.all_eq_true.mp h cid hm

private theorem coveredIds584_ok : checkIds coveredIds584 = true :=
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

private theorem all_active584_covered :
    activeIds584.all (fun i => hasNat i coveredIds584) = true := by
  decide +kernel

theorem checkSpec_getSpec_of_mem_activeIds584 {{i : Nat}} (hi : i ∈ activeIds584) :
    checkSpec (getSpec i) = true :=
  checkIds_mem coveredIds584_ok
    (mem_of_hasNat (List.all_eq_true.mp all_active584_covered i hi))

theorem allSpecs584_ok : ∀ s ∈ allSpecs584, checkSpec s = true := by
  intro s hs
  unfold allSpecs584 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec_of_mem_activeIds584 hi

end FastTangleCerts584
"""
    write_if_changed(LEAN584_DIR / "FastTangleCerts584.lean", ftc_content)

    # FastTangleRegistry584.lean (`226 D + 358 C = 584`, `49` dropped)
    reg_src = (ROUTE1_DIR / "FastTangleRegistry586.lean").read_text(encoding="utf-8")
    reg_584 = (
        reg_src.replace("586", "584")
        .replace("227", "226")
        .replace("359", "358")
        .replace("47", "49")
    )
    write_if_changed(LEAN584_DIR / "FastTangleRegistry584.lean", reg_584)

    # VerifiedRotPure584.lean
    vrp_src = (ROUTE1_DIR / "VerifiedRotPure586.lean").read_text(encoding="utf-8")
    vrp_584 = (
        vrp_src.replace("open Route1Proto586 ", "open Route2Sub584 ")
        .replace("586", "584")
        .replace("227", "226")
        .replace("359", "358")
        .replace("47", "49")
    )
    write_if_changed(LEAN584_DIR / "VerifiedRotPure584.lean", vrp_584)

    # VerifiedRot584.lean
    vr_src = (ROUTE1_DIR / "VerifiedRot586.lean").read_text(encoding="utf-8")
    vr_584 = (
        vr_src.replace("open Route1Proto586 ", "open Route2Sub584 ")
        .replace("586", "584")
        .replace("227", "226")
        .replace("359", "358")
        .replace("47", "49")
    )
    write_if_changed(LEAN584_DIR / "VerifiedRot584.lean", vr_584)


def gen_rules293_and_core_deg7() -> List[v.Part3B]:
    rul_p = SUB584_DIR / "bonus_pureRSST_rules_C584_pureRSST_drop315.txt"
    scale_M, parts = vs.load_rules_exact(rul_p)
    assert scale_M == 20 and len(parts) == 293
    added_12 = parts[281:]

    # Positive-weight orientation of the 6 pure `7 <-> 7` Closed-B2 rule pairs:
    v2_extra = []
    for (tag, nu, nv, w, su, sv) in added_12:
        assert nu == 7 and nv == 7 and w < 0
        su_from_sv = tuple(sv[(j - 2) % 7] for j in range(7))
        v2_extra.append((tag + "_rev", 7, 0, -w, su_from_sv, ()))

    schema_lines = []
    for k_idx, idx in enumerate(range(0, 12, 2)):
        tag, _, _, w, su, _ = v2_extra[idx]
        conds = []
        for j in range(7):
            sp, hat, fans = su[j]
            if sp != (5, 9):
                conds.append(f".sp {j} {sp[0]} {sp[1]}")
            if hat != (5, 9):
                conds.append(f".hat {j} {hat[0]} {hat[1]}")
            for fi, fr in enumerate(fans):
                if fr != (5, 9):
                    conds.append(f".fan {j} {fi} {fr[0]} {fr[1]}")
        c_str = ", ".join(conds)
        comma = "," if k_idx < 5 else ""
        schema_lines.append(f"  ⟨false, 7, {w}, [{c_str}]⟩{comma} -- {tag}")

    joined_schemas = "\n".join(schema_lines)
    r293_content = f"""import SignedH9DP586

/-!
# Rules293Data: `150` Signed Schemas (`293` Oriented Rules = `rules281 ++ extra12_77` at `SCALE = 20`)

Extends `Route1Proto586.schemas144` (`281` rules) with `6` chiral pure `7 <-> 7` Closed-B2 rule
schemas (`schemasExtraPos7`, `12` oriented rules `extra12_77`):
- Every added rule has `nU = 7`, `nV = 0`, positive weight (`+1` or `+2`), `validRulePure = true`,
  `ruleNoR2 = true`, AND target spoke `subsU[2].sp = ⟨7, 7⟩` (`sj = (7 - 2 + 2) % 7 = 0`).
- Therefore `extra12_77` fires ONLY on darts `e = (u -> v)` where BOTH `deg(u) = 7` AND `deg(v) = 7`!
- Consequently, `outNegClq` and `negTbl` are `100%` unchanged even on `d = 7`, and EVERY vertex of
  degree `d != 7` (`d ∈ {{5, 6, 8..14}}` and `d >= 15`) has `dartNet_φ293 = dartNet_φ281` identically!

Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

namespace Route2Sub584

open DischargingExec DischargingPure DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

/-- Six chiral pure `7 <-> 7` Closed-B2 schemas (`12` oriented rules) enabling `cid = 315` removal. -/
def schemasExtraPos7 : List RuleSchema := [
{joined_schemas}
]

def extra12_77 : List Part3B := (expandSchemas schemasExtraPos7).toList

def schemas150 : List RuleSchema := schemas144 ++ schemasExtraPos7

def rules293 : Array Part3B := expandSchemas schemas150
def mirrorPerm293 : Array Nat := mirrorPermOfSchemas schemas150

theorem rules293_toList_eq_append :
    rules293.toList = rules281.toList ++ extra12_77 := by
  simp only [rules293, rules281, schemas150, extra12_77, expandSchemas, List.flatMap_append]

def checkMirrorInv293 : Bool :=
  (rules293.size == 293) &&
  (mirrorPerm293.size == 293) &&
  (List.range 293).all fun i =>
    let j := mirrorPerm293.getD i 999
    decide (j < 293) &&
    (mirrorPerm293.getD j 999 == i) &&
    (mirrorPart3B (rules293.getD i default) == rules293.getD j default)

def checkRulesValid293 : Bool :=
  (rules293.size == 293) &&
  (List.range 293).all fun i => validRulePure (rules293.getD i default)

def checkRulesNegNoR2_293 : Bool :=
  rules293.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p

/-- Structural predicate certifying that `p` is a valid positive `7 -> 7` rule (`nU = 7`, `sj = 0` spoke `= [7, 7]`). -/
def ruleOnly77 (p : Part3B) : Bool :=
  Nat.beq p.nU 7 &&
  Nat.beq p.nV 0 &&
  Nat.beq p.subsU.size 7 &&
  isPosWeight p.weight &&
  validRulePure p &&
  ruleNoR2 p &&
  let sb0 := p.subsU.getD 2 default
  Nat.beq sb0.sp.lo 7 && Nat.beq sb0.sp.hi 7

def checkExtra12Only77 : Bool :=
  Nat.beq extra12_77.length 12 && extra12_77.all ruleOnly77

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_size_ok : rules293.size = 293 := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm293_ok : checkMirrorInv293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_valid_ok : checkRulesValid293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_neg_noR2_ok : checkRulesNegNoR2_293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem extra12_only_77_ok : checkExtra12Only77 = true := by decide +kernel

theorem extra12_mem_only77 : ∀ p ∈ extra12_77, ruleOnly77 p = true := by
  have h := extra12_only_77_ok
  unfold checkExtra12Only77 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-! ## `d = 7` Compiled Tables for `rules293` (`outNegClq` & `negTbl` identical to `rules281`!) -/

def outPos293_7 : List OutRule :=
  outPos281 7 ++ (extra12_77.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p)

def rawPos293_7 (L : Nat) : List InRule :=
  if Nat.beq L 7 then
    rawPos281 7 7 ++ extra12_77.filterMap (compileInAtDegSigned 7 0 7 true)
  else
    rawPos281 7 L

def posSubCell293_7 (L lp ln : Nat) : List InClique :=
  buildMutexCliques (collapseR2Rules 7 (narrowInSec3 7 lp L ln (rawPos293_7 L)))

def buildPosSubGrid293_7 (L : Nat) : PosSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => posSubCell293_7 L lp ln

def buildPosSubTable293_7 : PosSubTable :=
  (buildPosSubGrid281 7 5, buildPosSubGrid281 7 6, buildPosSubGrid293_7 7, buildPosSubGrid281 7 8)

end Route2Sub584
"""
    write_if_changed(LEAN584_DIR / "Rules293Data.lean", r293_content)

    # Pure-Init `d = 7` soundness module `SignedH9CoreSoundness584Deg7.lean`
    core7_content = """import SignedH9CoreSoundness586
import Rules293Data
import Active584Data

/-!
# SignedH9CoreSoundness584Deg7: Pure-Kernel (`Init`-Only) `d = 7` Soundness for `rules293`

Reuses all generic `Init`-only compilation, R2-collapse, 2-D sub-bucketing, and `solvePredBBSigned`
soundness theorems from `SignedH9CoreSoundness586` to prove `signedH9_extract_293_deg7` (`d = 7`,
`rules293 = rules281 ++ extra12_77`) in ~200 lines with ZERO `sorry` and ZERO `native_decide`.
-/

namespace Route2Sub584

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586

set_option maxHeartbeats 2000000

theorem rules293_mem_valid : ∀ p ∈ rules293.toList, validRulePure p = true := by
  rw [rules293_toList_eq_append]
  intro p hp
  rcases List.mem_append.mp hp with h281 | h12
  · exact SignedH9DP586.rules281_mem_valid p h281
  · have h77 := extra12_mem_only77 p h12
    unfold ruleOnly77 at h77
    simp only [Bool.and_eq_true] at h77
    exact h77.1.1.2

private theorem nat_beq_false_584 {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem evalOutList_append_584 (v : Nat → Nat) :
    ∀ a b : List OutRule, evalOutList v (a ++ b) = evalOutList v a + evalOutList v b
  | [], _ => by simp [evalOutList]
  | (w, cs) :: rest, b => by
      simp only [List.cons_append, evalOutList, evalOutList_append_584 v rest b]; omega

private theorem buildOutAllPure_append_584 (d : Nat) (link : List Nat) (a b : List Part3B) :
    buildOutAllPure d link (a ++ b) =
      ((buildOutAllPure d link a).1 ++ (buildOutAllPure d link b).1,
       (buildOutAllPure d link a).2 ++ (buildOutAllPure d link b).2) := by
  induction a with
  | nil => simp [buildOutAllPure]
  | cons p rest ih =>
      simp only [List.cons_append, buildOutAllPure, ih, List.append_assoc]

private theorem buildInSectorPure_cons_584 (d : Nat) (link : List Nat) (i : Nat) (p : Part3B) (ps : List Part3B) :
    buildInSectorPure d link i (p :: ps) =
      let (pl, ml) := buildInSectorPure d link i ps
      match fitRulePure d link false i p with
      | none => (pl, ml)
      | some cs =>
        if p.weight > 0 then ({ conds := cs, hubW := (i : Int), weight := p.weight } :: pl, ml)
        else (pl, { conds := cs, hubW := (i : Int), weight := -p.weight } :: ml) := rfl

private theorem buildInSectorPure_append_584 (d : Nat) (link : List Nat) (i : Nat) (a b : List Part3B) :
    buildInSectorPure d link i (a ++ b) =
      ((buildInSectorPure d link i a).1 ++ (buildInSectorPure d link i b).1,
       (buildInSectorPure d link i a).2 ++ (buildInSectorPure d link i b).2) := by
  induction a with
  | nil => simp [buildInSectorPure]
  | cons p rest ih =>
      rw [List.cons_append, buildInSectorPure_cons_584, buildInSectorPure_cons_584, ih]
      cases fitRulePure d link false i p with
      | none => simp
      | some cs => by_cases hp : p.weight > 0 <;> simp [hp]

private theorem buildInSectorPure_nil_of_ne_nU_584 (d : Nat) (link : List Nat) (i : Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ link.getD i 0) :
    buildInSectorPure d link i ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [buildInSectorPure_cons_584, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      have hf : fitRulePure d link false i p = none := by
        have hne' : p.nU ≠ link.getD i 0 := hne p List.mem_cons_self
        unfold fitRulePure; split
        · rfl
        · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
          intro ⟨_, hEq⟩
          exact absurd hEq hne'
      simp [hf]

private theorem extra12_props {p : Part3B} (hp : p ∈ extra12_77) :
    p.nU = 7 ∧ isPosWeight p.weight = true ∧ validRulePure p = true := by
  have h := extra12_mem_only77 p hp
  unfold ruleOnly77 at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

attribute [local irreducible]
  Route1Proto586.rulesPos5 Route1Proto586.rulesNeg5
  Route1Proto586.rulesPos6 Route1Proto586.rulesNeg6
  Route1Proto586.rulesPos7 Route1Proto586.rulesNeg7
  Route1Proto586.rulesPos8 Route2Sub584.schemasExtraPos7

private theorem compileOutExtraPos_sound {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (ps : List Part3B) (hps : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildOutAllPure 7 link ps).1 = [] ∧
    (evalOutList (valAt 7 link α)
      (ps.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p) : Int) =
      evalInstListLocal α (buildOutAllPure 7 link ps).2 := by
  induction ps with
  | nil => simp [buildOutAllPure, evalOutList, evalInstListLocal]
  | cons p rest ih =>
      have hpPos := hps p List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have hwPos : p.weight > 0 := (isPosWeight_spec hpPos).1
      have hsec : ∀ is : List Nat,
          (buildOutSectorPure 7 link p is).1 = [] ∧
          (evalOutList (valAt 7 link α) (is.filterMap fun i => compileOutAtSigned 7 i true p) : Int) =
            evalInstListLocal α (buildOutSectorPure 7 link p is).2 := by
        intro is
        induction is with
        | nil => simp [buildOutSectorPure, evalOutList, evalInstListLocal]
        | cons i isRest ihS =>
            unfold buildOutSectorPure
            rcases hbs : buildOutSectorPure 7 link p isRest with ⟨pl, ml⟩
            rw [hbs] at ihS; dsimp only at ihS ⊢
            have heq := compileOutAtSigned_eval_eq (d := 7) (i := i) (α := α)
              (by decide) (by decide) hlen h59 hα true hpPos
            simp only [ite_true] at heq
            simp only [List.filterMap_cons]
            cases hco : compileOutAtSigned 7 i true p <;> rw [hco] at heq <;>
              cases hfr : fitRulePure 7 link true i p <;> rw [hfr] at heq <;>
              dsimp only at heq ⊢
            · exact ihS
            · simp only [hwPos, ite_true, evalInstListLocal]; exact ⟨ihS.1, by omega⟩
            · rename_i outR; rcases outR with ⟨wNat, cs⟩
              simp only [evalOutList]
              by_cases hcs : evalCondIv (valAt 7 link α) cs = true
              · simp only [hcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · rename_i outR fcs; rcases outR with ⟨wNat, cs⟩
              simp only [hwPos, ite_true, evalOutList, evalInstListLocal]
              by_cases hcs : evalCondIv (valAt 7 link α) cs = true <;>
                by_cases hfcs : condsSatPureLocal α fcs = true
              · simp only [hcs, hfcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
      obtain ⟨hs1, hs2⟩ := hsec (List.range 7)
      unfold buildOutAllPure
      rcases hb1 : buildOutSectorPure 7 link p (List.range 7) with ⟨p1, m1⟩
      rcases hb2 : buildOutAllPure 7 link rest with ⟨p2, m2⟩
      rw [hb1] at hs1 hs2; rw [hb2] at ih1 ih2
      dsimp only at hs1 hs2 ih1 ih2 ⊢
      rw [List.flatMap_cons, evalOutList_append_584, evalInstListLocal_append, hs1, ih1]
      exact ⟨rfl, by omega⟩

theorem out293_deg7_sound {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (evalOutList (valAt 7 link α) outPos293_7 : Int) =
      evalInstListLocal α (buildOutAllPure 7 link rules293.toList).2 ∧
    (evalCliquesSum (valAt 7 link α) (outNegClq281 7) : Int) =
      evalInstListLocal α (buildOutAllPure 7 link rules293.toList).1 ∧
    SecMutex (valAt 7 link α) (outNegClq281 7) := by
  have h281 := out281_sound (d := 7) (by decide) (by decide) hlen h59 hα
  have hex := compileOutExtraPos_sound hlen h59 hα extra12_77 (fun p hp => (extra12_props hp).2.1)
  rw [rules293_toList_eq_append, buildOutAllPure_append_584]
  dsimp only
  rw [hex.1, List.append_nil, evalInstListLocal_append]
  unfold outPos293_7
  rw [evalOutList_append_584]
  refine ⟨?_, h281.2.1, h281.2.2⟩
  omega

private theorem buildInSectorPure_pos_le_raw_584 {i L : Nat}
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < 7) (hLi : link.getD i 0 = L) (ps : List Part3B)
    (hval : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildInSectorPure 7 link i ps).2 = [] ∧
    evalInstListLocal α (buildInSectorPure 7 link i ps).1 ≤
      (evalInSec (valAtR2 7 link i α) (ps.filterMap (compileInAtDegSigned 7 0 L true)) : Int) := by
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
      have hpV := hval p List.mem_cons_self
      have hpP := hpos p List.mem_cons_self
      obtain ⟨hwPos, _, _⟩ := isPosWeight_spec hpP
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hval q (List.mem_cons_of_mem _ hq))
                              (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      unfold buildInSectorPure
      rcases hbs : buildInSectorPure 7 link i rest with ⟨pl, ml⟩
      rw [hbs] at ih1 ih2; dsimp only at ih1 ih2 ⊢
      simp only [List.filterMap_cons]
      cases hfit : fitRulePure 7 link false i p with
      | none =>
          refine ⟨ih1, ?_⟩
          cases compileInAtDegSigned 7 0 L true p with
          | none => exact ih2
          | some r => simp only [evalInSec]; omega
      | some fcs =>
          simp only [hwPos, ite_true, evalInstListLocal]
          refine ⟨ih1, ?_⟩
          by_cases hsat : condsSatPureLocal α fcs = true
          · obtain ⟨_, _, brs, hcomp, hwEq, hbrs⟩ :=
              compileInAtDegSigned_pos_sound (d := 7) (by decide) hlen h59 hα hi hLi hpV hpP hfit hsat
            rw [hcomp]; simp only [evalInSec, hsat, hbrs, ite_true]; omega
          · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ite_false]
            cases compileInAtDegSigned 7 0 L true p with
            | none => dsimp only; omega
            | some r => simp only [evalInSec]; omega

private theorem evalInSec_append_584 (v : Nat → Nat) :
    ∀ a b : List InRule, evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append_584 v rest b]; omega

private theorem getVec5_mkVec5_584 {α : Type} (f : Nat → α) {x : Nat} (h5 : 5 ≤ x) (h9 : x ≤ 9) :
    getVec5 (mkVec5 f) x = f x := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem buildInSectorPure_neg_fst_nil (link : List Nat) (i : Nat) :
    ∀ (ps : List Part3B), (∀ p ∈ ps, isNegWeight p.weight = true) →
      (buildInSectorPure 7 link i ps).1 = []
  | [], _ => rfl
  | p :: rest, hneg => by
      have hwN : ¬ (p.weight > 0) := by have := (isNegWeight_spec (hneg p List.mem_cons_self)).1; omega
      rw [buildInSectorPure_cons_584]
      rcases hbs : buildInSectorPure 7 link i rest with ⟨pl, ml⟩
      have hp0 : pl = [] := by
        rw [← buildInSectorPure_neg_fst_nil link i rest (fun q hq => hneg q (List.mem_cons_of_mem _ hq)), hbs]
      subst hp0
      cases fitRulePure 7 link false i p <;> simp [hwN]

theorem sector293_deg7_tables_sound {i : Nat}
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < 7) :
    let v := valAt 7 link α
    let lp := link.getD ((i + 7 - 1) % 7) 5
    let L := link.getD i 5
    let ln := link.getD ((i + 1) % 7) 5
    let posCell := getPosSub buildPosSubTable293_7 L lp ln
    let negCell := getNegSub (buildNegSubTable281 7) L lp ln
    let posNar := narrowShiftCliques 7 i link posCell
    let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut 7 i link negCell 0
    let bm := buildInSectorPure 7 link i rules293.toList
    evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
    SecMutex v posNar ∧
    ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2 := by
  dsimp only
  have him1 : (i + 7 - 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hip1 : (i + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hget5 : ∀ u < 7, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h281 := sector281_tables_sound (d := 7) (i := i) (by decide) hlen h59 hα hi
  dsimp only at h281
  rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at h281 ⊢
  rw [rules293_toList_eq_append, buildInSectorPure_append_584]
  dsimp only
  have hL59 := h59 i hi
  have hlp59 := h59 _ him1
  have hln59 := h59 _ hip1
  by_cases hL7 : link.getD i 0 = 7
  · -- L = 7: `extra12_77` contributes to positive incoming rules only
    have hex := buildInSectorPure_pos_le_raw_584 (L := 7) hlen h59 hα hi hL7 extra12_77
      (fun p hp => (extra12_props hp).2.2) (fun p hp => (extra12_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append]
    have hm := buckets281_meta_ok
    unfold checkBuckets281Meta at hm
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
    have h281PosEq : evalInstListLocal α (buildInSectorPure 7 link i rules281.toList).1 =
        evalInstListLocal α (buildInSectorPure 7 link i rulesPos7).1 := by
      rw [rules281_toList_eq_buckets]
      repeat rw [buildInSectorPure_append_584]
      have hN7 : (buildInSectorPure 7 link i rulesNeg7).1 = [] :=
        buildInSectorPure_neg_fst_nil link i rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
      rw [buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
      simp [hN7]
    have h281Raw := (buildInSectorPure_pos_le_raw_584 (L := 7) hlen h59 hα hi hL7 rulesPos7
      (fun p hp => (hm.1.1.2 p hp).2) (fun p hp => (hm.1.1.2 p hp).1.2)).2
    have hcellEq : getPosSub buildPosSubTable293_7 (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) =
        posSubCell293_7 7 (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) := by
      rw [hL7]
      simp only [getPosSub, buildPosSubTable293_7, buildPosSubGrid293_7,
            getVec5_mkVec5_584 _ hlp59.1 hlp59.2, getVec5_mkVec5_584 _ hln59.1 hln59.2]
    rw [hcellEq]
    have hvSp : ∀ u < 7, valAt 7 link α u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv0_0 : shiftVal 7 i (valAt 7 link α) 0 = 7 := by
      rw [shiftVal_spoke (by decide), Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hL7]
    have hv0_1 : shiftVal 7 i (valAt 7 link α) 1 = link.getD ((i + 1) % 7) 0 := by
      rw [shiftVal_spoke (by decide), show 1 + i = i + 1 by omega, valAt_spoke hlen hip1]
    have hv0_m1 : shiftVal 7 i (valAt 7 link α) 6 = link.getD ((i + 7 - 1) % 7) 0 := by
      rw [shiftVal_spoke (by decide), show 6 + i = i + 7 - 1 by omega, valAt_spoke hlen him1]
    have hr2_0 : valAtR2 7 link i α 0 = 7 := (valAtR2_lt_5d (by decide)).trans hv0_0
    have hr2_1 : valAtR2 7 link i α 1 = link.getD ((i + 1) % 7) 0 := (valAtR2_lt_5d (by decide)).trans hv0_1
    have hr2_m1 : valAtR2 7 link i α 6 = link.getD ((i + 7 - 1) % 7) 0 := (valAtR2_lt_5d (by decide)).trans hv0_m1
    let lp := link.getD ((i + 7 - 1) % 7) 0
    let ln := link.getD ((i + 1) % 7) 0
    have hnar3P := (narrowInSec3_sound (d := 7) hr2_0 hr2_1 hr2_m1 (rawPos293_7 7)).1
    have hcol := collapseR2Rules_sound (d := 7) (v1 := valAtR2 7 link i α) (v2 := shiftVal 7 i (valAt 7 link α))
      (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 7 lp 7 ln (rawPos293_7 7))
    have hclqEval := buildMutexCliques_eval (shiftVal 7 i (valAt 7 link α))
      (collapseR2Rules 7 (narrowInSec3 7 lp 7 ln (rawPos293_7 7)))
    have hclqMut := buildMutexCliques_mutex (shiftVal 7 i (valAt 7 link α))
      (collapseR2Rules 7 (narrowInSec3 7 lp 7 ln (rawPos293_7 7)))
    have hclqLt := buildMutexCliques_lt hcol.2
    have hnarSh := narrowShiftCliques_sound (by decide : 0 < 7) hi hvSp (posSubCell293_7 7 lp ln) hclqLt hclqMut
    have hrawSplit : evalInSec (valAtR2 7 link i α) (rawPos293_7 7) =
        evalInSec (valAtR2 7 link i α) (rawPos281 7 7) +
        evalInSec (valAtR2 7 link i α) (extra12_77.filterMap (compileInAtDegSigned 7 0 7 true)) := by
      unfold rawPos293_7; simp [evalInSec_append_584]
    refine ⟨?_, hnarSh.2, h281.2.2.2⟩
    rw [h281PosEq, hnarSh.1]
    unfold posSubCell293_7
    rw [hclqEval]
    have hc1 := hcol.1
    rw [hnar3P, hrawSplit] at hc1
    have hraw281Def : rawPos281 7 7 = rulesPos7.filterMap (compileInAtDegSigned 7 0 7 true) := rfl
    rw [← hraw281Def] at h281Raw
    have hex2 := hex.2
    omega
  · -- L != 7: `extra12_77` contributes `([], [])` and `getPosSub buildPosSubTable293_7 L = getPosSub (buildPosSubTable281 7) L`!
    have hexNil : buildInSectorPure 7 link i extra12_77 = ([], []) :=
      buildInSectorPure_nil_of_ne_nU_584 7 link i extra12_77 (fun p hp => by rw [(extra12_props hp).1]; exact Ne.symm hL7)
    have hex1 : (buildInSectorPure 7 link i extra12_77).1 = [] := by rw [hexNil]
    have hex2 : (buildInSectorPure 7 link i extra12_77).2 = [] := by rw [hexNil]
    rw [hex1, hex2, List.append_nil, List.append_nil]
    have htblEq : getPosSub buildPosSubTable293_7 (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) =
        getPosSub (buildPosSubTable281 7) (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) := by
      rcases (show link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 by omega) with h | h | h | h <;>
        simp only [h, getPosSub, buildPosSubTable293_7, buildPosSubTable281]
    rw [htblEq]
    exact ⟨h281.1, h281.2.1, h281.2.2.2⟩

/-- Symbolic small-degree (`5 ≤ d ≤ 8`) soundness for arbitrary rule list `ps` and compiled tables
(`d`, `ps`, `outPos`, `outNegClqs`, `posTbl`, `negTbl` all symbolic => O(1) WHNF, `< 2s` compile!). -/
theorem checkWordSignedDP_small_gen_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    (ps : List Part3B)
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable)
    (embs : List EmbWildItem)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (houtS :
      (evalOutList (valAt d link α) outPos : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 ∧
      (evalCliquesSum (valAt d link α) outNegClqs : Int) = evalInstListLocal α (buildOutAllPure d link ps).1 ∧
      SecMutex (valAt d link α) outNegClqs)
    (hsecS : ∀ i < d,
      let v := valAt d link α
      let lp := link.getD ((i + d - 1) % d) 5
      let L := link.getD i 5
      let ln := link.getD ((i + 1) % d) 5
      let posNar := narrowShiftCliques d i link (getPosSub posTbl L lp ln)
      let negCell := getNegSub negTbl L lp ln
      let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negCell 0
      let bm := buildInSectorPure d link i ps
      evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
      SecMutex v posNar ∧
      ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen ps d link).1 -
       evalInstListLocal α (buildUbGen ps d link).2))
    (hWord : checkWordSignedDP d outPos outNegClqs posTbl negTbl (embs.map entryOfEmbItem) link = true) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  let v := valAt d link α
  let spBox := link.map fun x => (x, x)
  have hd0 : 0 < d := by omega
  have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
  have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen h59 hα
  have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
  have hspV : ∀ u < d, (getIv spBox u).1 ≤ v u ∧ v u ≤ (getIv spBox u).2 := by
    intro u hu
    have hu_len : u < link.length := by omega
    rw [getIv_eq_getD]
    simp only [spBox, List.getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
    rw [hvSp u hu]; simp [List.getD, List.getElem?_eq_getElem hu_len]
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu_len : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu_len]
  have hgetNatD : ∀ (l : List Nat) (u dflt : Nat), getNatD l u dflt = l.getD u dflt := by
    intro l; induction l with
    | nil => intro u dflt; simp [getNatD]
    | cons x xs ih => intro u dflt; cases u <;> simp [getNatD, ih]
  have hExtractEmb : (∃ e ∈ embs.map entryOfEmbItem, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev v e.2 = true) →
      ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
        evalCondIvDihV d rot isRev v (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
    rintro ⟨e, heMem, rot, hrot, isRev, hev⟩
    rw [List.mem_map] at heMem
    obtain ⟨item, hitemMem, rfl⟩ := heMem
    obtain ⟨eid, heid, rfl⟩ := List.getElem_of_mem hitemMem
    refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
    have hget : embs.getD eid (0, [], false, [], [], []) = embs[eid] := by
      simp [List.getD, List.getElem?_eq_getElem heid]
    rw [hget]; exact hev
  unfold checkWordSignedDP at hWord
  dsimp only at hWord
  have hL : Nat.ble 9 d = false := Bool.eq_false_iff.mpr fun hc => absurd (Nat.ble_eq.mp hc) (by omega)
  rw [hL] at hWord; dsimp only at hWord
  have hnarO := initNarrowOut_sound hspV outPos 0
  rcases hnoEq : initNarrowOut d spBox outPos 0 with ⟨aoP0, accP0⟩
  rw [hnoEq] at hnarO hWord; dsimp only at hnarO hWord
  have hbuildS : ∀ (rem : Nat) (aoAcc : List OutRule) (lbAcc : Nat) (secAcc : List SSecT), rem ≤ d →
      AllSSecsOk d false v secAcc →
      let p := checkWordSignedDP.buildSmallSecs d posTbl negTbl link rem aoAcc lbAcc secAcc
      AllSSecsOk d false v p.2.2 ∧
      evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - rem))).1 +
        (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
      (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
        (lbAcc : Int) + (evalOutList v aoAcc : Int) +
        evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - rem))).2 := by
    intro rem
    induction rem with
    | zero =>
        intro aoAcc lbAcc secAcc _ haccOk
        have hdrop : (List.range d).drop (d - 0) = [] := List.drop_eq_nil_iff.mpr (by simp)
        rw [hdrop]; simp only [checkWordSignedDP.buildSmallSecs, buildInAllGen, evalInstListLocal]
        exact ⟨haccOk, by omega, by omega⟩
    | succ r ih =>
        intro aoAcc lbAcc secAcc hrle haccOk
        let i := d - 1 - r
        have hi : i < d := by omega
        have hdrop : (List.range d).drop (d - (r + 1)) = i :: (List.range d).drop (d - r) := by
          have h1 : d - (r + 1) = i := by omega
          have h2 : i + 1 = d - r := by omega
          rw [h1, List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range, h2]
        unfold checkWordSignedDP.buildSmallSecs; dsimp only
        have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
        have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
        have hgetEqs : getNatD link ((i + d - 1) % d) 5 = link.getD ((i + d - 1) % d) 0 ∧
            getNatD link i 5 = link.getD i 0 ∧ getNatD link ((i + 1) % d) 5 = link.getD ((i + 1) % d) 0 := by
          refine ⟨by rw [hgetNatD, hget5 _ him1],
                  by rw [hgetNatD, hget5 i hi],
                  by rw [hgetNatD, hget5 _ hip1]⟩
        rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2]
        have hsec := hsecS i hi
        dsimp only at hsec; rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at hsec
        have hnegShiftAdd : ∀ (nr : List InRule) (acc : Nat),
            (narrowShiftNegToOut d i link nr acc).1 = (narrowShiftNegToOut d i link nr 0).1 ∧
            (narrowShiftNegToOut d i link nr acc).2 = acc + (narrowShiftNegToOut d i link nr 0).2 := by
          intro nr; induction nr with
          | nil => intro acc; simp [narrowShiftNegToOut]
          | cons r0 rs0 rih =>
              intro acc; rcases r0 with ⟨w, brs⟩
              simp only [narrowShiftNegToOut, Nat.zero_add]
              cases narrowShiftBrs d i link brs with
              | nil => exact rih acc
              | cons b0 bs =>
                  cases bs with
                  | cons _ _ => simpa using rih acc
                  | nil =>
                      cases b0 with
                      | nil =>
                          dsimp only
                          have h1 := rih (acc + w); have h2 := rih w
                          exact ⟨h1.1.trans h2.1.symm, by omega⟩
                      | cons _ _ =>
                          have h1 := rih acc
                          exact ⟨by simp [h1.1], h1.2⟩
        have htP := tagClqs_sound d v (narrowShiftCliques d (d - 1 - r) link (getPosSub posTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) hsec.2.1
        rcases htpEq : tagClqs d (narrowShiftCliques d (d - 1 - r) link (getPosSub posTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) with ⟨sm, tc⟩
        rw [htpEq] at htP; dsimp only at htP ⊢
        let secI : SSecT := (0, sm, sumClqsMaxT tc 0, tc, 0, [])
        have haccOk_next : AllSSecsOk d false v (secI :: secAcc) := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨htP.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
          · exact haccOk s hsr
        have hfinishStep : ∀ (o1 : List OutRule) (lb1 : Nat),
            (lb1 : Int) + (evalOutList v o1 : Int) ≤
              (lbAcc : Int) + evalInstListLocal α (buildInSectorPure d link i ps).2 →
            let p := checkWordSignedDP.buildSmallSecs d posTbl negTbl link r (o1 ++ aoAcc) lb1 (secI :: secAcc)
            AllSSecsOk d false v p.2.2 ∧
            evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - (r + 1)))).1 +
              (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
            (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
              (lbAcc : Int) + (evalOutList v aoAcc : Int) +
              evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - (r + 1)))).2 := by
          intro o1 lb1 ho1Bound
          have ihRec := ih (o1 ++ aoAcc) lb1 (secI :: secAcc) (by omega) haccOk_next
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_, ?_⟩
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.1
            have h2 : evalInstListLocal α (buildInSectorPure d link i ps).1 ≤ (evalClqsT v tc : Int) := by
              rw [htP.1]; exact hsec.1
            dsimp only [secI] at h1 ⊢
            simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false] at h1
            omega
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.2; simp only [evalOutList_append_584] at h1; omega
        have hsecNeg := hsec.2.2
        cases hn : getNegSub negTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0) with
        | nil =>
            dsimp only
            have hn_eq : getNegSub negTbl (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = [] := hn
            rw [hn_eq] at hsecNeg; dsimp only at hsecNeg
            simp only [evalOutList] at hsecNeg
            exact hfinishStep [] lbAcc (by simp only [evalOutList]; omega)
        | cons r0 rs0 =>
            dsimp only
            have hn_eq : getNegSub negTbl (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = r0 :: rs0 := hn
            rw [hn_eq] at hsecNeg; dsimp only at hsecNeg
            have hadd := hnegShiftAdd (r0 :: rs0) lbAcc
            have h4 : (((narrowShiftNegToOut d i link (r0 :: rs0) 0).2 + evalOutList v (narrowShiftNegToOut d i link (r0 :: rs0) 0).1 : Nat) : Int) ≤
                evalInstListLocal α (buildInSectorPure d link i ps).2 := hsecNeg
            rcases hns : narrowShiftNegToOut d (d - 1 - r) link (r0 :: rs0) lbAcc with ⟨o1, lb1⟩
            rw [hns] at hadd; dsimp only at hadd ⊢
            exact hfinishStep o1 lb1 (by rw [hadd.1, hadd.2]; omega)
  have hbS := hbuildS d aoP0 accP0 [] (Nat.le_refl d) (fun _ h => by cases h)
  rcases hbsEq : checkWordSignedDP.buildSmallSecs d posTbl negTbl link d aoP0 accP0 [] with ⟨ao0, acc0, secsPos⟩
  rw [hbsEq] at hbS hWord; dsimp only at hbS hWord
  have hnarNegOut := initNarrowCliquesInSec_sound hspV outNegClqs
  have hmutNegOut := initNarrowCliquesInSec_mutex hspV houtS.2.2
  let outNegNar := initNarrowCliquesInSec d spBox outNegClqs
  let secs0 : List SSecT :=
    match outNegNar with
    | [] => secsPos
    | _ =>
        let (smN, tcN) := tagClqs d outNegNar
        (0, smN, sumClqsMaxT tcN 0, tcN, 0, []) :: secsPos
  have hsecs0Ok : AllSSecsOk d false v secs0 ∧
      (evalSSecsT false v secs0 : Int) = (evalSSecsT false v secsPos : Int) + (evalCliquesSum v outNegNar : Int) := by
    dsimp only [secs0]
    cases hne : outNegNar with
    | nil => exact ⟨hbS.1, by simp [evalCliquesSum]⟩
    | cons c0 cs0 =>
        have htN := tagClqs_sound d v (c0 :: cs0) (hne ▸ hmutNegOut)
        rcases htEq : tagClqs d (c0 :: cs0) with ⟨smN, tcN⟩
        rw [htEq] at htN; dsimp only at htN
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨htN.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
          · exact hbS.1 s hsr
        · simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, htN.1]; omega
  have hnetSmall : evalInstListLocal α (buildUbGen ps d link).1 -
      evalInstListLocal α (buildUbGen ps d link).2 ≤
      (evalSSecsT false v secs0 : Int) - ((acc0 + evalOutList v ao0) : Int) := by
    unfold buildUbGen
    have hcondT : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
    simp only [hcondT, ite_true, evalInstListLocal_append]
    have h1 : (evalOutList v outPos : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 := houtS.1
    have h2 : (evalCliquesSum v outNegClqs : Int) = evalInstListLocal α (buildOutAllPure d link ps).1 := houtS.2.1
    have hdd : (List.range d).drop (d - d) = List.range d := by simp
    have h3a : evalInstListLocal α (buildInAllGen ps d link (List.range d)).1 ≤ (evalSSecsT false v secsPos : Int) := by
      have h := hbS.2.1; rw [hdd] at h; have h0 : evalSSecsT false v [] = 0 := rfl; rw [h0] at h; omega
    have h3b : (acc0 : Int) + (evalOutList v ao0 : Int) ≤
        (accP0 : Int) + (evalOutList v aoP0 : Int) + evalInstListLocal α (buildInAllGen ps d link (List.range d)).2 := by
      have h := hbS.2.2; rw [hdd] at h; exact h
    have h4 : (evalSSecsT false v secs0 : Int) = (evalSSecsT false v secsPos : Int) + (evalCliquesSum v (initNarrowCliquesInSec d spBox outNegClqs) : Int) := hsecs0Ok.2
    have h5 : evalInstListLocal α (buildOutAllPure d link ps).1 ≤ (evalCliquesSum v (initNarrowCliquesInSec d spBox outNegClqs) : Int) := by omega
    have h6 : (accP0 : Int) + (evalOutList v aoP0 : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 := by omega
    omega
  let needBonus := if Nat.beq d 5 then 20 else 0
  let threshBase := if Nat.ble 6 d then 20 * (d - 6) else 0
  have hPosNat : (threshBase : Int) + ((acc0 + evalOutList v ao0) : Int) <
      (needBonus : Int) + (evalSSecsT false v secs0 : Int) := by
    by_cases hd5eq : d = 5
    · subst hd5eq; dsimp [needBonus, threshBase]; omega
    · have h5f : Nat.beq d 5 = false := nat_beq_false_584 hd5eq
      have h6t : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
      dsimp [needBonus, threshBase]; simp only [h5f, h6t, Bool.false_eq_true, ite_false, ite_true]; omega
  change (match Nat.ble (needBonus + sumSSecUBs secs0 0) (threshBase + acc0) with
    | true => true
    | false =>
        let aoT0 := tagOut d ao0
        let (ao1, secs1) :=
          match aoT0 with
          | [] => (aoT0, secs0)
          | _ => cancelOutInSigned aoT0 secs0
        match Nat.ble (needBonus + sumSSecUBs secs1 0) (threshBase + acc0) with
        | true => true
        | false =>
            let linkCnts := degCountsLinkAux link 0 0 0 0 0
            match collectForbidsLoop d spBox link linkCnts (embs.map entryOfEmbItem) [] with
            | none => true
            | some fbs => solvePredBBSigned d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)) = true at hWord
  cases hfast1 : Nat.ble (needBonus + sumSSecUBs secs0 0) (threshBase + acc0) with
  | true =>
      exfalso
      have hle := Nat.ble_eq.mp hfast1
      have hss := evalSSecsT_le_sumSSecUBs false v secs0 hsecs0Ok.1
      omega
  | false =>
      rw [hfast1] at hWord; dsimp only at hWord
      have htO := tagOut_sound d v ao0
      let aoT0 := tagOut d ao0
      have hco : let p := match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInSigned aoT0 secs0
          AllOutMaskOk d p.1 ∧ AllSSecsOk d false v p.2 ∧
          evalSSecsT false v p.2 + evalOutListT v aoT0 = evalSSecsT false v secs0 + evalOutListT v p.1 := by
        cases ha : aoT0 with
        | nil => exact ⟨(fun _ h => by cases h), hsecs0Ok.1, rfl⟩
        | cons r0 rs0 => exact cancelOutInSigned_sound v (r0 :: rs0) secs0 (ha ▸ htO.2) hsecs0Ok.1
      rcases hcoEq : (match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInSigned aoT0 secs0) with ⟨ao1, secs1⟩
      have hcoEq2 : (match tagOut d ao0 with | [] => (tagOut d ao0, secs0) | _ => cancelOutInSigned (tagOut d ao0) secs0) = (ao1, secs1) := hcoEq
      rw [hcoEq] at hco; rw [hcoEq2] at hWord; dsimp only at hco hWord
      have hcoEval := hco.2.2; rw [htO.1] at hcoEval
      cases hfast2 : Nat.ble (needBonus + sumSSecUBs secs1 0) (threshBase + acc0) with
      | true =>
          exfalso
          have hle := Nat.ble_eq.mp hfast2
          have hss := evalSSecsT_le_sumSSecUBs false v secs1 hco.2.1
          omega
      | false =>
          rw [hfast2] at hWord; dsimp only at hWord
          have hfbS := collectForbidsLoop_sound (v := v) hd0 hlen hvSp
            (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) []
          cases hfb : collectForbidsLoop d spBox link (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) [] with
          | none => rw [hfb] at hfbS; exact hExtractEmb hfbS
          | some fbs =>
              rw [hfb] at hfbS hWord; dsimp only at hWord
              apply Classical.byContradiction; intro hNoHit
              have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := by
                intro fb hfbMem
                apply Bool.eq_false_iff.mpr; intro ht
                rcases hfbS fb hfbMem with hm | ⟨_, himp⟩
                · cases hm
                · exact hNoHit (hExtractEmb (himp ht))
              have hbb := solvePredBBSigned_sound hv59 d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)
                hdom0 hco.1 hco.2.1 (tagFbs_ok d v fbs hNoFb) hWord
              omega

attribute [local irreducible] outPos293_7 buildPosSubTable293_7 outNegClq281 buildNegSubTable281 rules293

/-- **Master Pure-Kernel `d = 7` Signed Circular FST DP Extraction Theorem (`rules293`, `584` Configs)**. -/
theorem signedH9_extract_293_deg7
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem)
    (hOutPos : (outPos293_7 == outPos) = true)
    (hOutNeg : (outNegClq281 7 == outNegClqs) = true)
    (hPosTbl : beqPosSubTable buildPosSubTable293_7 posTbl = true)
    (hNegTbl : beqNegSubTable (buildNegSubTable281 7) negTbl = true)
    (hDP : checkDegSignedDP 7 outPos outNegClqs posTbl negTbl embs = true)
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (7 : Int)) +
      (evalInstListLocal α (buildUbGen rules293.toList 7 link).1 -
       evalInstListLocal α (buildUbGen rules293.toList 7 link).2)) :
    ∃ eid < embs.length, ∃ rot < 7, ∃ isRev : Bool,
      evalCondIvDihV 7 rot isRev (valAt 7 link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have h1 : outPos293_7 = outPos := beq_iff_eq.mp hOutPos
  have h2 : outNegClq281 7 = outNegClqs := eq_of_beq_inClique_list hOutNeg
  have h3 : buildPosSubTable293_7 = posTbl := eq_of_beq_posSubTable hPosTbl
  have h4 : buildNegSubTable281 7 = negTbl := eq_of_beq_negSubTable hNegTbl
  subst h1; subst h2; subst h3; subst h4
  have hWord : checkWordSignedDP 7 outPos293_7 (outNegClq281 7)
      buildPosSubTable293_7 (buildNegSubTable281 7) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegSignedDP at hDP
    have h0 := enumDegSignedDPAux_sound (d := 7) (outPos := outPos293_7) (outNegClqs := outNegClq281 7)
      (posTbl := buildPosSubTable293_7) (negTbl := buildNegSubTable281 7)
      (embEntries := embs.map entryOfEmbItem)
      (threshNat := if Nat.ble 6 7 then 20 * (7 - 6) else 0)
      (by decide : 2 ≤ 7) hlen h59 hcan
      (fun h8 => False.elim (Nat.not_le_of_gt (by decide : 7 < 8) h8)) 7 (Nat.le_refl 7)
    simp only [Nat.sub_self, List.take_zero] at h0
    exact h0 hDP
  exact checkWordSignedDP_small_gen_sound (d := 7) (by decide) (by decide) rules293.toList
    outPos293_7 (outNegClq281 7) buildPosSubTable293_7 (buildNegSubTable281 7) embs
    hlen h59 hα (out293_deg7_sound hlen h59 hα)
    (fun i hi => sector293_deg7_tables_sound hlen h59 hα hi) hPos hWord

end Route2Sub584
"""
    write_if_changed(LEAN584_DIR / "SignedH9CoreSoundness584Deg7.lean", core7_content)

    # Return Python Part3B list of rules293 (281 + v2_extra) for SignedH9Solver sharding
    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    rules281 = v.decode_rules_hex(v.extract_lean_string(data586_src, "rules281Hex"))
    rules281_s20 = [v.Part3B(r.nU, r.nV, r.weight // 126, r.subsU, r.subsV) for r in rules281]
    extra_p3b = [
        v.Part3B(
            nu,
            nv,
            w,
            [v.Sub(v.Range(*sp), v.Range(*hat), [v.Range(*f) for f in fans]) for (sp, hat, fans) in su],
            [],
        )
        for (_, nu, nv, w, su, _) in v2_extra
    ]
    return rules281_s20 + extra_p3b


def dump_lean_293_deg7_tables() -> Tuple[str, str, str, str]:
    """Use Lean #eval to emit exact normal-form literal reprs of outPos293_7, outNegClq281 7, buildPosSubTable293_7, buildNegSubTable281 7."""
    lean_bin = find_lean_bin()
    build_584 = LEAN584_DIR / ".build"
    build_584.mkdir(parents=True, exist_ok=True)
    lp_init = ":".join([
        str(build_584),
        str(LEAN585_DIR / ".build"),
        str(ROUTE1_DIR / ".build"),
        str(REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        str(REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        str(REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        str(REPO_ROOT / "FourColor" / ".build"),
    ])
    env = os.environ.copy()
    env["LEAN_PATH"] = lp_init
    # Ensure Rules293Data.olean is compiled so `#eval` runs in ~1s!
    r293_ol = build_584 / "Rules293Data.olean"
    r293_src = LEAN584_DIR / "Rules293Data.lean"
    if not r293_ol.is_file() or r293_src.stat().st_mtime > r293_ol.stat().st_mtime:
        subprocess.run(
            ["nice", "-n", "5", str(lean_bin), "-R", str(LEAN584_DIR), "-o", str(r293_ol), str(r293_src)],
            env=env,
            check=True,
        )
    code = """
import Rules293Data
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

def fmtV5 {α : Type} (f : α → String) (v : Vec5 α) : String :=
  "(" ++ f v.1 ++ ", " ++ f v.2.1 ++ ", " ++ f v.2.2.1 ++ ", " ++ f v.2.2.2.1 ++ ", " ++ f v.2.2.2.2 ++ ")"
def fmtG {α : Type} (f : α → String) (g : Vec5 (Vec5 α)) : String :=
  fmtV5 (fmtV5 f) g
def fmtT {α : Type} (f : α → String) (t : Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α)) : String :=
  "(" ++ fmtG f t.1 ++ ",\\n  " ++ fmtG f t.2.1 ++ ",\\n  " ++ fmtG f t.2.2.1 ++ ",\\n  " ++ fmtG f t.2.2.2 ++ ")"

#eval IO.println "===OUTPOS==="
#eval IO.println (reprStr outPos293_7)
#eval IO.println "===OUTNEG==="
#eval IO.println (reprStr (outNegClq281 7))
#eval IO.println "===POSTBL==="
#eval IO.println (fmtT reprStr buildPosSubTable293_7)
#eval IO.println "===NEGTBL==="
#eval IO.println (fmtT reprStr (buildNegSubTable281 7))
#eval IO.println "===END==="
"""
    res = subprocess.run(["nice", "-n", "5", str(lean_bin), "--stdin"], input=code, text=True, capture_output=True, env=env, check=True)
    out = res.stdout

    def between(a: str, b: str) -> str:
        return out.split(a, 1)[1].split(b, 1)[0].strip()

    return (
        between("===OUTPOS===", "===OUTNEG==="),
        between("===OUTNEG===", "===POSTBL==="),
        between("===POSTBL===", "===NEGTBL==="),
        between("===NEGTBL===", "===END==="),
    )


def gen_deg07_584_and_wrappers(rules293_s20: List[v.Part3B]) -> dict:
    t0 = time.time()
    d = 7
    num_shards = 32
    split_thresh = 4000

    out_pos_s, out_neg_s, pos_tbl_s, neg_tbl_s = dump_lean_293_deg7_tables()

    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    cp3125_s20 = [x // 126 for x in v.decode_signed_hex6_array(v.extract_lean_string(data586_src, "cp3125Hex"))]
    topo = json.loads((ROUTE1_DIR / "signed_h9_586_topo_embs.json").read_text(encoding="utf-8"))

    topo7_584 = [it for it in topo["7"] if it["cid"] not in (299, 315)]
    assert len(topo7_584) == 522
    sorted_items = sorted(topo7_584, key=lambda it: (it["cid"], len(it["b2"])))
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
    solver = p.SignedH9Solver(d, rules293_s20, cp3125_s20)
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

    ns = "SignedH9D07_584"
    base_name = "SignedH9Deg07_584Base"

    base_lines = [
        "import Active584Data",
        "import Rules293Data",
        "",
        f"/-! Pre-normalized `rules293` tables and `cid_asc`-sorted `topoEmbs` for degree `7` (`584` configs, `{len(sorted_items)}` topoEmbs, `0` occurrences of `299` or `315`). -/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584",
        "",
        f"def outPos : List OutRule := {out_pos_s}",
        f"def outNegClq : List InClique := {out_neg_s}",
        f"def posTbl : PosSubTable :=\n  {pos_tbl_s}",
        f"def negTbl : NegSubTable :=\n  {neg_tbl_s}",
        "",
        "theorem outPos_ok : (outPos293_7 == outPos) = true := by decide +kernel",
        "theorem outNegClq_ok : (outNegClq281 7 == outNegClq) = true := by decide +kernel",
        "theorem posTbl_ok : beqPosSubTable buildPosSubTable293_7 posTbl = true := by decide +kernel",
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
        "theorem ok_embs : checkEmbsActive584 7 embs = true := by decide +kernel",
        "",
        f"end {ns}",
        "",
    ]
    write_if_changed(LEAN584_DIR / f"{base_name}.lean", "\n".join(base_lines))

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
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584",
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
        write_if_changed(LEAN584_DIR / f"SignedH9Deg07_584_{j}.lean", "\n".join(sh_lines))

    mast_lines = [f"import SignedH9Deg07_584_{j}" for j in range(num_shards)]
    mast_lines += [
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584",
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
    write_if_changed(LEAN584_DIR / "SignedH9Deg07_584.lean", "\n".join(mast_lines))

    # Wrappers for d = 5, 6, 8, 9, 10, 11, 12, 13, 14 (0 occurrences of cid=299 or cid=315!)
    other_degs = [5, 6, 8, 9, 10, 11, 12, 13, 14]
    w_lines = ["import Active584Data"] + [f"import SignedH9Deg{dd:02d}" for dd in other_degs]
    w_lines += [
        "",
        "/-!",
        "# SignedH9DegWrappers584: Pure-Kernel `isActive584` Embedding Verification for `d ∈ {5, 6, 8..14}`",
        "",
        "Confirms via `decide +kernel` that BOTH `cid = 299` AND `cid = 315` appear `0` times in",
        "`SignedH9D05, 06, 08..14.embs`, upgrading `SignedH9DXX.ok_embs` (`checkEmbsActive586`) to",
        "`checkEmbsActive584` in `< 1s` total without recompiling a single `d != 7` shard.",
        "-/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 20000000",
        "",
    ]
    for dd in other_degs:
        ns_old = f"SignedH9D{dd:02d}"
        ns_new = f"SignedH9D{dd:02d}_584"
        w_lines += [
            f"namespace {ns_new}",
            "open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub584",
            f"private theorem all_584 : {ns_old}.embs.all (fun e => isActive584 e.1) = true := by decide +kernel",
            f"theorem ok_embs : checkEmbsActive584 {dd} {ns_old}.embs = true :=",
            f"  checkEmbsActive584_of_586 {ns_old}.ok_embs all_584",
            f"theorem ok_dp : checkDegSignedDP {dd} {ns_old}.outPos {ns_old}.outNegClq {ns_old}.posTbl {ns_old}.negTbl {ns_old}.embs = true :=",
            f"  {ns_old}.ok_dp",
            f"end {ns_new}",
            "",
        ]
    write_if_changed(LEAN584_DIR / "SignedH9DegWrappers584.lean", "\n".join(w_lines))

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


def gen_soundness_and_main584() -> None:
    snd_src = (ROUTE1_DIR / "SignedH9DPSoundness586.lean").read_text(encoding="utf-8").splitlines()
    # Keep lines 1..811 of `SignedH9DPSoundness586.lean` (`φ_281`, `deg_le_14_of_pos_281`, `dartNet281_eq_buildUbGen`, `verifyEmbPure_req_bounds`),
    # swapping ONLY `import VerifiedRot586` -> `import VerifiedRot584\nimport SignedH9CoreSoundness584Deg7`,
    # then append our crisp `rules293` Kirchhoff + `dartNet_φ293_eq_φ281_of_deg_ne_7` + `DegreeCert584` bridge!
    idx_cut = next(i for i, ln in enumerate(snd_src) if ln.startswith("/-- Per-degree pure-kernel (`by decide +kernel`) signed Circular DP certificate"))
    prefix_lines = []
    for ln in snd_src[:idx_cut]:
        if ln == "import VerifiedRot586":
            prefix_lines.append("import VerifiedRot584")
            prefix_lines.append("import SignedH9CoreSoundness584Deg7")
        elif ln == "open Route1Proto586 SignedH9DP586":
            prefix_lines.append("open Route1Proto586 SignedH9DP586 Route2Sub584")
        else:
            prefix_lines.append(ln)

    # Also extract `embPure_active586_of_evalCondIvDihV` (lines idx_emb_start .. idx_emb_end) and adapt `586 -> 584`!
    idx_emb_start = next(i for i, ln in enumerate(snd_src) if ln.startswith("private theorem embPure_active586_of_evalCondIvDihV"))
    idx_emb_end = next(i for i, ln in enumerate(snd_src) if ln.startswith("/-- Per-degree soundness bridge:"))
    emb_block = "\n".join(snd_src[idx_emb_start:idx_emb_end])
    PLACEHOLDER_DP_NS = "__KEEP_SIGNED_H9_DP_NS__"
    emb_584 = (
        emb_block.replace("SignedH9DP586.checkEmbsActive586_sound", "Route2Sub584.checkEmbsActive584_sound")
        .replace("SignedH9DP586.", f"{PLACEHOLDER_DP_NS}.")
        .replace("sphericalMap_mirror_mirror_586", "__KEEP_MIRR_X__")
        .replace("rotW_iter_dart_586", "__KEEP_ROTW_ITER_X__")
        .replace("rotW_mod_586", "__KEEP_ROTW_MOD_X__")
        .replace("divMod3Fast_spec_586", "__KEEP_DIVMOD_X__")
        .replace("verifyEmbPure_req_bounds_586", "__KEEP_REQBOUNDS_X__")
        .replace("list_map_range_getD_586", "__KEEP_LISTMAP_X__")
        .replace("586", "584")
        .replace("__KEEP_MIRR_X__", "sphericalMap_mirror_mirror_586")
        .replace("__KEEP_ROTW_ITER_X__", "rotW_iter_dart_586")
        .replace("__KEEP_ROTW_MOD_X__", "rotW_mod_586")
        .replace("__KEEP_DIVMOD_X__", "divMod3Fast_spec_586")
        .replace("__KEEP_REQBOUNDS_X__", "verifyEmbPure_req_bounds_586")
        .replace("__KEEP_LISTMAP_X__", "list_map_range_getD_586")
        .replace(PLACEHOLDER_DP_NS, "SignedH9DP586")
    )

    bridge_293 = f"""
/-! ## 4. `rules293` Transfer, `7 <-> 7` Invariance (`dartNet_φ293_eq_φ281_of_deg_ne_7`), & `584`-Config Bridge -/

noncomputable def outTransfer293 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransferList T e rules293.toList

noncomputable def φ_293 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransfer293 T e.symm - outTransfer293 T e

theorem φ_293_skew {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    φ_293 T e.symm + φ_293 T e = 0 := by
  unfold φ_293
  rw [Dart.symm_symm]
  omega

private theorem outTransferList_append_584 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    ∀ (a b : List Part3B),
      outTransferList T e (a ++ b) = outTransferList T e a + outTransferList T e b
  | [], _ => by simp [outTransferList]
  | p :: rest, b => by
      simp only [List.cons_append, outTransferList, outTransferList_append_584 T e rest]; omega

theorem outTransfer293_eq_add_extra12 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    outTransfer293 T e = outTransfer281 T e + outTransferList T e extra12_77 := by
  unfold outTransfer293 outTransfer281
  rw [rules293_toList_eq_append, outTransferList_append_584]

/-- Any rule satisfying `ruleOnly77` fires ONLY on darts `e` with `deg(e.fst) = 7 ∧ deg(e.snd) = 7`! -/
theorem ruleFiresAtDart_eq_false_of_ruleOnly77 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    {{p : Part3B}} (hp : ruleOnly77 p = true)
    (hnot77 : ¬ (T.graph.degree e.fst = 7 ∧ T.graph.degree e.snd = 7)) :
    ruleFiresAtDart T e p = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  apply hnot77
  unfold ruleOnly77 at hp
  dsimp only at hp
  simp only [Bool.and_eq_true, Nat.beq_eq] at hp
  have hnU7 : p.nU = 7 := hp.1.1.1.1.1.1
  have hlo7 : (p.subsU.getD 2 default).sp.lo = 7 := hp.2.1
  have hhi7 : (p.subsU.getD 2 default).sp.hi = 7 := hp.2.2
  unfold ruleFiresAtDart at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hf
  have hdegU : T.graph.degree e.fst = 7 := hf.1.1.2.trans hnU7
  have hsub2 := hf.2 2 (by omega)
  rw [hnU7] at hsub2
  unfold subFiresAtSpoke at hsub2
  change ((p.subsU.getD 2 default).sp.contains (clampedDeg T (oneRing T e 0)) && _ && _) = true at hsub2
  simp only [Bool.and_eq_true] at hsub2
  have hspC := hsub2.1.1
  have hor0 : oneRing T e 0 = e.snd := rfl
  rw [hor0] at hspC
  unfold Range.contains at hspC
  rw [hlo7, hhi7, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hspC
  have hcl7 : clampedDeg T e.snd = 7 := by omega
  exact ⟨hdegU, deg_eq_of_clampedDeg_le_8 hcl7 (by decide)⟩

theorem outTransfer293_eq_outTransfer281_of_not_77 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    (hnot77 : ¬ (T.graph.degree e.fst = 7 ∧ T.graph.degree e.snd = 7)) :
    outTransfer293 T e = outTransfer281 T e := by
  rw [outTransfer293_eq_add_extra12]
  have hzero : ∀ ps : List Part3B, (∀ p ∈ ps, ruleOnly77 p = true) → outTransferList T e ps = 0 := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
        unfold outTransferList ruleTerm
        rw [ruleFiresAtDart_eq_false_of_ruleOnly77 T e (hps p List.mem_cons_self) hnot77,
            ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        simp
  rw [hzero extra12_77 extra12_mem_only77, add_zero]

theorem φ_293_eq_φ_281_of_fst_ne_7 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    (hne7 : T.graph.degree e.fst ≠ 7) :
    φ_293 T e = φ_281 T e := by
  unfold φ_293 φ_281
  have h1 : outTransfer293 T e = outTransfer281 T e :=
    outTransfer293_eq_outTransfer281_of_not_77 T e (fun h => hne7 h.1)
  have h2 : outTransfer293 T e.symm = outTransfer281 T e.symm :=
    outTransfer293_eq_outTransfer281_of_not_77 T e.symm (fun h => hne7 h.2)
  rw [h1, h2]

/-- **Key 10-Line Invariance Lemma (`dartNet_φ293_eq_φ281_of_deg_ne_7`)**:
Every vertex `v` of degree `!= 7` has IDENTICAL net charge under `rules293` and `rules281`! -/
theorem dartNet_φ293_eq_φ281_of_deg_ne_7 {{m : ℕ}} (T : SphericalMap m) (v : Fin m)
    (hne7 : T.graph.degree v ≠ 7) :
    dartNet T (φ_293 T) v = dartNet T (φ_281 T) v := by
  classical
  unfold dartNet
  apply Finset.sum_congr rfl
  intro e he
  have hfst : e.fst = v := (Finset.mem_filter.mp he).2
  exact φ_293_eq_φ_281_of_fst_ne_7 T e (hfst ▸ hne7)

attribute [local irreducible] Route2Sub584.rules293 Route2Sub584.mirrorPerm293

private theorem outTransferList_arr_eq_finSum_293 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    (arr : Array Part3B) (hszArr : arr.size = 293) :
    outTransferList T e arr.toList = ∑ i : Fin 293, ruleTerm T e (arr.getD i.val default) := by
  have hsz : arr.toList.length = 293 := by rw [Array.length_toList]; exact hszArr
  rw [outTransferList_eq_sum_fin_281 T e arr.toList]
  refine Fintype.sum_equiv (finCongr hsz) _ _ (fun i => ?_)
  exact congrArg (ruleTerm T e) (array_getD_toList_281 arr i.val default)

theorem outTransfer293_eq_finSum {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    outTransfer293 T e = ∑ i : Fin 293, ruleTerm T e (rules293.getD i.val default) :=
  outTransferList_arr_eq_finSum_293 T e rules293 rules293_size_ok

theorem outTransfer293_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    outTransfer293 T.mirror (toMirrorDart T e) = outTransfer293 T e := by
  rw [outTransfer293_eq_finSum, outTransfer293_eq_finSum]
  have hinv := mirrorPerm293_ok
  unfold checkMirrorInv293 at hinv
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hinv
  have hval := rules293_valid_ok
  unfold checkRulesValid293 at hval
  rw [Bool.and_eq_true, List.all_eq_true] at hval
  have hinvSpec : ∀ x < 293,
      (mirrorPerm293.getD x 999 < 293 ∧ mirrorPerm293.getD (mirrorPerm293.getD x 999) 999 = x) ∧
      mirrorPart3B (rules293.getD x default) = rules293.getD (mirrorPerm293.getD x 999) default := by
    intro x hx
    have h := hinv.2 x (List.mem_range.mpr hx)
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at h
    exact h
  have hvalSpec : ∀ x < 293, validRulePure (rules293.getD x default) = true :=
    fun x hx => hval.2 x (List.mem_range.mpr hx)
  let σ : Fin 293 ≃ Fin 293 :=
    {{ toFun := fun i => ⟨mirrorPerm293.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      invFun := fun i => ⟨mirrorPerm293.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      left_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2 }}
  rw [← Fintype.sum_equiv σ _
      (fun j => ruleTerm T.mirror (toMirrorDart T e) (rules293.getD j.val default))
      (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hmirrEq : mirrorPart3B (rules293.getD i.val default) =
      rules293.getD (σ i).val default := (hinvSpec i.val i.isLt).2
  have hpv : validRulePure (rules293.getD i.val default) = true := hvalSpec i.val i.isLt
  unfold ruleTerm
  rw [← hmirrEq, ruleFiresAtDart_mirror htri hmin e hpv]
  rfl

theorem φ_293_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    φ_293 T.mirror (toMirrorDart T e) = φ_293 T e := by
  unfold φ_293
  have hsymm : (toMirrorDart T e).symm = toMirrorDart T e.symm := rfl
  rw [hsymm, outTransfer293_mirror htri hmin e.symm, outTransfer293_mirror htri hmin e]

theorem dartNet_φ293_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    dartNet T.mirror (φ_293 T.mirror) v = dartNet T (φ_293 T) v := by
  classical
  change (∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v),
            φ_293 T.mirror (toMirrorDart T d)) =
    ∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v), φ_293 T d
  exact Finset.sum_congr rfl (fun d _ => φ_293_mirror htri hmin d)

/-- **Dihedral-Canonical Positive-Charge Vertex & Anchor Dart for `rules293` (`SCALE = 20`)**. -/
theorem exists_canon_pos_dart_293 {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        isCanonLinkPure (linkListOf T' D0) = true ∧
        0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_293 T') D0.fst := by
  classical
  obtain ⟨v0, hv0⟩ := spherical_kirchhoff_exists_pos_discharged_vertex T hInt6 20
    (by decide) (φ_293 T) (φ_293_skew T)
  set d := T.graph.degree v0
  have hd5 : 5 ≤ d := hInt6.minDeg v0
  obtain ⟨w0, hw0⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp (by omega)
  let e0 : T.Dart := ⟨(v0, w0), hw0⟩
  have he0_fst : e0.fst = v0 := rfl
  let cands : List (Bool × ℕ) :=
    (List.range d).map (false, ·) ++ (List.range d).map (true, ·)
  have hcands_ne : cands ≠ [] := by simp [cands]; omega
  let evalCand : Bool × ℕ → List ℕ := fun (isM, r) =>
    if isM then linkListOf T.mirror (toMirrorDart T ((⇑T.rotation.next)^[r] e0))
    else linkListOf T ((⇑T.rotation.next)^[r] e0)
  have hCandFalse : ∀ r i, i < d →
      (evalCand (false, r)).getD i 0 = clampedDeg T (oneRing T e0 ((i + r) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.graph.degree er.fst = d := by rw [hfst]
    change (linkListOf T er).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi, oneRing_iter_dart, ← oneRing_mod T e0 (i + r), he0_fst]
  have hCandTrue : ∀ r i, i < d →
      (evalCand (true, r)).getD i 0 = clampedDeg T (oneRing T e0 ((r + d - i % d) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.mirror.graph.degree (toMirrorDart T er).fst = d := by
      change T.graph.degree er.fst = d; rw [hfst]
    change (linkListOf T.mirror (toMirrorDart T er)).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi]
    have hcl : ∀ v, clampedDeg T.mirror v = clampedDeg T v := fun _ => rfl
    rw [hcl, oneRing_mirror, show T.graph.degree er.fst = d by rw [hfst],
        oneRing_iter_dart, ← oneRing_mod T e0, he0_fst]
    congr 2
    rw [Nat.mod_eq_of_lt hi]
    by_cases hi0 : i = 0
    · subst hi0; simp [d]
    · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
      have : d - i + r = r + d - i := by omega
      rw [this]
  have hCandLen : ∀ p, (evalCand p).length = d := by
    rintro ⟨isM, r⟩
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    cases isM
    · change (linkListOf T er).length = d
      unfold linkListOf; rw [hfst]; simp [d]
    · change (linkListOf T.mirror (toMirrorDart T er)).length = d
      unfold linkListOf
      change ((List.range (T.graph.degree er.fst)).map _).length = d
      rw [hfst]; simp [d]
  obtain ⟨⟨bStar, rStar⟩, hmemStar, hminStar⟩ := exists_min_by_cmpLex evalCand cands hcands_ne
  have hrStar : rStar < d := by
    simp [cands] at hmemStar
    rcases hmemStar with h | h <;> exact h.1
  have hCanon : isCanonLinkPure (evalCand (bStar, rStar)) = true := by
    unfold isCanonLinkPure
    dsimp only
    rw [hCandLen (bStar, rStar)]
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    intro s hs
    cases bStar with
    | false =>
      let pRot : Bool × ℕ := (false, (rStar + s) % d)
      let pRev : Bool × ℕ := (true, (rStar + s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((i + s) % d) 0) =
          evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ his]
        have h2 := hCandFalse ((rStar + s) % d) i (by simpa using hi1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((s + d - i % d) % d) 0) =
          evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ hidx]
        have h2 := hCandTrue ((rStar + s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt hi_lt]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [show (rStar + s) % d + d - i = (rStar + s) % d + (d - i) by omega,
                        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [eRot, eRev]
      exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
    | true =>
      let pRot : Bool × ℕ := (true, (rStar + d - s) % d)
      let pRev : Bool × ℕ := (false, (rStar + d - s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((i + s) % d) 0) =
          evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ his]
        have h2 := hCandTrue ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (i + s) % d) % d = (rStar + 2 * d - (i + s)) % d := by
          by_cases hlt : i + s < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + 2 * d - (i + s) = (rStar + d - (i + s)) + d by omega,
                Nat.add_mod_right]
          · have hlt2 : i + s - d < d := by omega
            have hmod : (i + s) % d = i + s - d := by
              have his_eq : i + s = (i + s - d) + d := by omega
              conv_lhs => rw [his_eq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod, show rStar + d - (i + s - d) = rStar + 2 * d - (i + s) by omega]
        rw [h1]
        conv_rhs => rw [show (rStar + d - s) % d + d - i = (rStar + d - s) % d + (d - i) by omega,
                        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((s + d - i % d) % d) 0) =
          evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ hidx]
        have h2 := hCandFalse ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (s + d - i) % d) % d = (i + (rStar + d - s)) % d := by
          by_cases hlt : s + d - i < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + d - (s + d - i) = i + rStar - s by omega]
            have : i + (rStar + d - s) = (i + rStar - s) + d := by omega
            rw [this, Nat.add_mod_right]
          · have hlt2 : s - i < d := by omega
            have hmod : (s + d - i) % d = s - i := by
              rw [show s + d - i = (s - i) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; congr 1; omega
        rw [h1]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
      rw [eRot, eRev]
      exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
  cases bStar with
  | false =>
    let D0 : T.Dart := (⇑T.rotation.next)^[rStar] e0
    have hfst : D0.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T, Or.inl rfl, hInt6, D0, hCanon, ?_⟩
    rwa [hfst]
  | true =>
    let er : T.Dart := (⇑T.rotation.next)^[rStar] e0
    let D0 : T.mirror.Dart := toMirrorDart T er
    have hfst : er.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T.mirror, Or.inr rfl, hInt6M, D0, hCanon, ?_⟩
    have hdegM : T.mirror.graph.degree D0.fst = T.graph.degree v0 := by
      change T.graph.degree er.fst = T.graph.degree v0; rw [hfst]
    have hfstM : D0.fst = v0 := hfst
    rw [hdegM, hfstM, dartNet_φ293_mirror hInt6.triangulated hInt6.minDeg v0]
    exact hv0

/-- **3-Line `d ≥ 15` Tail Elimination for `rules293`**:
If `deg(D0.fst) != 7`, `dartNet_φ293_eq_φ281_of_deg_ne_7` reduces directly to `deg_le_14_of_pos_281`! -/
theorem deg_le_14_of_pos_293 {{m : ℕ}} {{T' : SphericalMap m}}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_293 T') D0.fst) :
    5 ≤ T'.graph.degree D0.fst ∧ T'.graph.degree D0.fst ≤ 14 := by
  by_cases h7 : T'.graph.degree D0.fst = 7
  · omega
  · rw [dartNet_φ293_eq_φ281_of_deg_ne_7 T' D0.fst h7] at hPos
    exact deg_le_14_of_pos_281 hI6 D0 hPos

theorem dartNet293_eq_sum_sectors {{m : ℕ}} (T' : SphericalMap m) (D0 : T'.Dart) :
    let d := T'.graph.degree D0.fst
    dartNet T' (φ_293 T') D0.fst =
      (∑ i ∈ Finset.range d, outTransfer293 T' (dartW T' D0 i)) -
      (∑ i ∈ Finset.range d, outTransfer293 T' ((⇑T'.rotation.next)^[i] D0)) := by
  classical
  set d := T'.graph.degree D0.fst
  have hd_pos : 0 < d := (T'.graph.degree_pos_iff_exists_adj D0.fst).mpr ⟨D0.snd, D0.adj⟩
  obtain ⟨hp, hinj⟩ := orbitN (M := T') (v := D0.fst) (d := d) rfl D0 rfl
  set S := (Finset.univ : Finset T'.Dart).filter (fun e => e.fst = D0.fst)
  have hbij : ∑ e ∈ S, φ_293 T' e = ∑ i ∈ Finset.range d, φ_293 T' ((⇑T'.rotation.next)^[i] D0) := by
    symm
    refine Finset.sum_bij (fun i _ => (⇑T'.rotation.next)^[i] D0) ?_ ?_ ?_ ?_
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iterate_next_fst T' i D0
    · intro i hi j hj heq
      exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := T'.rotation.cyclic D0 e he.symm
      refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
      rw [iterate_mod_period hp, hk]
    · intros; rfl
  unfold dartNet
  change (∑ e ∈ S, φ_293 T' e) = _
  rw [hbij]
  have hsymm : ∀ i, ((⇑T'.rotation.next)^[i] D0).symm = dartW T' D0 i := by
    intro i; rw [oneRing_dart_iter]; rfl
  have hsplit : ∀ i ∈ Finset.range d,
      φ_293 T' ((⇑T'.rotation.next)^[i] D0) =
        outTransfer293 T' (dartW T' D0 i) - outTransfer293 T' ((⇑T'.rotation.next)^[i] D0) := by
    intro i _; unfold φ_293; rw [hsymm i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]

theorem dartNet293_deg7_eq_buildUbGen {{m : ℕ}} {{T' : SphericalMap m}}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd7 : T'.graph.degree D0.fst = 7) :
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL 7 id
    let ub := buildUbGen rules293.toList 7 linkL
    dartNet T' (φ_293 T') D0.fst =
      DampedB2Core.evalInstListLocal α ub.1 - DampedB2Core.evalInstListLocal α ub.2 := by
  dsimp only
  rw [← evalInstList_eq_local_586, ← evalInstList_eq_local_586, dartNet293_eq_sum_sectors T' D0]
  have hd5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have hd20 : T'.graph.degree D0.fst ≤ 20 := by omega
  have hLenL : (linkListOf T' D0).length = T'.graph.degree D0.fst := by simp [linkListOf]
  have hLink59 : ∀ u < T'.graph.degree D0.fst,
      5 ≤ (linkListOf T' D0).getD u 5 ∧ (linkListOf T' D0).getD u 5 ≤ 9 := by
    intro u hu
    have h0 : (linkListOf T' D0).getD u 5 = (linkListOf T' D0).getD u 0 := by
      unfold List.getD
      have hu' : u < (linkListOf T' D0).length := by omega
      simp [List.getElem?_eq_getElem hu']
    rw [h0]; unfold linkListOf; rw [list_map_range_getD_586 _ hu]
    exact clampedDeg_bounds hmin _
  have hInOne : ∀ i < T'.graph.degree D0.fst,
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i rules293.toList).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i rules293.toList).2 =
        outTransfer293 T' (dartW T' D0 i) := by
    intro i hi
    apply buildInSectorPure_eval_eq D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i rules293.toList
    intro p hp
    exact fitRulePure_incoming_iff htri hmin D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i
      hd5 hd20 hi hLenL hLink59 rfl
      (fun ⟨h6, h8⟩ => ⟨rfl, fun r hr => by
        have hmod : (i + r) % T'.graph.degree D0.fst < T'.graph.degree D0.fst := Nat.mod_lt _ (by omega)
        unfold linkListOf; rw [list_map_range_getD_586 _ hmod, oneRing_mod]
        rfl⟩)
      rfl
      (by
        dsimp only [id]
        set d := T'.graph.degree D0.fst
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega)
      rfl
      (by
        dsimp only [id]
        rw [Nat.add_mod ((i + 1) % _), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega])
      (fun u hu => by
        have hu_lt : u < T'.graph.degree D0.fst := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
          · exact hi
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
        exact list_map_range_getD_586 _ hu_lt)
      (Route2Sub584.rules293_mem_valid p hp)
  have hInAll : ∀ (is : List ℕ), (∀ i ∈ is, i < T'.graph.degree D0.fst) →
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen rules293.toList (T'.graph.degree D0.fst) (linkListOf T' D0) is).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen rules293.toList (T'.graph.degree D0.fst) (linkListOf T' D0) is).2 =
        (is.map (fun i => outTransfer293 T' (dartW T' D0 i))).foldr (· + ·) 0 := by
    intro is his
    induction is with
    | nil => simp [buildInAllGen, evalInstList]
    | cons i rest ih =>
      have h1 := hInOne i (his i List.mem_cons_self)
      have h2 := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.foldr_cons]
      exact evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
        (buildInAllGen.eq_2 rules293.toList (T'.graph.degree D0.fst) (linkListOf T' D0) i rest) h1 h2
  have hInEq := hInAll (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
  rw [list_foldr_map_range_eq_sum_586] at hInEq
  have hOutEq :
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) rules293.toList).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) rules293.toList).2 =
        - ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransfer293 T' ((⇑T'.rotation.next)^[i] D0) := by
    have hGen : ∀ ps : List Part3B, (∀ p ∈ ps, validRulePure p = true) →
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
            (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps).1 -
          evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
            (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps).2 =
          - ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps := by
      intro ps hps
      induction ps with
      | nil => simp [buildOutAllPure, evalInstList, outTransferList]
      | cons p rest ih =>
        have h1 := buildOutSectorPure_eval_eq htri hmin D0 (hps p List.mem_cons_self)
          (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
        dsimp only at h1
        have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        rw [list_foldr_map_range_eq_sum_586] at h1
        have h3 := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
          (buildOutAllPure.eq_2 (T'.graph.degree D0.fst) (linkListOf T' D0) p rest) h1 h2
        rw [h3]
        have hsum : ∑ i ∈ Finset.range (T'.graph.degree D0.fst),
            outTransferList T' ((⇑T'.rotation.next)^[i] D0) (p :: rest) =
            (∑ i ∈ Finset.range (T'.graph.degree D0.fst), ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p) +
            (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) rest) := by
          rw [← Finset.sum_add_distrib]; rfl
        rw [hsum]; omega
    exact hGen rules293.toList Route2Sub584.rules293_mem_valid
  rw [hd7] at hOutEq hInEq ⊢
  unfold buildUbGen
  simp only [show (5 ≤ 7 && 7 ≤ 8) = true from rfl, ite_true]
  have hUb := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _ rfl hOutEq hInEq
  dsimp only at hUb
  omega

{emb_584}

/-- Per-degree pure-kernel (`by decide +kernel`) signed Circular DP certificate for `584` configs (`rules293`). -/
structure DegreeCert584 (d : ℕ) where
  outPos : List DampedB2Core.OutRule
  outNegClq : List DampedB2Core.InClique
  posTbl : PosSubTable
  negTbl : NegSubTable
  embs : List DampedB2Core.EmbWildItem
  outPos_ok : ((if d == 7 then outPos293_7 else outPos281 d) == outPos) = true
  outNegClq_ok : (outNegClq281 d == outNegClq) = true
  posTbl_ok : beqPosSubTable (if d == 7 then buildPosSubTable293_7 else buildPosSubTable281 d) posTbl = true
  negTbl_ok : beqNegSubTable (buildNegSubTable281 d) negTbl = true
  ok_embs : checkEmbsActive584 d embs = true
  ok_dp : checkDegSignedDP d outPos outNegClq posTbl negTbl embs = true

theorem exists_active584_embPure_of_deg {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {{d : ℕ}} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_293 T') D0.fst)
    (cert : DegreeCert584 d) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive584 ec.cfgId = true ∧
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            VerifiedRot584.activeCfgs584 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have h59_0 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 0 ∧ (linkListOf T' D0).getD u 0 ≤ 9 := by
    intro u hu
    have hu' : u < (linkListOf T' D0).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simpa [linkListOf, hdEq] using clampedDeg_bounds hI6'.minDeg (oneRing T' D0 u)
  by_cases hd7 : d = 7
  · subst hd7
    have hNet := dartNet293_deg7_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 hdEq
    dsimp only at hNet
    rw [hdEq] at hPos
    have hPosUb : 0 < 20 * (6 - (7 : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) 7 id)
            (buildUbGen rules293.toList 7 (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) 7 id)
            (buildUbGen rules293.toList 7 (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      Route2Sub584.signedH9_extract_293_deg7
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        (by simpa using cert.outPos_ok) cert.outNegClq_ok
        (by simpa using cert.posTbl_ok) cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) 7 id) hPosUb
    exact embPure_active584_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih
  · have hEqNet := dartNet_φ293_eq_φ281_of_deg_ne_7 T' D0.fst (hdEq ▸ hd7)
    rw [hEqNet] at hPos
    have hNet := dartNet281_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 (by omega)
    dsimp only at hNet
    rw [hdEq] at hNet hPos
    have hPosUb : 0 < 20 * (6 - (d : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    have hbeqF : (d == 7) = false := beq_false_of_ne hd7
    have houtP : (outPos281 d == cert.outPos) = true := by simpa [hbeqF] using cert.outPos_ok
    have hposT : beqPosSubTable (buildPosSubTable281 d) cert.posTbl = true := by simpa [hbeqF] using cert.posTbl_ok
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      SignedH9DP586.signedH9_extract hd5 hd14
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        houtP cert.outNegClq_ok hposT cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosUb
    exact embPure_active584_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih

/-- **Complete `584`-Configuration Unavoidability Theorem (`rules293`)**. -/
theorem exists_active584_embPure_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d)
    {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive584 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot584.activeCfgs584 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr := by
  obtain ⟨T', hT'Choice, hI6', D0, hCanon, hPos⟩ := exists_canon_pos_dart_293 T hInt6 hInt6M
  obtain ⟨hd5, hd14⟩ := deg_le_14_of_pos_293 hI6' D0 hPos
  exact exists_active584_embPure_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 rfl hd5 hd14
    hCanon hPos (certs (T'.graph.degree D0.fst) hd5 hd14)

/-- Closes `VerifiedRot584.EmbWitnessUnavoidable584` using ONLY the `584` active configurations! -/
theorem embWitnessUnavoidable584_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d) :
    VerifiedRot584.EmbWitnessUnavoidable584 := by
  intro m T hI6 hI6M
  obtain ⟨T', hT', _hI6', D0, hd14, ec, reqs, _hAct584, hpure, hreqs⟩ :=
    exists_active584_embPure_of_certs certs T hI6 hI6M
  have hd100 : T'.graph.degree D0.fst ≤ 100 := Nat.le_trans hd14 (by decide)
  rcases hT' with rfl | rfl
  · exact Or.inl ⟨D0, ec, reqs, hd100, hpure, hreqs⟩
  · exact Or.inr ⟨D0, ec, reqs, hd100, hpure, hreqs⟩

/-- **Four-Color Theorem for `SphericalMap` via `584`-Config Signed Circular DP (`rules293`)**. -/
theorem four_color_spherical_of_signed584_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d)
    {{n : ℕ}} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot584.four_color_spherical_of_embWitness584
    (embWitnessUnavoidable584_of_certs certs) M

/-- **Four-Color Theorem for `PlaneMap` via `584`-Config Signed Circular DP (`rules293`)**. -/
theorem four_color_planeMap_of_signed584_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d)
    {{n : ℕ}} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot584.four_color_planeMap_of_embWitness584
    (embWitnessUnavoidable584_of_certs certs) M

end SimpleGraph.SphericalMap
"""
    snd584_full = "\n".join(prefix_lines) + "\n" + bridge_293
    write_if_changed(LEAN584_DIR / "SignedH9DPSoundness584.lean", snd584_full)

    ufc_lines = [
        "import SignedH9DPSoundness584",
        "import SignedH9Deg07_584",
        "import SignedH9DegWrappers584",
        "",
        "/-!",
        "# UnconditionalFourColor584: Zero-`native_decide`, Witness-Free `584`-Configuration Four-Color Theorem",
        "",
        "Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,",
        "`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY",
        "**`584` active reducible configurations** (`226 D + 358 C`, `584 ⊂ 585 ⊂ 586 ⊂ 633`, strictly `49` fewer",
        "than RSST's `633`, dropping `cid = 299` / `496.22803` and `cid = 315` / `1328.1032`) and **`293`",
        "mirror-closed signed discharging rules** (`150` schemas = `rules281 ++ extra12_77`, `SCALE = 20`,",
        "`max_cp = 12`, `tail_d0 = 15`).",
        "-/",
        "",
        "namespace UnconditionalFourColor584",
        "",
        "open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure",
        "open Route1Proto586 Route2Sub584",
        "",
    ]
    for dd in range(5, 15):
        if dd == 7:
            src_ns = "SignedH9D07_584"
            w_ns = "SignedH9D07_584"
        else:
            src_ns = f"SignedH9D{dd:02d}"
            w_ns = f"SignedH9D{dd:02d}_584"
        ufc_lines += [
            f"def cert{dd:02d} : DegreeCert584 {dd} :=",
            f"  ⟨{src_ns}.outPos, {src_ns}.outNegClq, {src_ns}.posTbl, {src_ns}.negTbl, {src_ns}.embs,",
            f"   {src_ns}.outPos_ok, {src_ns}.outNegClq_ok, {src_ns}.posTbl_ok, {src_ns}.negTbl_ok,",
            f"   {w_ns}.ok_embs, {w_ns}.ok_dp⟩",
            "",
        ]
    ufc_lines += [
        "/-- Complete `10 / 10` per-degree certificate family (`5 ≤ d ≤ 14`) for the `584`-configuration set. -/",
        "def allCerts584 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert584 d := fun d h5 h14 =>",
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
        "/-- Pure-kernel proof (`[]` axioms) that `isActive584` selects strictly `584` of the `633` RSST configs (`49` dropped). -/",
        "theorem active584_card_eq_584 :",
        "    ((List.range 633).filter Route2Sub584.isActive584).length = 584 :=",
        "  Route2Sub584.active584_card_eq_584",
        "",
        "/-- **In-Kernel `584`-Configuration Reducibility Strata (`226 D + 358 C`)**. -/",
        "theorem fastTangleRegistry584_strata :",
        "    FastTangleRegistry584.fastTangleRegistry584.D.length = 226 ∧",
        "    FastTangleRegistry584.fastTangleRegistry584.C.length = 358 :=",
        "  FastTangleRegistry584.fastTangleRegistry584_strata",
        "",
        "/-- **In-Kernel `584`-Configuration Reducibility Total (`D + C = 584`)**. -/",
        "theorem fastTangleRegistry584_total :",
        "    FastTangleRegistry584.fastTangleRegistry584.D.length +",
        "    FastTangleRegistry584.fastTangleRegistry584.C.length = 584 :=",
        "  FastTangleRegistry584.fastTangleRegistry584_total",
        "",
        "/-- **Unconditional `584`-Configuration Unavoidability Theorem**:",
        "Every internally 6-connected spherical triangulation `T` (with `Internally6 T.mirror`) contains an",
        "embedding witness whose configuration ID satisfies `isActive584 ec.cfgId = true` and passes",
        "`verifyEmbPure` strictly against `VerifiedRot584.activeCfgs584` (`49` dropped slots = `none`). -/",
        "theorem unavoidable_active584 {m : ℕ} (T : SphericalMap m)",
        "    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :",
        "    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧",
        "      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),",
        "        T'.graph.degree D0.fst ≤ 14 ∧",
        "        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),",
        "          isActive584 ec.cfgId = true ∧",
        "          verifyEmbPure (T'.graph.degree D0.fst)",
        "            ((List.range (T'.graph.degree D0.fst)).map fun j =>",
        "              min (T'.graph.degree (oneRing T' D0 j)) 9)",
        "            VerifiedRot584.activeCfgs584 ec = some reqs ∧",
        "          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=",
        "  exists_active584_embPure_of_certs allCerts584 T hInt6 hInt6M",
        "",
        "/-- **Unconditional Four-Color Theorem (`SphericalMap`, `584` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_spherical_584 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=",
        "  four_color_spherical_of_signed584_dp allCerts584 M",
        "",
        "/-- **Unconditional Four-Color Theorem (`PlaneMap`, `584` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_planeMap_584 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=",
        "  four_color_planeMap_of_signed584_dp allCerts584 M",
        "",
        "/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem (`584` Configurations, `0` `native_decide`)**. -/",
        "theorem four_color_fintype_584 {V : Type*} [Fintype V]",
        "    (G : SimpleGraph V)",
        "    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))",
        "    (hFills : R.Fills) :",
        "    G.Colorable 4 := by",
        "  obtain ⟨c⟩ := four_color_spherical_584 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩",
        "  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩",
        "",
        "end UnconditionalFourColor584",
        "",
    ]
    write_if_changed(LEAN584_DIR / "UnconditionalFourColor584.lean", "\n".join(ufc_lines))

    main_src = (ROUTE1_DIR / "Main586.lean").read_text(encoding="utf-8")
    main_584 = main_src.replace("586", "584").replace("47", "49")
    main_584 = "\n".join(ln for ln in main_584.splitlines() if not ln.startswith("#print axioms ")) + "\n"
    write_if_changed(LEAN584_DIR / "Main584.lean", main_584)


def main() -> None:
    LEAN584_DIR.mkdir(parents=True, exist_ok=True)
    gen_active584_data()
    gen_pure_certs584_03()
    gen_fast_tangle_584()
    rules293_s20 = gen_rules293_and_core_deg7()
    info7 = gen_deg07_584_and_wrappers(rules293_s20)
    gen_soundness_and_main584()
    (LEAN584_DIR / "deg07_584_shard_plan.json").write_text(json.dumps(info7, indent=2), encoding="utf-8")
    print(f"[gen_lean584] Generated all lean584 modules! d=7 info: {info7}")


if __name__ == "__main__":
    main()
