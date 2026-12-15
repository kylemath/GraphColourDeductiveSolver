#!/usr/bin/env python3
"""
Deterministic generator for the pure-kernel `N = 583` (`225 D + 358 C`, `50` below RSST's `633`)
Lean 4 proof inside `NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean583/`.

Active set (`583` total):
  - `582` RSST configurations (`584` minus `cid = 167` / `819.12253` and `cid = 295` / `488.35262`,
    so `51` RSST configs are dropped in total, including `[167, 295, 299, 315]` from `586`), PLUS
  - `1` custom `r = 14, m = 9` adjacent-edge (`|X| = 1`, `eqR = [], eqI = [(0, 1)]`) C-reducible
    configuration `dcSuper270Cfg` (`dc_super_270_r14_m9`, `pid = 5700`, slot `cid = 633`).

Rule set (`R = 319 = 281 + 38` at `SCALE = 20`, `163` mirror-paired schemas):
  - All `38` added rules have `nU = 7, nV = 0, w > 0`, `validRulePure = true`, and target spoke
    `subsU[2].sp.lo >= 7` (`34` are `7 -> 7`, `2` are `7 -> 8`, `2` are `7 -> 9+`).
  - Therefore `d = 5` and `d = 6` have `dartNet_φ319 = dartNet_φ281` identically (`0` recompile),
    `cp5Nat281 <= 12` holds unchanged across all `3,125` 5-grams (`KarpPure319.karp319_c2_ok`),
    `cp3Deg8` and `cp3Upper281` hold unchanged across all `d >= 8`, and `d = 8..14` reuse
    `SignedH9D08..14.embs` directly (`0` references to `167, 295, 299, 315, 633`)!

Zero `sorry`, zero `native_decide`, zero custom axioms. Reads `lean584/`, `lean585/`, and
`route1_586_kernel/` strictly READ-ONLY.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

LEAN583_DIR = Path(__file__).resolve().parent
SUB584_DIR = LEAN583_DIR.parent
LEAN584_DIR = SUB584_DIR / "lean584"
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
from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402


DC_SUPER_TOPO_ITEM = {
    "cid": 633,
    "phi": [1, 0, 7, 14, 4, 5, 6, 11, 27],
    "isPos": True,
    "shifts": [3, 0, 6, 1, 0, 0, 0, 2, 1],
    "sp": [[0, 5, 5], [3, 6, 6], [4, 7, 7], [5, 6, 6], [6, 7, 7]],
    "b2": [[10, 5, 5], [13, 5, 5], [26, 5, 5]],
}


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


def lean_init_path() -> str:
    return ":".join([
        str(LEAN583_DIR / ".build"),
        str(LEAN584_DIR / ".build"),
        str(LEAN585_DIR / ".build"),
        str(ROUTE1_DIR / ".build"),
        str(REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        str(REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        str(REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        str(REPO_ROOT / "FourColor" / ".build"),
    ])


def gen_active583_and_pure_certs() -> None:
    pool = load_pool_confs(ROUTE2_DIR / "unified_pool_r14_dc.txt")
    raw_5700, _ = pool[5700]
    assert raw_5700["name"] == "dc_super_270_r14_m9" and raw_5700["ring"] == 14 and raw_5700["m"] == 9
    degs_str = "#[" + ", ".join(str(len(r)) for r in raw_5700["rot"]) + "]"
    rot_rows = []
    for row in raw_5700["rot"]:
        items = [f"({'true' if k == 1 else 'false'}, {val})" for k, val in row]
        rot_rows.append("#[" + ", ".join(items) + "]")
    rot_str = "#[\n    " + ",\n    ".join(rot_rows) + "\n  ]"

    act_content = f"""import Active584Data

/-!
# Active583Data: Strictly `583`-Configuration Predicate (`582` RSST + `1` Custom `r = 14` C-Config)

Defines:
- `dcSuper270Cfg : ConfigSpec` (`id := 633, ring := 14, m := 9`, `dc_super_270_r14_m9` / `pid = 5700`),
- `isActive583 (cid : Nat) : Bool` (`582` RSST dropping `167, 295, 299, 315` + slot `633` = `583`,
  strictly `50` fewer than RSST's `633`),
- `active583_card_eq_583` (`[]` axioms in Lean 4's pure C++ kernel), and
- `checkEmbsActive583` supporting RSST trie lookup (`cid < 633`) plus `dcSuperTopoEmb` (`cid = 633` on `d = 7`).
-/

namespace Route2Sub583

open DischargingExec DampedB2Core Route1Proto586 SignedH9DP586 Route2Sub585 Route2Sub584

/-- Custom `r = 14, m = 9` adjacent-edge (`|X| = 1`, `eqI = [(0, 1)]`) C-reducible configuration
`dc_super_270_r14_m9` (`pid = 5700` in `unified_pool_r14_dc.txt`, assigned slot `id = 633`). -/
def dcSuper270Cfg : ConfigSpec := {{
  id := 633,
  ring := 14,
  m := 9,
  deg := {degs_str},
  rot := {rot_str}
}}

/-- Strictly `583` active configurations (`225 D + 358 C` across `0..633`: `582` RSST + `633`). -/
def isActive583 (cid : Nat) : Bool :=
  if Nat.beq cid 633 then true
  else if Nat.blt cid 633 then
    Route2Sub584.isActive584 cid && !Nat.beq cid 167 && !Nat.beq cid 295
  else false

set_option maxHeartbeats 2000000 in
/-- Pure-kernel proof (`[]` axioms) that `isActive583` selects strictly `583` of `0..633`. -/
theorem active583_card_eq_583 :
    ((List.range 634).filter isActive583).length = 583 := by
  decide +kernel

theorem isActive583_167_false : isActive583 167 = false := rfl
theorem isActive583_295_false : isActive583 295 = false := rfl
theorem isActive583_299_false : isActive583 299 = false := rfl
theorem isActive583_315_false : isActive583 315 = false := rfl
theorem isActive583_633_true  : isActive583 633 = true  := rfl

/-- Unique topological `d = 7` embedding of `dcSuper270Cfg` closing all `5` remaining `d = 7` links. -/
def dcSuperTopoEmb : EmbWildItem :=
  (633, [1, 0, 7, 14, 4, 5, 6, 11, 27], true, [3, 0, 6, 1, 0, 0, 0, 2, 1],
   [(0, 5, 5), (3, 6, 6), (4, 7, 7), (5, 6, 6), (6, 7, 7)],
   [(10, 5, 5), (13, 5, 5), (26, 5, 5)])

def checkOneEmb583 (d : Nat) (e : EmbWildItem) : Bool :=
  if Nat.beq e.1 633 then
    Nat.beq d 7 && (e == dcSuperTopoEmb)
  else
    checkOneEmbTrie d cfgTrie10 e

def checkEmbsActive583 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all fun e => isActive583 e.1 && checkOneEmb583 d e

theorem checkEmbsActive583_sound {{d : Nat}} {{embs : List EmbWildItem}}
    (h : checkEmbsActive583 d embs = true) :
    ∀ e ∈ embs, isActive583 e.1 = true ∧ checkOneEmb583 d e = true := by
  unfold checkEmbsActive583 at h
  rw [List.all_eq_true] at h
  intro e he
  have h1 := h e he
  rw [Bool.and_eq_true] at h1
  exact h1

private theorem checkEmbListTrie_mem_local {{d : Nat}} {{ct : BinTrie FastCfg}} :
    ∀ {{embs : List EmbWildItem}}, checkEmbListTrie d ct embs = true →
      ∀ e ∈ embs, checkOneEmbTrie d ct e = true
  | [], _, _, hm => nomatch hm
  | x :: xs, h, e, hm => by
      unfold checkEmbListTrie at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact h.1
      · exact checkEmbListTrie_mem_local h.2 e hrest

theorem checkEmbsActive583_of_586 {{d : Nat}} {{embs : List EmbWildItem}}
    (h586 : checkEmbsActive586 d embs = true)
    (hAll583 : embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true) :
    checkEmbsActive583 d embs = true := by
  unfold checkEmbsActive586 at h586
  rw [Bool.and_eq_true] at h586
  unfold checkEmbsActive583
  rw [List.all_eq_true] at hAll583 ⊢
  intro e he
  have ha := hAll583 e he
  rw [Bool.and_eq_true, Bool.not_eq_true'] at ha
  have ht := checkEmbListTrie_mem_local h586.2 e he
  rw [Bool.and_eq_true]
  refine ⟨ha.1, ?_⟩
  unfold checkOneEmb583
  rw [ha.2]
  exact ht

end Route2Sub583
"""
    write_if_changed(LEAN583_DIR / "Active583Data.lean", act_content)

    # PureCerts583_09.lean (drops cid = 167 from shard 09)
    batches_09 = [
        [17], [22], [25, 27, 81, 84, 150], [196], [221], [267], [289],
        [321], [335, 353, 411], [445], [490], [511], [518], [594],
    ]
    assert all(167 not in b for b in batches_09) and sum(len(b) for b in batches_09) == 20
    _emit_pure_shard("09", batches_09, "167")

    # PureCerts583_15.lean (drops cid = 295 from shard 15)
    batches_15 = [
        [4, 33, 42], [95], [118, 157], [179], [204], [227], [274],
        [341, 360, 417], [454], [521], [535], [559], [604],
    ]
    assert all(295 not in b for b in batches_15) and sum(len(b) for b in batches_15) == 18
    _emit_pure_shard("15", batches_15, "295")

    # PureCerts583_633.lean (certifies custom C-config dcSuper270Cfg at cid = 633)
    p633 = """import FastTangleData633
import Active583Data

/-! # PureCerts583_633: Pure-Kernel `checkPureCCert` Verification of `dcSuper270Cfg` (`cid = 633`, `r = 14, m = 9`) -/

namespace PureCerts583
open FastTangleData633 Route2Sub583

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def dcSuperSpec : SpecEntry :=
  let cf := confOfSpec dcSuper270Cfg
  (633, cf, some ([], [(0, 1)], buildLbl 14 9 [] [(0, 1)]))

theorem dcSuper_ccert_ok : checkSpec dcSuperSpec = true := by
  decide +kernel

end PureCerts583
"""
    write_if_changed(LEAN583_DIR / "PureCerts583_633.lean", p633)


def _emit_pure_shard(tag: str, batches: List[List[int]], dropped_lbl: str) -> None:
    list_expr = " ++ ".join("[" + ", ".join(str(x) for x in b) + "]" for b in batches)
    lines = [
        "import FastTangleData633",
        "",
        f"/-! # PureCerts583_{tag} (`cid = {dropped_lbl}` removed, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/",
        "",
        "namespace PureCerts583",
        "open FastTangleData633",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"def shardIds583_{tag} : List Nat := {list_expr}",
        "",
    ]
    sub_names = []
    for k, b in enumerate(batches):
        nm = f"sub583_{tag}_{k}"
        sub_names.append(nm)
        b_str = "[" + ", ".join(str(x) for x in b) + "]"
        lines.append(f"private theorem {nm} : checkIds {b_str} = true := by decide +kernel")
    lines.append("")
    expr = sub_names[0]
    for nm in sub_names[1:]:
        expr = f"checkIds_append ({expr}) {nm}"
    lines.append(f"theorem shard583_{tag}_ok : checkIds shardIds583_{tag} = true :=")
    lines.append(f"  {expr}")
    lines.append("")
    lines.append("end PureCerts583")
    lines.append("")
    write_if_changed(LEAN583_DIR / f"PureCerts583_{tag}.lean", "\n".join(lines))


def gen_fast_tangle_and_rot_583() -> None:
    imps = []
    shard_id_refs = []
    shard_ok_refs = []
    for i in range(32):
        if i == 3:
            imps.append("import PureCerts584_03")
            shard_id_refs.append("PureCerts584.shardIds584_03")
            shard_ok_refs.append("shard584_03_ok")
        elif i == 9:
            imps.append("import PureCerts583_09")
            shard_id_refs.append("PureCerts583.shardIds583_09")
            shard_ok_refs.append("shard583_09_ok")
        elif i == 15:
            imps.append("import PureCerts583_15")
            shard_id_refs.append("PureCerts583.shardIds583_15")
            shard_ok_refs.append("shard583_15_ok")
        elif i == 19:
            imps.append("import PureCerts585_19")
            shard_id_refs.append("PureCerts585.shardIds585_19")
            shard_ok_refs.append("shard585_19_ok")
        else:
            imps.append(f"import PureCerts586_{i:02d}")
            shard_id_refs.append(f"PureCerts586.shardIds586_{i:02d}")
            shard_ok_refs.append(f"shard586_{i:02d}_ok")
    imps.append("import PureCerts583_633")
    imps.append("import Active583Data")

    cov_ids_expr = " ++\n  ".join(shard_id_refs)
    cov_ok_expr = f"({shard_ok_refs[0]})"
    for ref in shard_ok_refs[1:]:
        cov_ok_expr = f"checkIds_append ({cov_ok_expr}) {ref}"

    ftc_content = "\n".join(imps) + f"""

/-!
# FastTangleCerts583: Aggregated Pure-Kernel `583`-Configuration Certificate Theorem

Combines the `28` untouched active shards (`PureCerts586_*`), `PureCerts585_19` (`299` removed),
`PureCerts584_03` (`315` removed), `PureCerts583_09` (`167` removed), `PureCerts583_15` (`295` removed),
and `PureCerts583_633` (`dcSuper270Cfg` at `cid = 633`) into `allSpecs583_ok : ∀ s ∈ allSpecs583, checkSpec s = true`
with ZERO `native_decide`, ZERO `sorry`, and ZERO references to `167, 295, 299, 315`, or `633` proof constants.
-/

namespace FastTangleCerts583
open FastTangleData633 PureCerts586 PureCerts585 PureCerts584 PureCerts583 Route2Sub583

set_option maxRecDepth 2000000

def getSpec583 (cid : Nat) : SpecEntry :=
  if Nat.beq cid 633 then dcSuperSpec else getSpec cid

/-- The `583` active configuration IDs in canonical increasing order (`582` RSST + `633`). -/
def activeIds583 : List Nat :=
  (List.range 634).filter isActive583

/-- The `583` active configuration & contraction specifications (`225 D + 358 C`). -/
def allSpecs583 : List SpecEntry :=
  activeIds583.map getSpec583

private def coveredRsstIds582 : List Nat :=
  {cov_ids_expr}

private theorem checkIds_mem {{ids : List Nat}} (h : checkIds ids = true) {{cid : Nat}}
    (hm : cid ∈ ids) : checkSpec (getSpec cid) = true := by
  unfold checkIds at h
  exact List.all_eq_true.mp h cid hm

private theorem coveredRsstIds582_ok : checkIds coveredRsstIds582 = true :=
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

private theorem all_active582_rsst_covered :
    ((List.range 633).filter isActive583).all (fun i => hasNat i coveredRsstIds582) = true := by
  decide +kernel

theorem checkSpec_getSpec583_of_mem_activeIds583 {{i : Nat}} (hi : i ∈ activeIds583) :
    checkSpec (getSpec583 i) = true := by
  unfold activeIds583 at hi
  rw [List.mem_filter, List.mem_range] at hi
  unfold getSpec583
  by_cases h633 : i = 633
  · subst h633
    simp only [Nat.beq_refl, ite_true]
    exact dcSuper_ccert_ok
  · have hbeqF : Nat.beq i 633 = false := Bool.eq_false_iff.mpr fun hc => h633 (Nat.eq_of_beq_eq_true hc)
    simp only [hbeqF, Bool.false_eq_true, ite_false]
    have hlt : i < 633 := by omega
    have hmem582 : i ∈ (List.range 633).filter isActive583 :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hi.2⟩
    exact checkIds_mem coveredRsstIds582_ok
      (mem_of_hasNat (List.all_eq_true.mp all_active582_rsst_covered i hmem582))

theorem allSpecs583_ok : ∀ s ∈ allSpecs583, checkSpec s = true := by
  intro s hs
  unfold allSpecs583 at hs
  rw [List.mem_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact checkSpec_getSpec583_of_mem_activeIds583 hi

end FastTangleCerts583
"""
    write_if_changed(LEAN583_DIR / "FastTangleCerts583.lean", ftc_content)

    # FastTangleRegistry583.lean (`225 D + 358 C = 583`)
    reg_src = (ROUTE1_DIR / "FastTangleRegistry586.lean").read_text(encoding="utf-8")
    reg_583 = (
        reg_src.replace("586", "583")
        .replace("227", "225")
        .replace("359", "358")
        .replace("47", "50")
    )
    write_if_changed(LEAN583_DIR / "FastTangleRegistry583.lean", reg_583)

    # VerifiedRotPure583.lean (`cfgs634List := rsst633Configs.toList ++ [dcSuper270Cfg]`, `List.range 634`, `getSpec583`)
    vrp_src = (ROUTE1_DIR / "VerifiedRotPure586.lean").read_text(encoding="utf-8")
    vrp_583 = (
        vrp_src.replace("open Route1Proto586 ", "open Route2Sub583 ")
        .replace("getSpec i", "getSpec583 i")
        .replace(".map getSpec", ".map getSpec583")
        .replace("List.range 633", "List.range 634")
        .replace("rsst633Configs.toList", "(rsst633Configs.toList ++ [dcSuper270Cfg])")
        .replace("586", "583")
        .replace("227", "225")
        .replace("359", "358")
        .replace("47", "50")
    )
    write_if_changed(LEAN583_DIR / "VerifiedRotPure583.lean", vrp_583)

    # VerifiedRot583.lean (`cfgs634Array := rsst633Configs.push dcSuper270Cfg`)
    vr_content = """import VerifiedRotPure583
import EmbWitnessToRotOcc

/-!
# VerifiedRot583: Strictly 583-Config Pure-Kernel Rotation Registry & Forward Induction Gate

Connects `fastTangleRegistry583` (`225 D + 358 C = 583`), `verifiedRot583`, `activeCfgs583`
(`634` slots: `582` active RSST + `51` dropped RSST = `none` + slot `633` = `some dcSuper270Cfg`),
and the 25-link pure-kernel `verifyEmbPure` table for `dcSuperTopoEmb` on `d = 7`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace VerifiedRot583

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec
open FastTangleData633 FastTangleCerts583 FastTangleRegistry583 VerifiedRotPure583
open Route2Sub583 DCheck DCheck.R2 TangleEngine

def cfgs634Array : Array ConfigSpec :=
  (DischargingExec.rsst633Configs.toList ++ [dcSuper270Cfg]).toArray

/-- Active-`583` configuration table (`634` slots: `51` dropped RSST slots explicitly `none`, slot `633` = `some dcSuper270Cfg`). -/
def activeCfgs583 : Array (Option ConfigSpec) :=
  cfgs634Array.map fun c =>
    if isActive583 c.id then some c else none

/-- Strictly `583` raw rotation specifications (`582` RSST + `dcSuper270Cfg`). -/
def rotSpecs583 : List (ℕ × RawRot) :=
  ((DischargingExec.rsst633Configs.toList ++ [dcSuper270Cfg]).filter fun c => isActive583 c.id).map fun c =>
    (c.id, c.rot.map Array.toList)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  VerifiedRotPure583.pureHdrs583_0 VerifiedRotPure583.pureHdrs583_1
  VerifiedRotPure583.pureHdrs583_2 VerifiedRotPure583.pureHdrs583_3

private theorem checkZipAll583_append :
    ∀ (idx : Nat) (h1 h2 : List (Option PureHdr583)) (c1 c2 : List ConfigSpec),
      checkZipAll583 idx h1 c1 = true →
      checkZipAll583 (idx + h1.length) h2 c2 = true →
      checkZipAll583 idx (h1 ++ h2) (c1 ++ c2) = true
  | _, [], _, [], _, _, h_2 => by simpa using h_2
  | _, [], _, _ :: _, _, h_1, _ => nomatch h_1
  | _, _ :: _, _, [], _, h_1, _ => nomatch h_1
  | idx, none :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll583, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (none :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll583_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩
  | idx, some h :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll583, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (some h :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll583_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩

private theorem rot_all583_ok :
    checkZipAll583 0 pureHeaders583 (rsst633Configs.toList ++ [dcSuper270Cfg]) = true := by
  unfold pureHeaders583
  have hl0 := pureHdrs583_0_len
  have hl1 := pureHdrs583_1_len
  have hl2 := pureHdrs583_2_len
  set L := rsst633Configs.toList ++ [dcSuper270Cfg]
  have h01 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1)
      (L.take 160 ++ (L.drop 160).take 160) = true := by
    refine checkZipAll583_append 0 pureHdrs583_0 pureHdrs583_1 _ _ rot583_chunk0_ok ?_
    simpa [hl0] using rot583_chunk1_ok
  have hL320 : L.take 160 ++ (L.drop 160).take 160 = L.take 320 := by
    simpa using (List.take_add (l := L) (i := 160) (j := 160)).symm
  rw [hL320] at h01
  have h012 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2)
      (L.take 320 ++ (L.drop 320).take 160) = true := by
    refine checkZipAll583_append 0 (pureHdrs583_0 ++ pureHdrs583_1) pureHdrs583_2 _ _ h01 ?_
    simpa [hl0, hl1] using rot583_chunk2_ok
  have hL480 : L.take 320 ++ (L.drop 320).take 160 = L.take 480 := by
    simpa using (List.take_add (l := L) (i := 320) (j := 160)).symm
  rw [hL480] at h012
  have h0123 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2 ++ pureHdrs583_3)
      (L.take 480 ++ L.drop 480) = true := by
    refine checkZipAll583_append 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2)
      pureHdrs583_3 _ _ h012 ?_
    simpa [hl0, hl1, hl2] using rot583_chunk3_ok
  rwa [List.take_append_drop] at h0123

private theorem checkZipAll583_length_eq :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true → hs.length = cs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, hz => nomatch hz
  | _, _ :: _, [], hz => nomatch hz
  | idx, none :: hs, _ :: cs, hz => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll583_length_eq (idx + 1) hs cs hz.2)
  | idx, some _ :: hs, _ :: cs, hz => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll583_length_eq (idx + 1) hs cs hz.2)

private theorem checkZipAll583_cid :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length), (cs[j]'hj).id = idx + j
  | _, _, [], _, _, hj => nomatch hj
  | _, [], _ :: _, hz, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      cases j with
      | zero => exact Nat.eq_of_beq_eq_true hz.1.1
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll583_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega
  | idx, some h :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      cases j with
      | zero =>
          have h1 := hz.1.2
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll583_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega

private theorem lookupRawRot_of_zip583 :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length),
        isActive583 (idx + j) = true →
        lookupRawRot ((cs.filter fun c => isActive583 c.id).map
            fun c => (c.id, c.rot.map Array.toList)) (idx + j) =
          some ((cs[j]'hj).rot.map Array.toList)
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true, Bool.not_eq_true'] at hz
      have hcid : c.id = idx := Nat.eq_of_beq_eq_true hz.1.1
      have hna : isActive583 idx = false := hz.1.2
      have hcf : isActive583 c.id = false := by rw [hcid]; exact hna
      simp only [List.filter_cons, hcf, Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp [hna] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip583 (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have ha : isActive583 idx = true := hz.1.1
      have hcid : c.id = idx := by
        have h1 := hz.1.2
        simp only [checkHdrCfg583, Bool.and_eq_true] at h1
        exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      have hcf : isActive583 c.id = true := by rw [hcid]; exact ha
      simp only [List.filter_cons, hcf, ite_true, List.map_cons]
      unfold lookupRawRot
      cases j with
      | zero => simp [hcid]
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have hne : (c.id == idx + (j' + 1)) = false := by
            rw [hcid]; apply beq_false_of_ne; omega
          simp only [List.find?_cons, hne]
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip583 (idx + 1) hs cs hz.2 j' hj' hact

private theorem checkZipAll583_get_some :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (hz : checkZipAll583 idx hs cs = true)
      (j : Nat) (hj : j < cs.length),
      isActive583 (idx + j) = true →
      ∃ h : PureHdr583,
        (hs[j]'(by rw [checkZipAll583_length_eq idx hs cs hz]; exact hj)) = some h ∧
        checkHdrCfg583 (idx + j) h (cs[j]'hj) = true
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true, Bool.not_eq_true'] at hz
      cases j with
      | zero => simp [hz.1.2] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll583_get_some (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      cases j with
      | zero => exact ⟨h, rfl, by simpa using hz.1.2⟩
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll583_get_some (idx + 1) hs cs hz.2 j' hj' hact

private theorem mem_filterD583_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (_hz : checkZipAll583 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf},
      (pid, cf) ∈ filterD583 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive583 (idx + j) = true ∧
        rotFullOK (Conf.of18 cf) (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterD583 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR, eqI, lbl) :: hs, c :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterD583 at hm
      by_cases hk : Nat.beq k 0 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
          subst hk0
          have h1 := hz.1.2
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem mem_filterC583_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (_hz : checkZipAll583 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      (pid, cf, eqR, eqI, lbl) ∈ filterC583 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive583 (idx + j) = true ∧
        checkCRot583 (Conf.of18 cf) eqR eqI lbl
          (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterC583 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR0, eqI0, lbl0) :: hs, c :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterC583 at hm
      by_cases hk : Nat.beq k 1 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · injection heq with hp hrest
          injection hrest with hcf hrest2
          injection hrest2 with hr hrest3
          injection hrest3 with hi hlbl
          subst hp; subst hcf; subst hr; subst hi; subst hlbl
          have hk1 : k = 1 := Nat.eq_of_beq_eq_true hk
          subst hk1
          have h1 := hz.1.2
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem get_mem_filter583 :
    ∀ (hs : List (Option PureHdr583)) (j : Nat) (hj : j < hs.length)
      {k pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      hs[j]'hj = some (k, pid, cf, eqR, eqI, lbl) →
      (k = 0 → (pid, cf) ∈ filterD583 hs) ∧
      (k = 1 → (pid, cf, eqR, eqI, lbl) ∈ filterC583 hs)
  | [], _, hj, _, _, _, _, _, _, _ => nomatch hj
  | none :: _, 0, _, _, _, _, _, _, _, hget => nomatch hget
  | some (k0, p0, cf0, r0, i0, l0) :: hs, 0, _, k, pid, cf, eqR, eqI, lbl, hget => by
      simp only [List.getElem_cons_zero, Option.some.injEq] at hget
      injection hget with hk hrest
      injection hrest with hp hrest2
      injection hrest2 with hcf hrest3
      injection hrest3 with hr hrest4
      injection hrest4 with hi hlbl
      subst hk; subst hp; subst hcf; subst hr; subst hi; subst hlbl
      refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
      · subst hk0; simp [filterD583]
      · subst hk1; simp [filterC583]
  | none :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter583 hs j hj' hget
      simpa [filterD583, filterC583] using ih
  | some (k0, p0, cf0, r0, i0, l0) :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter583 hs j hj' hget
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · unfold filterD583
        by_cases hb : Nat.beq k0 0 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.1 hk)
        · rw [ite_eq_right hb]; exact ih.1 hk
      · unfold filterC583
        by_cases hb : Nat.beq k0 1 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.2 hk)
        · rw [ite_eq_right hb]; exact ih.2 hk

def checkRot583 : Bool :=
  checkRotRegistry fastTangleRegistry583 rotSpecs583

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  FastTangleRegistry583.fastTangleRegistry583
  VerifiedRotPure583.pureHeaders583 in
theorem verifiedRot583_checks_ok :
    (checkRot583 &&
      checkActiveCfgsMatch activeCfgs583 fastTangleRegistry583 rotSpecs583) = true := by
  have hz := rot_all583_ok
  have hD_map := reg583_D_eq
  have hC_map := reg583_C_eq
  set cs := rsst633Configs.toList ++ [dcSuper270Cfg]
  have hspecs : rotSpecs583 =
      (cs.filter fun c => isActive583 c.id).map (fun c => (c.id, c.rot.map Array.toList)) := rfl
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · unfold checkRot583 checkRotRegistry
    rw [hspecs]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro e he
      have hmem : (e.poolId, e.cf) ∈ filterD583 pureHeaders583 := by
        rw [← hD_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterD583_exists 0 pureHeaders583 cs hz hmem
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]; exact hrot
    · intro e he
      have hmem : (e.poolId, e.cf, e.eqR, e.eqI, e.lbl) ∈ filterC583 pureHeaders583 := by
        rw [← hC_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterC583_exists 0 pureHeaders583 cs hz hmem
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]
      simpa [checkCRot583] using hrot
  · unfold checkActiveCfgsMatch activeCfgs583 cfgs634Array
    rw [hspecs]
    simp only [Array.size_map, List.size_toArray, List.all_eq_true, List.mem_range]
    intro cid hcid_raw
    have hcid_cs : cid < cs.length := hcid_raw
    have hcid_arr : cid < cs.toArray.size := by rw [List.size_toArray]; exact hcid_cs
    have hget_arr : (cs.toArray.map fun c => if isActive583 c.id then some c else none)[cid]? =
        some (if isActive583 (cs[cid]'hcid_cs).id then some (cs[cid]'hcid_cs) else none) := by
      rw [Array.getElem?_eq_getElem (by simpa using hcid_arr), Array.getElem_map]
      rfl
    have hcid_eq : (cs[cid]'hcid_cs).id = cid := by
      simpa using checkZipAll583_cid 0 pureHeaders583 cs hz cid hcid_cs
    rw [hget_arr, hcid_eq]
    cases hact : isActive583 cid
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]
      have hact0 : isActive583 (0 + cid) = true := by simpa using hact
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hlk
      have hlen_hs : pureHeaders583.length = cs.length :=
        checkZipAll583_length_eq 0 pureHeaders583 cs hz
      have hcid_hs : cid < pureHeaders583.length := by rw [hlen_hs]; exact hcid_cs
      obtain ⟨hdr, hget_hdr, hhdr⟩ :=
        checkZipAll583_get_some 0 pureHeaders583 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hhdr
      rcases hdr with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have hflt := get_mem_filter583 pureHeaders583 cid hcid_hs hget_hdr
      simp only [checkHdrCfg583, Bool.and_eq_true, Nat.ble_eq] at hhdr
      have hpid : pid = cid := Nat.eq_of_beq_eq_true hhdr.1.1.1.1
      have hm_eq : cf.m = (cs[cid]'hcid_cs).m := Nat.eq_of_beq_eq_true hhdr.1.1.2
      have hk_le : k ≤ 1 := hhdr.1.2
      rw [hpid] at hflt
      simp only [hlk, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      rcases (show k = 0 ∨ k = 1 by omega) with hk | hk
      · left
        have hmD : (cid, cf) ∈ fastTangleRegistry583.D.map (fun e => (e.poolId, e.cf)) := by
          rw [hD_map]; exact hflt.1 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmD
        rcases Prod.mk.inj heq with ⟨hp, hcf⟩
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩
      · right
        have hmC : (cid, cf, eqR, eqI, lbl) ∈
            fastTangleRegistry583.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) := by
          rw [hC_map]; exact hflt.2 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmC
        injection heq with hp hrest
        injection hrest with hcf _
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩

/-- Pure-kernel 25-link `verifyEmbPure` table for `dcSuperTopoEmb` (`cid = 633` on `d = 7`). -/
def checkDcSuperEmb25 : Bool :=
  [5, 6, 7, 8, 9].all fun l1 =>
  [5, 6, 7, 8, 9].all fun l2 =>
    verifyEmbPure 7 [5, l1, l2, 6, 7, 6, 7] activeCfgs583 (DampedB2Core.toEmbCert dcSuperTopoEmb) ==
      some [(106, 5), (103, 5), (212, 5)]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 40000000 in
theorem dcSuper_verifyEmbPure_25_ok : checkDcSuperEmb25 = true := by
  decide +kernel

theorem dcSuper_verifyEmbPure_of_bounds {l1 l2 : ℕ}
    (h1_5 : 5 ≤ l1) (h1_9 : l1 ≤ 9) (h2_5 : 5 ≤ l2) (h2_9 : l2 ≤ 9) :
    verifyEmbPure 7 [5, l1, l2, 6, 7, 6, 7] activeCfgs583 (DampedB2Core.toEmbCert dcSuperTopoEmb) =
      some [(106, 5), (103, 5), (212, 5)] := by
  have hok := dcSuper_verifyEmbPure_25_ok
  unfold checkDcSuperEmb25 at hok
  have hm1 : l1 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by simp; omega
  have hm2 : l2 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by simp; omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hok l1 hm1) l2 hm2)

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  VerifiedRotPure583.pureHeaders583 in
/-- For every active RSST ID `cid < 633`, `activeCfgs583[cid]? = activeCfgs633[cid]?`. -/
theorem activeCfgs583_getElem?_eq_of_active_lt_633 {cid : ℕ}
    (hlt633 : cid < 633) (hAct : isActive583 cid = true) :
    activeCfgs583[cid]? = activeCfgs633[cid]? := by
  unfold activeCfgs583 activeCfgs633 cfgs634Array
  have hrsst_sz : rsst633Configs.size = 633 := by decide +kernel
  have hlt_rsst : cid < rsst633Configs.size := by omega
  have hcs633 : cid < rsst633Configs.toList.length := by simpa using hlt_rsst
  set cs := rsst633Configs.toList ++ [dcSuper270Cfg]
  have hcs634 : cid < cs.length := by simp [cs]; omega
  have hcid_eq : (cs[cid]'hcs634).id = cid := by
    simpa using checkZipAll583_cid 0 pureHeaders583 cs rot_all583_ok cid hcs634
  have hget_eq : (cs[cid]'hcs634) = (rsst633Configs.toList[cid]'hcs633) :=
    List.getElem_append_left hcs633
  let f : ConfigSpec → Option ConfigSpec := fun c => if isActive583 c.id then some c else none
  have hszL : cid < (cs.toArray.map f).size := by simp [cs]; omega
  have hszR : cid < (rsst633Configs.map fun c => some c).size := by simpa using hlt_rsst
  have hLHS : ((rsst633Configs.toList ++ [dcSuper270Cfg]).toArray.map f)[cid]? =
      some (if isActive583 (cs[cid]'hcs634).id then some (cs[cid]'hcs634) else none) := by
    change (cs.toArray.map f)[cid]? = _
    rw [Array.getElem?_eq_getElem hszL, Array.getElem_map]
    rfl
  have hRHS : (rsst633Configs.map fun c => some c)[cid]? =
      some (some (rsst633Configs.toList[cid]'hcs633)) := by
    rw [Array.getElem?_eq_getElem hszR, Array.getElem_map]
    rfl
  change ((rsst633Configs.toList ++ [dcSuper270Cfg]).toArray.map f)[cid]? =
    (rsst633Configs.map fun c => some c)[cid]?
  rw [hLHS, hRHS, hcid_eq, hAct]
  simp [hget_eq]

theorem verifyEmbPure_activeCfgs583_of_activeCfgs633 {d : ℕ} {link : List ℕ}
    {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hlt633 : ec.cfgId < 633) (hAct : isActive583 ec.cfgId = true)
    (h633 : verifyEmbPure d link activeCfgs633 ec = some reqs) :
    verifyEmbPure d link activeCfgs583 ec = some reqs := by
  unfold verifyEmbPure at h633 ⊢
  rw [activeCfgs583_getElem?_eq_of_active_lt_633 hlt633 hAct]
  exact h633

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs633
  activeCfgs583 rotSpecs583 checkActiveCfgsMatch

theorem checkRot583_ok : checkRot583 = true :=
  bool_and_left verifiedRot583_checks_ok

def verifiedRot583 : VerifiedRotRegistry fastTangleRegistry583 :=
  ⟨rotSpecs583, checkRot583_ok⟩

theorem activeCfgs583_match_rot583 :
    checkActiveCfgsMatch activeCfgs583 fastTangleRegistry583 verifiedRot583.specs = true :=
  bool_and_right verifiedRot583_checks_ok

def EmbWitnessUnavoidable583 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs583 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs583 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc583_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable583) :
    verifiedRot583.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot583 activeCfgs583_match_rot583
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot583
      (hasRotOcc_of_verifyEmbPure verifiedRot583 activeCfgs583_match_rot583
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness583
    (hU : EmbWitnessUnavoidable583) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot583.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc583_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness583
    (hU : EmbWitnessUnavoidable583) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness583 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot583
"""
    write_if_changed(LEAN583_DIR / "VerifiedRot583.lean", vr_content)


def gen_rules319_karp_and_core_soundness() -> List[v.Part3B]:
    rul_p = SUB584_DIR / "champion_rules.txt"
    scale_M, parts = vs.load_rules_exact(rul_p)
    assert scale_M == 20 and len(parts) == 319
    added_38 = parts[281:]

    v2_extra = []
    for (tag, nu, nv, w, su, sv) in added_38:
        if nv == 7:
            assert nu == 7 and w < 0
            su_pos = tuple(sv[(j - 2) % 7] for j in range(7))
            v2_extra.append((tag + "_rev", 7, 0, -w, su_pos))
        else:
            assert nu == 7 and nv == 0 and w > 0
            v2_extra.append((tag, 7, 0, w, su))

    schema_lines = []
    for k_idx, idx in enumerate(range(0, 38, 2)):
        tag, _, _, w, su = v2_extra[idx]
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
        comma = "," if k_idx < 18 else ""
        schema_lines.append(f"  ⟨false, 7, {w}, [{c_str}]⟩{comma} -- {tag}")

    joined_schemas = "\n".join(schema_lines)
    r319_content = f"""import SignedH9DP586

/-!
# Rules319Data: `163` Signed Schemas (`319` Oriented Rules = `rules281 ++ extra38` at `SCALE = 20`)

Extends `Route1Proto586.schemas144` (`281` rules) with `19` chiral positive `nU = 7` schemas
(`schemasExtra19`, `38` oriented rules `extra38`) from `champion_rules.txt`:
- Every added rule has `nU = 7`, `nV = 0`, positive weight (`+1` or `+2`), `validRulePure = true`,
  and target spoke `subsU[2].sp.lo ≥ 7`.
- Consequently:
  1. `outNegClq` and `negTbl` are `100%` unchanged across ALL degrees `d = 5..14`!
  2. Every vertex of degree `d ∈ {{5, 6}}` (`d < 7`) has `dartNet_φ319 = dartNet_φ281` identically!
  3. `cp3Deg8` still upper-bounds `buildPosSubTable319 8` (`cp3_deg8_319_table_ok`)!

Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

namespace Route2Sub583

open DischargingExec DischargingPure DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

def schemasExtra19 : List RuleSchema := [
{joined_schemas}
]

def extra38 : List Part3B := (expandSchemas schemasExtra19).toList

def schemas163 : List RuleSchema := schemas144 ++ schemasExtra19

def rules319 : Array Part3B := expandSchemas schemas163
def mirrorPerm319 : Array Nat := mirrorPermOfSchemas schemas163

theorem rules319_toList_eq_append :
    rules319.toList = rules281.toList ++ extra38 := by
  simp only [rules319, rules281, schemas163, extra38, expandSchemas, List.flatMap_append]

def checkMirrorInv319 : Bool :=
  (rules319.size == 319) &&
  (mirrorPerm319.size == 319) &&
  (List.range 319).all fun i =>
    let j := mirrorPerm319.getD i 999
    decide (j < 319) &&
    (mirrorPerm319.getD j 999 == i) &&
    (mirrorPart3B (rules319.getD i default) == rules319.getD j default)

def checkRulesValid319 : Bool :=
  (rules319.size == 319) &&
  (List.range 319).all fun i => validRulePure (rules319.getD i default)

def checkRulesNegNoR2_319 : Bool :=
  rules319.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p

/-- Structural predicate certifying that `p` is a valid positive `7 -> (>= 7)` rule. -/
def ruleFrom7ToGe7 (p : Part3B) : Bool :=
  Nat.beq p.nU 7 &&
  Nat.beq p.nV 0 &&
  Nat.beq p.subsU.size 7 &&
  isPosWeight p.weight &&
  validRulePure p &&
  Nat.ble 7 (p.subsU.getD 2 default).sp.lo

def checkExtra38From7ToGe7 : Bool :=
  Nat.beq extra38.length 38 && extra38.all ruleFrom7ToGe7

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_size_ok : rules319.size = 319 := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm319_ok : checkMirrorInv319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_valid_ok : checkRulesValid319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_neg_noR2_ok : checkRulesNegNoR2_319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem extra38_from7_toGe7_ok : checkExtra38From7ToGe7 = true := by decide +kernel

theorem extra38_mem_from7_toGe7 : ∀ p ∈ extra38, ruleFrom7ToGe7 p = true := by
  have h := extra38_from7_toGe7_ok
  unfold checkExtra38From7ToGe7 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-! ## Compiled Tables for `rules319` (`outNegClq` & `negTbl` identical to `rules281` for all `d`!) -/

def outPos319 (d : Nat) : List OutRule :=
  if Nat.beq d 7 then
    outPos281 7 ++ (extra38.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p)
  else
    outPos281 d

def rawPos319 (d L : Nat) : List InRule :=
  if Nat.beq L 7 then
    rawPos281 d 7 ++ extra38.filterMap (compileInAtDegSigned d 0 7 true)
  else
    rawPos281 d L

def posSubCell319 (d L lp ln : Nat) : List InClique :=
  buildMutexCliques (collapseR2Rules d (narrowInSec3 d lp L ln (rawPos319 d L)))

def buildPosSubGrid319 (d L : Nat) : PosSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => posSubCell319 d L lp ln

def buildPosSubTable319 (d : Nat) : PosSubTable :=
  (buildPosSubGrid281 d 5, buildPosSubGrid281 d 6, buildPosSubGrid319 d 7, buildPosSubGrid281 d 8)

def checkCp3Deg8_319 : Bool :=
  let tbl := buildPosSubTable319 8
  (outNegClq281 8).isEmpty &&
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
    Nat.ble (sumCliquesMax (getPosSub tbl (c + 5) (b + 5) (dd + 5)) 0) (cp3Deg8 b c dd)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem cp3_deg8_319_table_ok : checkCp3Deg8_319 = true := by decide +kernel

end Route2Sub583
"""
    write_if_changed(LEAN583_DIR / "Rules319Data.lean", r319_content)

    # KarpPure319.lean (`c = 2` check for `rules319`, reusing `KarpPure281` for `c = 0, 1, 3`!)
    karp319_content = """import KarpPure281
import Rules319Data

/-!
# KarpPure319: Pure-Kernel Signed 5-Gram Karp Verification for `rules319` (`c = 2` / `L = 7`)

Since `extra38` only adds rules with `nU = 7` (`L = 7`, i.e. `c = 2`), `c ∈ {0, 1, 3}` are
identical to `KarpPure281.karp_c0_ok, karp_c1_ok, karp_c3_ok`. Here we verify `c = 2` (`625`
5-grams) in Lean 4's pure C++ kernel (`by decide +kernel`, `0` axioms), proving `cp5Nat281 ≤ 12`
still bounds all `3,125` 5-grams of `rules319`!
-/

namespace KarpPure319

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586
open KarpPure281 Route2Sub583

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def checkKarp319AtC2 : Bool :=
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3, 4].all fun dd =>
    let posSub := posSubCell319 10 7 (b + 5) (dd + 5)
    let negSub := negSubCell281 10 7 (b + 5) (dd + 5)
    [0, 1, 2, 3, 4].all fun a =>
    [0, 1, 2, 3, 4].all fun e =>
      checkOne5Gram posSub negSub a b 2 dd e

theorem karp319_c2_ok : checkKarp319AtC2 = true := by decide +kernel

end KarpPure319
"""
    write_if_changed(LEAN583_DIR / "KarpPure319.lean", karp319_content)

    # Extract `buildInSectorPure_transfer_10` lines 4531..5033 READ-ONLY from `SignedH9CoreSoundness586.lean`
    # and generalize `rules281.toList` -> `(ps : List Part3B)`!
    cs586_lines = (ROUTE1_DIR / "SignedH9CoreSoundness586.lean").read_text(encoding="utf-8").splitlines()
    t10_start = next(i for i, ln in enumerate(cs586_lines) if ln.startswith("theorem buildInSectorPure_transfer_10 "))
    t10_end = next(i for i, ln in enumerate(cs586_lines[t10_start:], start=t10_start) if ln.strip() == "exact hlist rules281.toList")
    t10_block = "\n".join(cs586_lines[t10_start : t10_end + 1])
    t10_gen = (
        t10_block.replace(
            "theorem buildInSectorPure_transfer_10 {d i : Nat}",
            "theorem buildInSectorPure_transfer_10_gen (ps : List Part3B) {d i : Nat}",
        )
        .replace("rules281.toList", "ps")
        .replace("buildInSectorPure_cons", "buildInSectorPure_cons_583")
    )

    # Also extract `checkWordSignedDP_small_gen_sound` from `lean584/SignedH9CoreSoundness584Deg7.lean` READ-ONLY
    cs584_lines = (LEAN584_DIR / "SignedH9CoreSoundness584Deg7.lean").read_text(encoding="utf-8").splitlines()
    sm_start = next(i for i, ln in enumerate(cs584_lines) if ln.startswith("theorem checkWordSignedDP_small_gen_sound "))
    sm_end = next(i for i, ln in enumerate(cs584_lines[sm_start:], start=sm_start) if ln.startswith("attribute [local irreducible]"))
    small_gen_block = "\n".join(cs584_lines[sm_start:sm_end]).replace("_584", "_583")

    core583_content = f"""import SignedH9CoreSoundness586
import Rules319Data
import KarpPure319
import Active583Data

/-!
# SignedH9CoreSoundness583: Pure-Kernel (`Init`-Only) `7 ≤ d ≤ 14` Soundness for `rules319`

Proves `out319_sound`, `sector319_tables_sound`, `karp_319_sector_bound_10`, `karp_319_sector_bound`,
and `signedH9_extract_319` (`7 ≤ d ≤ 14`) for `rules319 = rules281 ++ extra38` with ZERO `sorry`
and ZERO `native_decide`.
-/

namespace Route2Sub583

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586 KarpPure319

set_option maxHeartbeats 4000000

theorem rules319_mem_valid : ∀ p ∈ rules319.toList, validRulePure p = true := by
  rw [rules319_toList_eq_append]
  intro p hp
  rcases List.mem_append.mp hp with h281 | h38
  · exact SignedH9DP586.rules281_mem_valid p h281
  · have hg := extra38_mem_from7_toGe7 p h38
    unfold ruleFrom7ToGe7 at hg
    simp only [Bool.and_eq_true] at hg
    exact hg.1.2

private theorem nat_beq_false_583 {{a b : Nat}} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem nat_ble_false_583 {{a b : Nat}} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)

private theorem getNatD_eq_getD_583 : ∀ (l : List Nat) (u dflt : Nat), getNatD l u dflt = l.getD u dflt
  | [], _, dflt => by simp [getNatD]
  | _ :: xs, u, dflt => by cases u <;> simp [getNatD, getNatD_eq_getD_583 xs]

private theorem evalOutList_append_583 (v : Nat → Nat) :
    ∀ a b : List OutRule, evalOutList v (a ++ b) = evalOutList v a + evalOutList v b
  | [], _ => by simp [evalOutList]
  | (w, cs) :: rest, b => by
      simp only [List.cons_append, evalOutList, evalOutList_append_583 v rest b]; omega

private theorem buildOutAllPure_append_583 (d : Nat) (link : List Nat) (a b : List Part3B) :
    buildOutAllPure d link (a ++ b) =
      ((buildOutAllPure d link a).1 ++ (buildOutAllPure d link b).1,
       (buildOutAllPure d link a).2 ++ (buildOutAllPure d link b).2) := by
  induction a with
  | nil => simp [buildOutAllPure]
  | cons p rest ih =>
      simp only [List.cons_append, buildOutAllPure, ih, List.append_assoc]

private theorem buildInSectorPure_cons_583 (d : Nat) (link : List Nat) (i : Nat) (p : Part3B) (ps : List Part3B) :
    buildInSectorPure d link i (p :: ps) =
      let (pl, ml) := buildInSectorPure d link i ps
      match fitRulePure d link false i p with
      | none => (pl, ml)
      | some cs =>
        if p.weight > 0 then ({{ conds := cs, hubW := (i : Int), weight := p.weight }} :: pl, ml)
        else (pl, {{ conds := cs, hubW := (i : Int), weight := -p.weight }} :: ml) := rfl

private theorem buildInSectorPure_append_583 (d : Nat) (link : List Nat) (i : Nat) (a b : List Part3B) :
    buildInSectorPure d link i (a ++ b) =
      ((buildInSectorPure d link i a).1 ++ (buildInSectorPure d link i b).1,
       (buildInSectorPure d link i a).2 ++ (buildInSectorPure d link i b).2) := by
  induction a with
  | nil => simp [buildInSectorPure]
  | cons p rest ih =>
      rw [List.cons_append, buildInSectorPure_cons_583, buildInSectorPure_cons_583, ih]
      cases fitRulePure d link false i p with
      | none => simp
      | some cs => by_cases hp : p.weight > 0 <;> simp [hp]

private theorem buildInAllGen_append_583 (ps : List Part3B) (d : Nat) (link : List Nat) (a b : List Nat) :
    buildInAllGen ps d link (a ++ b) =
      ((buildInAllGen ps d link a).1 ++ (buildInAllGen ps d link b).1,
       (buildInAllGen ps d link a).2 ++ (buildInAllGen ps d link b).2) := by
  induction a with
  | nil => simp [buildInAllGen]
  | cons i rest ih =>
      simp only [List.cons_append, buildInAllGen, ih, List.append_assoc]

private theorem buildInSectorPure_nil_of_ne_nU_583 (d : Nat) (link : List Nat) (i : Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ link.getD i 0) :
    buildInSectorPure d link i ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [buildInSectorPure_cons_583, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      have hf : fitRulePure d link false i p = none := by
        have hne' : p.nU ≠ link.getD i 0 := hne p List.mem_cons_self
        unfold fitRulePure; split
        · rfl
        · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
          intro ⟨_, hEq⟩; exact absurd hEq hne'
      simp [hf]

private theorem buildOutAllPure_nil_of_ne_nU_583 (d : Nat) (link : List Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ d) :
    buildOutAllPure d link ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have hsec : ∀ is : List Nat, buildOutSectorPure d link p is = ([], []) := by
        intro is; induction is with
        | nil => rfl
        | cons i isRest ihS =>
            unfold buildOutSectorPure
            rw [ihS]; dsimp only
            have hf : fitRulePure d link true i p = none := by
              have hne' : p.nU ≠ d := hne p List.mem_cons_self
              unfold fitRulePure; split
              · rfl
              · simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
                intro ⟨_, hEq⟩; exact absurd hEq hne'
            rw [hf]
      unfold buildOutAllPure
      rw [hsec (List.range d), ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      rfl

private theorem extra38_props {{p : Part3B}} (hp : p ∈ extra38) :
    p.nU = 7 ∧ isPosWeight p.weight = true ∧ validRulePure p = true := by
  have h := extra38_mem_from7_toGe7 p hp
  unfold ruleFrom7ToGe7 at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2, h.1.2⟩

attribute [local irreducible]
  Route1Proto586.rulesPos5 Route1Proto586.rulesNeg5
  Route1Proto586.rulesPos6 Route1Proto586.rulesNeg6
  Route1Proto586.rulesPos7 Route1Proto586.rulesNeg7
  Route1Proto586.rulesPos8 Route2Sub583.schemasExtra19

private theorem compileOutExtraPos_sound {{link : List Nat}} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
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
      rw [List.flatMap_cons, evalOutList_append_583, evalInstListLocal_append, hs1, ih1]
      exact ⟨rfl, by omega⟩

theorem out319_sound {{d : Nat}} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (evalOutList (valAt d link α) (outPos319 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules319.toList).2 ∧
    (evalCliquesSum (valAt d link α) (outNegClq281 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules319.toList).1 ∧
    SecMutex (valAt d link α) (outNegClq281 d) := by
  have h281 := out281_sound hd5 hd8 hlen h59 hα
  rw [rules319_toList_eq_append, buildOutAllPure_append_583]
  dsimp only
  unfold outPos319
  by_cases hd7 : d = 7
  · subst hd7
    simp only [Nat.beq_refl, ite_true]
    have hex := compileOutExtraPos_sound hlen h59 hα extra38 (fun p hp => (extra38_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append, evalOutList_append_583]
    exact ⟨by omega, h281.2.1, h281.2.2⟩
  · simp only [nat_beq_false_583 hd7, Bool.false_eq_true, ite_false]
    have hnil := buildOutAllPure_nil_of_ne_nU_583 d link extra38 (fun p hp => by rw [(extra38_props hp).1]; exact Ne.symm hd7)
    have h1 : (buildOutAllPure d link extra38).1 = [] := by rw [hnil]
    have h2 : (buildOutAllPure d link extra38).2 = [] := by rw [hnil]
    rw [h1, h2, List.append_nil, List.append_nil]
    exact h281

private theorem buildInSectorPure_pos_le_raw_583 {{d i L : Nat}} (hd5 : 5 ≤ d)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hLi : link.getD i 0 = L) (ps : List Part3B)
    (hval : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildInSectorPure d link i ps).2 = [] ∧
    evalInstListLocal α (buildInSectorPure d link i ps).1 ≤
      (evalInSec (valAtR2 d link i α) (ps.filterMap (compileInAtDegSigned d 0 L true)) : Int) := by
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
      have hpV := hval p List.mem_cons_self
      have hpP := hpos p List.mem_cons_self
      obtain ⟨hwPos, _, _⟩ := isPosWeight_spec hpP
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hval q (List.mem_cons_of_mem _ hq))
                              (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      unfold buildInSectorPure
      rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
      rw [hbs] at ih1 ih2; dsimp only at ih1 ih2 ⊢
      simp only [List.filterMap_cons]
      cases hfit : fitRulePure d link false i p with
      | none =>
          refine ⟨ih1, ?_⟩
          cases compileInAtDegSigned d 0 L true p with
          | none => exact ih2
          | some r => simp only [evalInSec]; omega
      | some fcs =>
          simp only [hwPos, ite_true, evalInstListLocal]
          refine ⟨ih1, ?_⟩
          by_cases hsat : condsSatPureLocal α fcs = true
          · obtain ⟨_, _, brs, hcomp, hwEq, hbrs⟩ :=
              compileInAtDegSigned_pos_sound hd5 hlen h59 hα hi hLi hpV hpP hfit hsat
            rw [hcomp]; simp only [evalInSec, hsat, hbrs, ite_true]; omega
          · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ite_false]
            cases compileInAtDegSigned d 0 L true p with
            | none => dsimp only; omega
            | some r => simp only [evalInSec]; omega

private theorem evalInSec_append_583 (v : Nat → Nat) :
    ∀ a b : List InRule, evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append_583 v rest b]; omega

private theorem getVec5_mkVec5_583 {{α : Type}} (f : Nat → α) {{x : Nat}} (h5 : 5 ≤ x) (h9 : x ≤ 9) :
    getVec5 (mkVec5 f) x = f x := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getPosSub_buildPosSubTable319 {{d L lp ln : Nat}}
    (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hlp : 5 ≤ lp ∧ lp ≤ 9) (hln : 5 ≤ ln ∧ ln ≤ 9) :
    getPosSub (buildPosSubTable319 d) L lp ln = posSubCell319 d L lp ln := by
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with rfl | rfl | rfl | rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid319, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2]
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl

private theorem buildInSectorPure_neg_fst_nil (d : Nat) (link : List Nat) (i : Nat) :
    ∀ (ps : List Part3B), (∀ p ∈ ps, isNegWeight p.weight = true) →
      (buildInSectorPure d link i ps).1 = []
  | [], _ => rfl
  | p :: rest, hneg => by
      have hwN : ¬ (p.weight > 0) := by have := (isNegWeight_spec (hneg p List.mem_cons_self)).1; omega
      rw [buildInSectorPure_cons_583]
      rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
      have hp0 : pl = [] := by
        rw [← buildInSectorPure_neg_fst_nil d link i rest (fun q hq => hneg q (List.mem_cons_of_mem _ hq)), hbs]
      subst hp0
      cases fitRulePure d link false i p <;> simp [hwN]

theorem sector319_tables_sound {{d i : Nat}} (hd5 : 5 ≤ d)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) :
    let v := valAt d link α
    let lp := link.getD ((i + d - 1) % d) 5
    let L := link.getD i 5
    let ln := link.getD ((i + 1) % d) 5
    let posCell := getPosSub (buildPosSubTable319 d) L lp ln
    let negCell := getNegSub (buildNegSubTable281 d) L lp ln
    let posNar := narrowShiftCliques d i link posCell
    let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negCell 0
    let bm := buildInSectorPure d link i rules319.toList
    evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
    SecMutex v posNar ∧
    evalInstListLocal α bm.1 ≤ (sumCliquesMax posCell 0 : Int) ∧
    ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2 := by
  dsimp only
  have hd0 : 0 < d := by omega
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h281 := sector281_tables_sound hd5 hlen h59 hα hi
  dsimp only at h281
  rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at h281 ⊢
  rw [rules319_toList_eq_append, buildInSectorPure_append_583]
  dsimp only
  have hL59 := h59 i hi
  have hlp59 := h59 _ him1
  have hln59 := h59 _ hip1
  by_cases hL7 : link.getD i 0 = 7
  · have hex := buildInSectorPure_pos_le_raw_583 (L := 7) hd5 hlen h59 hα hi hL7 extra38
      (fun p hp => (extra38_props hp).2.2) (fun p hp => (extra38_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append]
    have hm := buckets281_meta_ok
    unfold checkBuckets281Meta at hm
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
    have h281PosEq : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 =
        evalInstListLocal α (buildInSectorPure d link i rulesPos7).1 := by
      rw [rules281_toList_eq_buckets]
      repeat rw [buildInSectorPure_append_583]
      have hN7 : (buildInSectorPure d link i rulesNeg7).1 = [] :=
        buildInSectorPure_neg_fst_nil d link i rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
      rw [buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
      simp [hN7]
    have h281Raw := (buildInSectorPure_pos_le_raw_583 (L := 7) hd5 hlen h59 hα hi hL7 rulesPos7
      (fun p hp => (hm.1.1.2 p hp).2) (fun p hp => (hm.1.1.2 p hp).1.2)).2
    have hcellEq : getPosSub (buildPosSubTable319 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) =
        posSubCell319 d 7 (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) := by
      rw [hL7]; exact getPosSub_buildPosSubTable319 (by decide) (by decide) hlp59 hln59
    rw [hcellEq]
    have hvSp : ∀ u < d, valAt d link α u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv0_0 : shiftVal d i (valAt d link α) 0 = 7 := by
      rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hL7]
    have hv0_1 : shiftVal d i (valAt d link α) 1 = link.getD ((i + 1) % d) 0 := by
      rw [shiftVal_spoke (show 1 < d by omega), show 1 + i = i + 1 by omega, valAt_spoke hlen hip1]
    have hv0_m1 : shiftVal d i (valAt d link α) (d - 1) = link.getD ((i + d - 1) % d) 0 := by
      rw [shiftVal_spoke (show d - 1 < d by omega), show d - 1 + i = i + d - 1 by omega, valAt_spoke hlen him1]
    have hr2_0 : valAtR2 d link i α 0 = 7 := (valAtR2_lt_5d (by omega)).trans hv0_0
    have hr2_1 : valAtR2 d link i α 1 = link.getD ((i + 1) % d) 0 := (valAtR2_lt_5d (by omega)).trans hv0_1
    have hr2_m1 : valAtR2 d link i α (d - 1) = link.getD ((i + d - 1) % d) 0 := (valAtR2_lt_5d (by omega)).trans hv0_m1
    let lp := link.getD ((i + d - 1) % d) 0
    let ln := link.getD ((i + 1) % d) 0
    have hnar3P := (narrowInSec3_sound (d := d) hr2_0 hr2_1 hr2_m1 (rawPos319 d 7)).1
    have hcol := collapseR2Rules_sound (d := d) (v1 := valAtR2 d link i α) (v2 := shiftVal d i (valAt d link α))
      (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp 7 ln (rawPos319 d 7))
    have hclqEval := buildMutexCliques_eval (shiftVal d i (valAt d link α))
      (collapseR2Rules d (narrowInSec3 d lp 7 ln (rawPos319 d 7)))
    have hclqMut := buildMutexCliques_mutex (shiftVal d i (valAt d link α))
      (collapseR2Rules d (narrowInSec3 d lp 7 ln (rawPos319 d 7)))
    have hclqLt := buildMutexCliques_lt hcol.2
    have hnarSh := narrowShiftCliques_sound hd0 hi hvSp (posSubCell319 d 7 lp ln) hclqLt hclqMut
    have hclqMax := evalCliquesSum_le_sumCliquesMax (v := shiftVal d i (valAt d link α)) hclqMut
    have hrawSplit : evalInSec (valAtR2 d link i α) (rawPos319 d 7) =
        evalInSec (valAtR2 d link i α) (rawPos281 d 7) +
        evalInSec (valAtR2 d link i α) (extra38.filterMap (compileInAtDegSigned d 0 7 true)) := by
      unfold rawPos319; simp [evalInSec_append_583]
    have hbm1LeClq : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 +
        evalInstListLocal α (buildInSectorPure d link i extra38).1 ≤
        (evalCliquesSum (shiftVal d i (valAt d link α)) (posSubCell319 d 7 lp ln) : Int) := by
      rw [h281PosEq]; unfold posSubCell319; rw [hclqEval]
      have hc1 := hcol.1; rw [hnar3P, hrawSplit] at hc1
      have hraw281Def : rawPos281 d 7 = rulesPos7.filterMap (compileInAtDegSigned d 0 7 true) := rfl
      rw [← hraw281Def] at h281Raw
      have hex2 := hex.2
      omega
    refine ⟨?_, hnarSh.2, ?_, h281.2.2.2⟩
    · rw [hnarSh.1]; exact hbm1LeClq
    · have h1 : evalCliquesSum (shiftVal d i (valAt d link α)) (posSubCell319 d 7 lp ln) ≤
          sumCliquesMax (posSubCell319 d 7 lp ln) 0 := hclqMax
      dsimp only [lp, ln] at hbm1LeClq h1 ⊢
      omega
  · have hexNil : buildInSectorPure d link i extra38 = ([], []) :=
      buildInSectorPure_nil_of_ne_nU_583 d link i extra38 (fun p hp => by rw [(extra38_props hp).1]; exact Ne.symm hL7)
    have hex1 : (buildInSectorPure d link i extra38).1 = [] := by rw [hexNil]
    have hex2 : (buildInSectorPure d link i extra38).2 = [] := by rw [hexNil]
    rw [hex1, hex2, List.append_nil, List.append_nil]
    have htblEq : getPosSub (buildPosSubTable319 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) =
        getPosSub (buildPosSubTable281 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) := by
      rcases (show link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 by omega) with h | h | h | h <;>
        simp only [h, getPosSub, buildPosSubTable319, buildPosSubTable281]
    rw [htblEq]
    exact h281

/-! ## `KarpPure319` 10-Gon & General `d ≥ 9` Sector Bound (`cp5Nat281 ≤ 12` Unchanged!) -/

theorem karp_319_sector_bound_10 {{a b c dd e : Nat}}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) (he : e ≤ 4)
    {{α10 : Nat → Nat}} (hα : ∀ vc, 5 ≤ α10 vc ∧ α10 vc ≤ 9) :
    let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
    let bm := buildInSectorPure 10 link10 2 rules319.toList
    evalInstListLocal α10 bm.1 - evalInstListLocal α10 bm.2 ≤ (cp5Nat281 a b c dd e : Int) := by
  dsimp only
  let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
  by_cases hc2 : c = 2
  · subst hc2
    have hlen10 : link10.length = 10 := rfl
    have h59_10 : ∀ u < 10, 5 ≤ link10.getD u 0 ∧ link10.getD u 0 ≤ 9 := by
      intro u hu
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [link10]; try omega)
    have hchk : KarpPure281.checkOne5Gram (posSubCell319 10 7 (b + 5) (dd + 5))
        (negSubCell281 10 7 (b + 5) (dd + 5)) a b 2 dd e = true := by
      have haM : a ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have heM : e ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hkc := KarpPure319.karp319_c2_ok
      unfold KarpPure319.checkKarp319AtC2 at hkc
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hkc b hbM) dd hdM) a haM) e heM
    have hsec := sector319_tables_sound (d := 10) (i := 2) (by decide) hlen10 h59_10 hα (by decide)
    have hget1 : link10.getD ((2 + 10 - 1) % 10) 5 = b + 5 := rfl
    have hget2 : link10.getD 2 5 = 7 := rfl
    have hget3 : link10.getD ((2 + 1) % 10) 5 = dd + 5 := rfl
    dsimp only at hsec
    rw [hget1, hget2, hget3,
        getPosSub_buildPosSubTable319 (by decide) (by decide) (by omega) (by omega),
        getNegSub_buildNegSubTable281 (by decide) (by decide) (by omega) (by omega)] at hsec
    obtain ⟨hPosLe, hPosMut, _, hNegGe⟩ := hsec
    let v := valAt 10 link10 α10
    have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen10 h59_10 hα
    have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
    unfold KarpPure281.checkOne5Gram at hchk
    dsimp only at hchk
    have htP := tagClqs_sound 10 v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) hPosMut
    rcases htpEq : tagClqs 10 (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) with ⟨smP, tcP⟩
    rw [htpEq] at htP hchk; dsimp only at htP hchk
    have hnegShift : ∀ (negOut : List OutRule) (negLB : Nat),
        (negLB : Int) + (evalOutList v negOut : Int) ≤
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).2 →
        (if Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b 2 dd e + negLB) = true then true
         else
           let sec0 : SSecT := (0, smP, sumClqsMaxT tcP 0, tcP, 0, [])
           let ao0 := tagOut 10 negOut
           let (ao1, secs1) := match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]
           if Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b 2 dd e + negLB) = true then true
           else solvePredBBSigned 10 false 0 (cp5Nat281 a b 2 dd e) 40 [] negLB ao1 secs1 []) = true →
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).1 -
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).2 ≤
          (cp5Nat281 a b 2 dd e : Int) := by
      intro negOut negLB hNegGe' hchk'
      have hPosLeV : evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).1 ≤
          (evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) : Int) := hPosLe
      have hclqLe : evalClqsT v tcP ≤ sumClqsMaxT tcP 0 := evalClqsT_le_sumClqsMaxT tcP htP.2
      by_cases hfast1 : Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b 2 dd e + negLB) = true
      · have hle := Nat.ble_eq.mp hfast1; rw [htP.1] at hclqLe; omega
      · simp only [Bool.eq_false_iff.mpr hfast1, Bool.false_eq_true, ite_false] at hchk'
        let sec0 : SSecT := (0, smP, sumClqsMaxT tcP 0, tcP, 0, [])
        have hsec0Ok : AllSSecsOk 10 false v [sec0] := by
          intro s hs; rcases List.mem_singleton.mp hs with rfl
          exact ⟨htP.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
        have htN := tagOut_sound 10 v negOut
        let ao0 := tagOut 10 negOut
        have hco : let p := match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]
            AllOutMaskOk 10 p.1 ∧ AllSSecsOk 10 false v p.2 ∧
            evalSSecsT false v p.2 + evalOutListT v ao0 = evalSSecsT false v [sec0] + evalOutListT v p.1 := by
          cases ha0 : ao0 with
          | nil => exact ⟨(fun _ h => by cases h), hsec0Ok, rfl⟩
          | cons r0 rs0 => exact cancelOutInSigned_sound v (r0 :: rs0) [sec0] (ha0 ▸ htN.2) hsec0Ok
        rcases hcoEq : (match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]) with ⟨ao1, secs1⟩
        rw [hcoEq] at hco hchk'; dsimp only at hco hchk'
        have hcoEqEval : evalSSecsT false v secs1 + evalOutList v negOut =
            evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) + evalOutListT v ao1 := by
          have h3 := hco.2.2
          dsimp only [sec0, ao0] at h3
          simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, Nat.add_zero] at h3
          rw [htP.1, htN.1] at h3; exact h3
        by_cases hfast2 : Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b 2 dd e + negLB) = true
        · have hle := Nat.ble_eq.mp hfast2
          have hss := evalSSecsT_le_sumSSecUBs false v secs1 hco.2.1; omega
        · simp only [Bool.eq_false_iff.mpr hfast2, Bool.false_eq_true, ite_false] at hchk'
          have hbb := solvePredBBSigned_sound hv59 10 false 0 (cp5Nat281 a b 2 dd e) 40 [] negLB ao1 secs1 []
            hdom0 hco.1 hco.2.1 (fun _ h => by cases h) hchk'
          omega
    cases hnc : negSubCell281 10 7 (b + 5) (dd + 5) with
    | nil =>
        rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
        exact hnegShift [] 0 hNegGe hchk
    | cons r0 rs0 =>
        rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
        rcases hnp : narrowShiftNegToOut 10 2 link10 (r0 :: rs0) 0 with ⟨no, nlb⟩
        have hnp' : narrowShiftNegToOut 10 2 [a + 5, b + 5, 2 + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] (r0 :: rs0) 0 = (no, nlb) := hnp
        rw [hnp] at hNegGe; rw [hnp'] at hchk; dsimp only at hNegGe hchk
        exact hnegShift no nlb hNegGe hchk
  · rw [rules319_toList_eq_append, buildInSectorPure_append_583]
    have hnil : buildInSectorPure 10 link10 2 extra38 = ([], []) := by
      apply buildInSectorPure_nil_of_ne_nU_583
      intro p hp
      rw [(extra38_props hp).1]
      have h2 : link10.getD 2 0 = c + 5 := rfl
      rw [h2]; omega
    have h1 : (buildInSectorPure 10 link10 2 extra38).1 = [] := by rw [hnil]
    have h2 : (buildInSectorPure 10 link10 2 extra38).2 = [] := by rw [hnil]
    dsimp only; rw [h1, h2, List.append_nil, List.append_nil]
    exact karp_281_sector_bound_10 ha hb hc hd he hα

{t10_gen}

theorem karp_319_sector_bound {{d i : Nat}} (hd9 : 9 ≤ d) (hi : i < d)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    let bm := buildInSectorPure d link i rules319.toList
    evalInstListLocal α bm.1 - evalInstListLocal α bm.2 ≤
      (cp5Nat281
        (link.getD ((i + d - 2) % d) 0 - 5)
        (link.getD ((i + d - 1) % d) 0 - 5)
        (link.getD i 0 - 5)
        (link.getD ((i + 1) % d) 0 - 5)
        (link.getD ((i + 2) % d) 0 - 5) : Int) := by
  obtain ⟨α10, hα10, h1, h2⟩ := buildInSectorPure_transfer_10_gen rules319.toList hd9 hi hlen h59 hα
  have hd0 : 0 < d := by omega
  have h0 := h59 ((i + d - 2) % d) (Nat.mod_lt _ hd0)
  have h1' := h59 ((i + d - 1) % d) (Nat.mod_lt _ hd0)
  have h2' := h59 i hi
  have h3 := h59 ((i + 1) % d) (Nat.mod_lt _ hd0)
  have h4 := h59 ((i + 2) % d) (Nat.mod_lt _ hd0)
  have hk := karp_319_sector_bound_10 (a := link.getD ((i + d - 2) % d) 0 - 5)
    (b := link.getD ((i + d - 1) % d) 0 - 5) (c := link.getD i 0 - 5)
    (dd := link.getD ((i + 1) % d) 0 - 5) (e := link.getD ((i + 2) % d) 0 - 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) hα10
  have heqL : [link.getD ((i + d - 2) % d) 0 - 5 + 5, link.getD ((i + d - 1) % d) 0 - 5 + 5,
      link.getD i 0 - 5 + 5, link.getD ((i + 1) % d) 0 - 5 + 5, link.getD ((i + 2) % d) 0 - 5 + 5,
      5, 5, 5, 5, 5] =
      [link.getD ((i + d - 2) % d) 0, link.getD ((i + d - 1) % d) 0,
       link.getD i 0, link.getD ((i + 1) % d) 0, link.getD ((i + 2) % d) 0,
       5, 5, 5, 5, 5] := by
    simp only [Nat.sub_add_cancel h0.1, Nat.sub_add_cancel h1'.1, Nat.sub_add_cancel h2'.1,
               Nat.sub_add_cancel h3.1, Nat.sub_add_cancel h4.1]
  dsimp only at hk ⊢
  rw [heqL] at hk
  rw [h1, h2]; exact hk

{small_gen_block}

theorem checkWordSignedDP_319_sound {{d : Nat}} (hd7 : 7 ≤ d) (hd14 : d ≤ 14)
    (embs : List EmbWildItem)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules319.toList d link).1 -
       evalInstListLocal α (buildUbGen rules319.toList d link).2))
    (hWord : checkWordSignedDP d (outPos319 d) (outNegClq281 d)
      (buildPosSubTable319 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have hd5 : 5 ≤ d := by omega
  by_cases hd9 : 9 ≤ d
  · let v := valAt d link α
    let spBox := link.map fun x => (x, x)
    have hd0 : 0 < d := by omega
    have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen h59 hα
    have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
    have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
      intro u hu; have hu' : u < link.length := by omega
      simp [List.getD, List.getElem?_eq_getElem hu']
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
    unfold checkWordSignedDP at hWord; dsimp only at hWord
    have hL : Nat.ble 9 d = true := Nat.ble_eq.mpr hd9
    have h6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    have h5f : Nat.beq d 5 = false := nat_beq_false_583 (by omega)
    simp only [hL, h6, h5f, ite_true, Bool.false_eq_true, ite_false] at hWord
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
      have hbuild : ∀ (rem : Nat) (accS : List SSecT) (accOff : Nat), rem ≤ d →
          AllSSecsOk d true v accS →
          let p := checkWordSignedDP.buildLargeSecs d (buildPosSubTable319 d) (buildNegSubTable281 d) link rem accS accOff
          AllSSecsOk d true v p.1 ∧
          (evalInstListLocal α (buildInAllGen rules319.toList d link ((List.range d).drop (d - rem))).1 -
           evalInstListLocal α (buildInAllGen rules319.toList d link ((List.range d).drop (d - rem))).2) +
           (p.2 : Int) + (evalSSecsT true v accS : Int) ≤
          (accOff : Int) + (evalSSecsT true v p.1 : Int) := by
        intro rem
        induction rem with
        | zero =>
          intro accS accOff _ haccOk
          have hdrop : (List.range d).drop (d - 0) = [] := List.drop_eq_nil_iff.mpr (by simp)
          rw [hdrop]; simp only [checkWordSignedDP.buildLargeSecs, buildInAllGen, evalInstListLocal]
          exact ⟨haccOk, by omega⟩
        | succ r ih =>
          intro accS accOff hrle haccOk
          let i := d - 1 - r
          have hi : i < d := by omega
          have hdrop : (List.range d).drop (d - (r + 1)) = i :: (List.range d).drop (d - r) := by
            have h1 : d - (r + 1) = i := by omega
            have h2 : i + 1 = d - r := by omega
            rw [h1, List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range, h2]
          unfold checkWordSignedDP.buildLargeSecs; dsimp only
          have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
          have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
          have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
          have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
          have hsec := sector319_tables_sound hd5 hlen h59 hα hi
          let lp := link.getD ((i + d - 1) % d) 0
          let L := link.getD i 0
          let ln := link.getD ((i + 1) % d) 0
          have hPosProps : (∀ clq ∈ getPosSub (buildPosSubTable319 d) L lp ln, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) ∧
              SecMutex (shiftVal d i v) (getPosSub (buildPosSubTable319 d) L lp ln) ∧
              (∀ r ∈ getNegSub (buildNegSubTable281 d) L lp ln, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) := by
            have hL59 := h59 i hi; have hlp59 := h59 _ him1; have hln59 := h59 _ hip1
            by_cases hL9 : L = 9
            · rw [hL9]; simp [getPosSub, getNegSub, SecMutex]
            · have hL8 : L ≤ 8 := by omega
              rw [getPosSub_buildPosSubTable319 hL59.1 hL8 hlp59 hln59,
                  getNegSub_buildNegSubTable281 hL59.1 hL8 hlp59 hln59]
              have hv0_0 : shiftVal d i v 0 = L := by rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, hvSp i hi]
              have hv0_1 : shiftVal d i v 1 = ln := by rw [shiftVal_spoke (by omega), show 1 + i = i + 1 by omega, hvSp _ hip1]
              have hv0_m1 : shiftVal d i v (d - 1) = lp := by rw [shiftVal_spoke (by omega), show d - 1 + i = i + d - 1 by omega, hvSp _ him1]
              have hcol := collapseR2Rules_sound (v1 := valAtR2 d link i α) (v2 := shiftVal d i v)
                (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp L ln (rawPos319 d L))
              have hnarN := narrowInSec3_sound hv0_0 hv0_1 hv0_m1 (rawNeg281 d L)
              refine ⟨buildMutexCliques_lt hcol.2, buildMutexCliques_mutex _ _, ?_⟩
              intro r hr cs hcs c hc
              obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := hnarN.2 r hr cs hcs c hc
              rw [rawNeg281, List.mem_filterMap] at hr0
              obtain ⟨p, _, hcomp⟩ := hr0
              exact compileInAtDegSigned_neg_lt hd5 (by omega) p hcomp cs0 hcs0 c hc0
          let capI := cp5Nat281 (link.getD ((i + d - 2) % d) 0 - 5) (lp - 5) (L - 5) (ln - 5) (link.getD ((i + 2) % d) 0 - 5)
          have hmk := mkLargeSecSigned_sound hd0 hi hlen capI
            (getPosSub (buildPosSubTable319 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln)
            hPosProps.1 hPosProps.2.1 hPosProps.2.2
          have hgetEqs : getNatD link ((i + d - 2) % d) 5 = link.getD ((i + d - 2) % d) 0 ∧
              getNatD link ((i + d - 1) % d) 5 = lp ∧ getNatD link i 5 = L ∧
              getNatD link ((i + 1) % d) 5 = ln ∧ getNatD link ((i + 2) % d) 5 = link.getD ((i + 2) % d) 0 := by
            refine ⟨by rw [getNatD_eq_getD_583, hget5 _ him2],
                    by rw [getNatD_eq_getD_583, hget5 _ him1],
                    by rw [getNatD_eq_getD_583, hget5 i hi],
                    by rw [getNatD_eq_getD_583, hget5 _ hip1],
                    by rw [getNatD_eq_getD_583, hget5 _ hip2]⟩
          rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2.1, hgetEqs.2.2.2.1, hgetEqs.2.2.2.2]
          rcases hmkEq : mkLargeSecSigned d i link capI
              (getPosSub (buildPosSubTable319 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln) with ⟨sI, offI⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          have haccOk' : AllSSecsOk d true v (sI :: accS) := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
            · exact hmk.1
            · exact haccOk s hsr
          have ihRec := ih (sI :: accS) (accOff + offI) (by omega) haccOk'
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_⟩
          rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
          have hsec' : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 ≤
              (evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) ∧
              ((match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
               evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int) ≤
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 := by
            dsimp only at hsec
            rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at hsec
            exact ⟨hsec.1, hsec.2.2.2⟩
          have hcapI : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 ≤ (capI : Int) :=
            karp_319_sector_bound hd9 hi hlen h59 hα
          have hnetI : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 + (offI : Int) ≤
              (evalSSecT true v sI : Int) := by
            have hle1 : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
                evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 ≤
                min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) := by
              have h1 := hsec'.1; have h2 := hsec'.2
              exact Int.le_min.mpr ⟨by omega, hcapI⟩
            have h3 : min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) + (offI : Int) ≤ (evalSSecT true v sI : Int) := by
              have hmk2 := hmk.2
              dsimp only [v]
              cases hneg : getNegSub (buildNegSubTable281 d) L lp ln with
              | nil => rw [hneg] at hmk2; simp only [Int.natCast_add] at hmk2; exact hmk2
              | cons r0 rs0 => rw [hneg] at hmk2; simp only [Int.natCast_add] at hmk2; exact hmk2
            omega
          have hrec2 := ihRec.2; simp only [evalSSecsT] at hrec2; omega
      have hb0 := hbuild d [] 0 (Nat.le_refl d) (fun _ h => by cases h)
      rcases hbe : checkWordSignedDP.buildLargeSecs d (buildPosSubTable319 d) (buildNegSubTable281 d) link d [] 0 with ⟨secs0, totShift⟩
      rw [hbe] at hb0 hWord; dsimp only at hb0 hWord
      have hubLarge : evalInstListLocal α (buildUbGen rules319.toList d link).1 -
          evalInstListLocal α (buildUbGen rules319.toList d link).2 + (totShift : Int) ≤
          (evalSSecsT true v secs0 : Int) := by
        unfold buildUbGen
        have hcondF : (5 ≤ d && d ≤ 8) = false := by simp [show ¬ d ≤ 8 by omega]
        simp only [hcondF, Bool.false_eq_true, ite_false, List.nil_append]
        have hb0' := hb0.2
        simp only [Nat.sub_self, List.drop_zero, evalSSecsT] at hb0'
        omega
      cases hfast : Nat.ble (sumSSecUBs secs0 0) (20 * (d - 6) + totShift) with
      | true =>
        have hle := Nat.ble_eq.mp hfast
        have hss := evalSSecsT_le_sumSSecUBs true v secs0 hb0.1
        omega
      | false =>
        rw [hfast] at hWord; dsimp only at hWord
        have hbb := solvePredBBSigned_sound hv59 d true 0 (20 * (d - 6) + totShift) 60 [] 0 [] secs0 (tagFbs d fbs)
          hdom0 (fun _ h => by cases h) hb0.1 (tagFbs_ok d v fbs hNoFb) hWord
        simp only [evalOutListT] at hbb
        omega
  · have hd8 : d ≤ 8 := by omega
    exact checkWordSignedDP_small_gen_sound hd5 hd8 rules319.toList
      (outPos319 d) (outNegClq281 d) (buildPosSubTable319 d) (buildNegSubTable281 d) embs
      hlen h59 hα (out319_sound hd5 hd8 hlen h59 hα)
      (fun i hi => by
        have hs := sector319_tables_sound hd5 hlen h59 hα hi
        exact ⟨hs.1, hs.2.1, hs.2.2.2⟩)
      hPos hWord

attribute [local irreducible] outPos319 buildPosSubTable319 outNegClq281 buildNegSubTable281 rules319

/-- **Master Pure-Kernel `7 ≤ d ≤ 14` Signed Circular FST DP Extraction Theorem (`rules319`, `583` Configs)**. -/
theorem signedH9_extract_319 {{d : Nat}} (hd7 : 7 ≤ d) (hd14 : d ≤ 14)
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem)
    (hOutPos : (outPos319 d == outPos) = true)
    (hOutNeg : (outNegClq281 d == outNegClqs) = true)
    (hPosTbl : beqPosSubTable (buildPosSubTable319 d) posTbl = true)
    (hNegTbl : beqNegSubTable (buildNegSubTable281 d) negTbl = true)
    (hDP : checkDegSignedDP d outPos outNegClqs posTbl negTbl embs = true)
    {{link : List Nat}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {{α : Nat → Nat}} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules319.toList d link).1 -
       evalInstListLocal α (buildUbGen rules319.toList d link).2)) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have h1 : outPos319 d = outPos := beq_iff_eq.mp hOutPos
  have h2 : outNegClq281 d = outNegClqs := eq_of_beq_inClique_list hOutNeg
  have h3 : buildPosSubTable319 d = posTbl := eq_of_beq_posSubTable hPosTbl
  have h4 : buildNegSubTable281 d = negTbl := eq_of_beq_negSubTable hNegTbl
  subst h1; subst h2; subst h3; subst h4
  have hd0 : 0 < d := by omega
  have hd5 : 5 ≤ d := by omega
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have hcp : 8 ≤ d → (if Nat.ble 6 d then 20 * (d - 6) else 0) < cp3PrefixSum281 d link d := by
    intro hd8
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb6, ite_true]
    have hsecSum : ∀ n ≤ d,
        evalInstListLocal α (buildInAllGen rules319.toList d link (List.range n)).1 -
        evalInstListLocal α (buildInAllGen rules319.toList d link (List.range n)).2 ≤
          (cp3PrefixSum281 d link n : Int) := by
      intro n; induction n with
      | zero => intro _; simp [buildInAllGen, evalInstListLocal, cp3PrefixSum281]
      | succ k ih =>
        intro hk
        rw [List.range_succ, buildInAllGen_append_583]
        simp only [evalInstListLocal_append, buildInAllGen, List.append_nil, cp3PrefixSum281]
        have hkLt : k < d := by omega
        have him1 : (k + d - 1) % d < d := Nat.mod_lt _ hd0
        have hip1 : (k + 1) % d < d := Nat.mod_lt _ hd0
        have hterm : evalInstListLocal α (buildInSectorPure d link k rules319.toList).1 -
            evalInstListLocal α (buildInSectorPure d link k rules319.toList).2 ≤
            (cp3Term281 d link k : Int) := by
          unfold cp3Term281
          rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1]
          by_cases hd9 : 9 ≤ d
          · have hne8 : Nat.beq d 8 = false := nat_beq_false_583 (by omega)
            unfold cp3ForDeg281; simp only [hne8, Bool.false_eq_true, ite_false]
            have hkp := karp_319_sector_bound hd9 hkLt hlen h59 hα
            have h0 := h59 ((k + d - 2) % d) (Nat.mod_lt _ hd0)
            have h1' := h59 ((k + d - 1) % d) him1
            have h2' := h59 k hkLt
            have h3' := h59 ((k + 1) % d) hip1
            have h4' := h59 ((k + 2) % d) (Nat.mod_lt _ hd0)
            have hle3 := cp5Nat281_le_cp3Upper281 (a := link.getD ((k + d - 2) % d) 0 - 5)
              (b := link.getD ((k + d - 1) % d) 0 - 5) (c := link.getD k 0 - 5)
              (dd := link.getD ((k + 1) % d) 0 - 5) (e := link.getD ((k + 2) % d) 0 - 5)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
          · have hd8eq : d = 8 := by omega
            subst hd8eq
            unfold cp3ForDeg281; simp only [Nat.beq_refl, ite_true]
            have hsec := sector319_tables_sound (d := 8) (i := k) (by decide) hlen h59 hα hkLt
            dsimp only at hsec
            rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1] at hsec
            have hneg0 : 0 ≤ evalInstListLocal α (buildInSectorPure 8 link k rules319.toList).2 := by
              have h4 := hsec.2.2.2; omega
            have htab := cp3_deg8_319_table_ok
            unfold checkCp3Deg8_319 at htab
            rw [Bool.and_eq_true] at htab
            have hL59 := h59 k hkLt; have hlp59 := h59 _ him1; have hln59 := h59 _ hip1
            by_cases hL9 : link.getD k 0 = 9
            · rw [hL9] at hsec; simp only [getPosSub, sumCliquesMax] at hsec; omega
            · have hbM : link.getD ((k + 8 - 1) % 8) 0 - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hcM : link.getD k 0 - 5 ∈ ([0, 1, 2, 3] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hdM : link.getD ((k + 1) % 8) 0 - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hle8 := Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp htab.2 _ hbM) _ hcM) _ hdM)
              rw [Nat.sub_add_cancel hL59.1, Nat.sub_add_cancel hlp59.1, Nat.sub_add_cancel hln59.1] at hle8
              have h3 := hsec.2.2.1; omega
        have ih' := ih (by omega); omega
    have hsumAll := hsecSum d (Nat.le_refl d)
    by_cases hd9 : 9 ≤ d
    · unfold buildUbGen at hPos
      have hf : (5 ≤ d && d ≤ 8) = false := by simp [show ¬ d ≤ 8 by omega]
      simp only [hf, Bool.false_eq_true, ite_false, List.nil_append] at hPos
      omega
    · have hd8eq : d = 8 := by omega
      subst hd8eq
      unfold buildUbGen at hPos
      simp only [show (5 ≤ 8 && 8 ≤ 8) = true from rfl, ite_true, evalInstListLocal_append] at hPos
      have hout := out319_sound (d := 8) (by decide) (by decide) hlen h59 hα
      have htab := cp3_deg8_319_table_ok
      unfold checkCp3Deg8_319 at htab
      rw [Bool.and_eq_true] at htab
      have hnegOutNil : outNegClq281 8 = [] := by
        cases h : outNegClq281 8 with | nil => rfl | cons _ _ => rw [h] at htab; cases htab.1
      rw [hnegOutNil] at hout
      simp only [evalCliquesSum] at hout
      have hposOut0 : 0 ≤ evalInstListLocal α (buildOutAllPure 8 link rules319.toList).2 := by omega
      have hnegOut0 : evalInstListLocal α (buildOutAllPure 8 link rules319.toList).1 ≤ 0 := by omega
      omega
  have hWord : checkWordSignedDP d (outPos319 d) (outNegClq281 d)
      (buildPosSubTable319 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegSignedDP at hDP
    have h0 := enumDegSignedDPAux_sound (outPos := outPos319 d) (outNegClqs := outNegClq281 d)
      (posTbl := buildPosSubTable319 d) (negTbl := buildNegSubTable281 d)
      (embEntries := embs.map entryOfEmbItem) (by omega : 2 ≤ d) hlen h59 hcan hcp d (Nat.le_refl d)
    simp only [Nat.sub_self, List.take_zero, cp3MidSum281, ite_self] at h0
    exact h0 hDP
  exact checkWordSignedDP_319_sound hd7 hd14 embs hlen h59 hα hPos hWord

end Route2Sub583
"""
    write_if_changed(LEAN583_DIR / "SignedH9CoreSoundness583.lean", core583_content)

    # Build Python Part3B list of rules319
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
        for (_, nu, nv, w, su) in v2_extra
    ]
    return rules281_s20 + extra_p3b


def dump_all_lean_319_tables() -> Dict[int, Tuple[str, str, str, str]]:
    """Use ONE Lean `#eval` invocation to emit normal-form literal reprs of `outPos319`, `outNegClq281`,
    `buildPosSubTable319`, and `buildNegSubTable281` across all `d ∈ {7, 8, 9, 10, 11, 12, 13, 14}`."""
    lean_bin = find_lean_bin()
    build_583 = LEAN583_DIR / ".build"
    build_583.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_init_path()

    r319_ol = build_583 / "Rules319Data.olean"
    r319_src = LEAN583_DIR / "Rules319Data.lean"
    if not r319_ol.is_file() or r319_src.stat().st_mtime > r319_ol.stat().st_mtime:
        subprocess.run(
            ["nice", "-n", "5", str(lean_bin), "-R", str(LEAN583_DIR), "-o", str(r319_ol), str(r319_src)],
            env=env,
            check=True,
        )

    lines = [
        "import Rules319Data",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
        "",
        "def fmtV5 {α : Type} (f : α → String) (v : Vec5 α) : String :=",
        '  "(" ++ f v.1 ++ ", " ++ f v.2.1 ++ ", " ++ f v.2.2.1 ++ ", " ++ f v.2.2.2.1 ++ ", " ++ f v.2.2.2.2 ++ ")"',
        "def fmtG {α : Type} (f : α → String) (g : Vec5 (Vec5 α)) : String := fmtV5 (fmtV5 f) g",
        "def fmtT {α : Type} (f : α → String) (t : Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α) × Vec5 (Vec5 α)) : String :=",
        '  "(" ++ fmtG f t.1 ++ ",\\n  " ++ fmtG f t.2.1 ++ ",\\n  " ++ fmtG f t.2.2.1 ++ ",\\n  " ++ fmtG f t.2.2.2 ++ ")"',
        "",
    ]
    for d in range(7, 15):
        lines += [
            f'#eval IO.println "===D{d}_OUTPOS==="',
            f"#eval IO.println (reprStr (outPos319 {d}))",
            f'#eval IO.println "===D{d}_OUTNEG==="',
            f"#eval IO.println (reprStr (outNegClq281 {d}))",
            f'#eval IO.println "===D{d}_POSTBL==="',
            f"#eval IO.println (fmtT reprStr (buildPosSubTable319 {d}))",
            f'#eval IO.println "===D{d}_NEGTBL==="',
            f"#eval IO.println (fmtT reprStr (buildNegSubTable281 {d}))",
        ]
    lines.append('#eval IO.println "===ALL_END==="')
    res = subprocess.run(["nice", "-n", "5", str(lean_bin), "--stdin"], input="\n".join(lines), text=True, capture_output=True, env=env, check=True)
    out = res.stdout

    def between(a: str, b: str) -> str:
        return out.split(a, 1)[1].split(b, 1)[0].strip()

    res_map: Dict[int, Tuple[str, str, str, str]] = {}
    for d in range(7, 15):
        nxt = f"===D{d + 1}_OUTPOS===" if d < 14 else "===ALL_END==="
        res_map[d] = (
            between(f"===D{d}_OUTPOS===", f"===D{d}_OUTNEG==="),
            between(f"===D{d}_OUTNEG===", f"===D{d}_POSTBL==="),
            between(f"===D{d}_POSTBL===", f"===D{d}_NEGTBL==="),
            between(f"===D{d}_NEGTBL===", nxt),
        )
    return res_map


def gen_all_degree_certs_583(rules319_s20: List[v.Part3B]) -> dict:
    t0 = time.time()
    tbls = dump_all_lean_319_tables()

    data586_src = v.git_show(f"{v.BASE_4CA}/DischargingData586.lean")
    cp3125_s20 = [x // 126 for x in v.decode_signed_hex6_array(v.extract_lean_string(data586_src, "cp3125Hex"))]
    topo = json.loads((ROUTE1_DIR / "signed_h9_586_topo_embs.json").read_text(encoding="utf-8"))

    # 1. Wrappers for d = 5, 6 (dartNet_φ319 = dartNet_φ281 identically!)
    w_lines = [
        "import Active583Data",
        "import SignedH9Deg05",
        "import SignedH9Deg06",
        "",
        "/-! # SignedH9DegWrappers583: Pure-Kernel `isActive583` Embedding Verification for `d ∈ {5, 6}` -/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 20000000",
        "",
    ]
    for dd in (5, 6):
        ns_old = f"SignedH9D{dd:02d}"
        ns_new = f"SignedH9D{dd:02d}_583"
        w_lines += [
            f"namespace {ns_new}",
            "open DampedB2Core H9CircularDP SignedH9DP586 Route2Sub583",
            f"private theorem all_583 : {ns_old}.embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true := by decide +kernel",
            f"theorem ok_embs : checkEmbsActive583 {dd} {ns_old}.embs = true :=",
            f"  checkEmbsActive583_of_586 {ns_old}.ok_embs all_583",
            f"theorem ok_dp : checkDegSignedDP {dd} {ns_old}.outPos {ns_old}.outNegClq {ns_old}.posTbl {ns_old}.negTbl {ns_old}.embs = true :=",
            f"  {ns_old}.ok_dp",
            f"end {ns_new}",
            "",
        ]
    write_if_changed(LEAN583_DIR / "SignedH9DegWrappers583.lean", "\n".join(w_lines))

    plan_summary: dict = {}

    # 2. Sharded degrees d = 7..12 (low-RAM leaf splits matching route1_586_kernel: 32, 32, 16, 16, 8, 4 shards)
    shard_specs = [
        (7, 32, 4000),
        (8, 32, 6000),
        (9, 16, 6000),
        (10, 16, 1500),
        (11, 8, 1000),
        (12, 4, 1000),
    ]
    for d, num_shards, split_thresh in shard_specs:
        plan_summary[str(d)] = _emit_sharded_deg_583(d, num_shards, split_thresh, tbls[d], rules319_s20, cp3125_s20, topo)

    # 3. Single-file degrees d = 13, 14 (reusing `SignedH9D{d:02d}.embs` directly!)
    for d in (13, 14):
        out_pos_s, out_neg_s, pos_tbl_s, neg_tbl_s = tbls[d]
        ns_old = f"SignedH9D{d:02d}"
        ns_new = f"SignedH9D{d:02d}_583"
        sf_lines = [
            "import Active583Data",
            "import Rules319Data",
            f"import SignedH9Deg{d:02d}",
            "",
            f"/-! # SignedH9Deg{d:02d}_583: Single-File Pure-Kernel `rules319` Certificate for `d = {d}` (`583` Configs) -/",
            "",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace {ns_new}",
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
            "",
            f"def outPos : List OutRule := {out_pos_s}",
            f"def outNegClq : List InClique := {out_neg_s}",
            f"def posTbl : PosSubTable :=\n  {pos_tbl_s}",
            f"def negTbl : NegSubTable :=\n  {neg_tbl_s}",
            f"def embs : List EmbWildItem := {ns_old}.embs",
            "",
            f"theorem outPos_ok : (outPos319 {d} == outPos) = true := by decide +kernel",
            f"theorem outNegClq_ok : (outNegClq281 {d} == outNegClq) = true := by decide +kernel",
            f"theorem posTbl_ok : beqPosSubTable (buildPosSubTable319 {d}) posTbl = true := by decide +kernel",
            f"theorem negTbl_ok : beqNegSubTable (buildNegSubTable281 {d}) negTbl = true := by decide +kernel",
            "",
            f"private theorem all_583 : {ns_old}.embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true := by decide +kernel",
            f"theorem ok_embs : checkEmbsActive583 {d} embs = true :=",
            f"  checkEmbsActive583_of_586 {ns_old}.ok_embs all_583",
            "",
            f"theorem ok_dp : checkDegSignedDP {d} outPos outNegClq posTbl negTbl embs = true := by decide +kernel",
            "",
            f"end {ns_new}",
            "",
        ]
        write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583.lean", "\n".join(sf_lines))
        plan_summary[str(d)] = {"d": d, "single_file": True}

    plan_summary["gen_time_s"] = round(time.time() - t0, 2)
    return plan_summary


def _emit_sharded_deg_583(
    d: int,
    num_shards: int,
    split_thresh: int,
    tbl_d: Tuple[str, str, str, str],
    rules319_s20: List[v.Part3B],
    cp3125_s20: List[int],
    topo: dict,
) -> dict:
    out_pos_s, out_neg_s, pos_tbl_s, neg_tbl_s = tbl_d
    if d == 7:
        topo_items = [it for it in topo["7"] if it["cid"] not in (167, 295, 299, 315)] + [DC_SUPER_TOPO_ITEM]
        assert len(topo_items) == 521
    else:
        topo_items = list(topo[str(d)])
        assert all(it["cid"] not in (167, 295, 299, 315, 633) for it in topo_items)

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
    solver = p.SignedH9Solver(d, rules319_s20, cp3125_s20)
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
                raise RuntimeError(f"FAIL on d={d} word={pref}")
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

    ns = f"SignedH9D{d:02d}_583"
    base_name = f"SignedH9Deg{d:02d}_583Base"
    ns_old = f"SignedH9D{d:02d}"

    base_lines = [
        "import Active583Data",
        "import Rules319Data",
    ]
    if d != 7:
        base_lines.append(f"import SignedH9Deg{d:02d}Base")
    base_lines += [
        "",
        f"/-! Pre-normalized `rules319` tables and `embs` for degree `{d}` (`583` configs, `0` refs to `167, 295, 299, 315`). -/",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
        "",
        f"def outPos : List OutRule := {out_pos_s}",
        f"def outNegClq : List InClique := {out_neg_s}",
        f"def posTbl : PosSubTable :=\n  {pos_tbl_s}",
        f"def negTbl : NegSubTable :=\n  {neg_tbl_s}",
        "",
        f"theorem outPos_ok : (outPos319 {d} == outPos) = true := by decide +kernel",
        f"theorem outNegClq_ok : (outNegClq281 {d} == outNegClq) = true := by decide +kernel",
        f"theorem posTbl_ok : beqPosSubTable (buildPosSubTable319 {d}) posTbl = true := by decide +kernel",
        f"theorem negTbl_ok : beqNegSubTable (buildNegSubTable281 {d}) negTbl = true := by decide +kernel",
        "",
    ]
    if d == 7:
        base_lines.append("def topoEmbs : List EmbWildItem := [")
        for idx, it in enumerate(sorted_items):
            comma = "," if idx + 1 < len(sorted_items) else ""
            base_lines.append(gss.fmt_item(it) + comma)
        base_lines += [
            "]",
            "def embs : List EmbWildItem := expandTopoEmbs 7 topoEmbs",
            "def embEntries : List EmbEntry := embs.map entryOfEmbItem",
            "",
            "theorem ok_embs : checkEmbsActive583 7 embs = true := by decide +kernel",
        ]
    else:
        base_lines += [
            f"def embs : List EmbWildItem := {ns_old}.embs",
            f"def embEntries : List EmbEntry := {ns_old}.embEntries",
            "",
            f"private theorem all_583 : {ns_old}.embs.all (fun e => isActive583 e.1 && !Nat.beq e.1 633) = true := by decide +kernel",
            f"theorem ok_embs : checkEmbsActive583 {d} embs = true :=",
            f"  checkEmbsActive583_of_586 {ns_old}.ok_embs all_583",
        ]
    base_lines += ["", f"end {ns}", ""]
    write_if_changed(LEAN583_DIR / f"{base_name}.lean", "\n".join(base_lines))

    def thm_name(pref: Tuple[int, ...], val: int) -> str:
        return "ok_" + "".join(str(x) for x in pref) + str(val)

    def fmt_pref(pref: Tuple[int, ...]) -> str:
        return "[" + ", ".join(str(x) for x in pref) + "]"

    def fmt_try_stmt(rem_c: int, pref: Tuple[int, ...], cur_cp: int, val: int) -> str:
        return (
            f"enumTryValSigned {d} {thresh_nat} {rem_c} {fmt_pref(pref)} {cur_cp} {val} "
            f"(enumDegSignedDPAux {d} outPos outNegClq posTbl negTbl embEntries {thresh_nat} {rem_c}) = true"
        )

    for j in range(num_shards):
        sh_lines = [
            f"import {base_name}",
            "",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace {ns}",
            "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
            "",
        ]
        if d == 12 and j == 0 and pruned_leaves:
            sub_a = list(sh_lines)
            sub_a.append("private theorem pruned_ok :")
            for idx, (_, rem_c, pref, cur_cp, val) in enumerate(pruned_leaves):
                sep = " ∧" if idx + 1 < len(pruned_leaves) else " := by decide +kernel"
                sub_a.append("    " + fmt_try_stmt(rem_c, pref, cur_cp, val) + sep)
            sub_a.append("")
            n_pr = len(pruned_leaves)
            for idx, (_, rem_c, pref, cur_cp, val) in enumerate(pruned_leaves):
                proj = "pruned_ok" + (".2" * idx) + (".1" if idx + 1 < n_pr else "")
                sub_a.append(
                    f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := {proj}"
                )
            sub_a += ["", f"end {ns}", ""]
            write_if_changed(LEAN583_DIR / "SignedH9Deg12_583_0a.lean", "\n".join(sub_a))
            sub_b = [
                "import SignedH9Deg12_583Base",
                "import SignedH9Deg12_0",
                "",
                "namespace SignedH9D12_583",
                "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
                "",
                "private abbrev w5_12 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]",
                "",
                "private theorem getNatD_w5_12 : ∀ j : Nat, getNatD w5_12 j 5 = 5",
                "  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl",
                "  | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl",
                "  | _ + 12 => rfl",
                "",
                "private theorem pos555_eq : getPosSub posTbl 5 5 5 = getPosSub SignedH9D12.posTbl 5 5 5 := rfl",
                "private theorem neg555_eq : getNegSub negTbl 5 5 5 = getNegSub SignedH9D12.negTbl 5 5 5 := rfl",
                "",
                "private theorem buildLargeSecs_w5_eq :",
                "    ∀ (rem : Nat) (accS : List SSecT) (accOff : Nat),",
                "      checkWordSignedDP.buildLargeSecs 12 posTbl negTbl w5_12 rem accS accOff =",
                "      checkWordSignedDP.buildLargeSecs 12 SignedH9D12.posTbl SignedH9D12.negTbl w5_12 rem accS accOff",
                "  | 0, _, _ => rfl",
                "  | rem + 1, accS, accOff => by",
                "      simp only [checkWordSignedDP.buildLargeSecs, getNatD_w5_12, pos555_eq, neg555_eq]",
                "      exact buildLargeSecs_w5_eq rem _ _",
                "",
                "private theorem checkWord_w5_eq :",
                "    checkWordSignedDP 12 outPos outNegClq posTbl negTbl embEntries w5_12 =",
                "    checkWordSignedDP 12 SignedH9D12.outPos SignedH9D12.outNegClq SignedH9D12.posTbl SignedH9D12.negTbl SignedH9D12.embEntries w5_12 := by",
                "  unfold checkWordSignedDP",
                "  dsimp only [embEntries]",
                "  cases collectForbidsLoop 12 (w5_12.map fun v => (v, v)) w5_12 (degCountsLinkAux w5_12 0 0 0 0 0) SignedH9D12.embEntries [] with",
                "  | none => rfl",
                "  | some fbs =>",
                "      dsimp only",
                "      rw [buildLargeSecs_w5_eq 12 [] 0]",
                "",
                "private theorem try_w5_step (cont : List Nat → Nat → Bool) :",
                "    enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 5 cont =",
                "    cont w5_12 120 := rfl",
                "",
                "private theorem aux0_w5_step (oP : List OutRule) (oN : List InClique)",
                "    (pT : PosSubTable) (nT : NegSubTable) (eE : List EmbEntry) :",
                "    enumDegSignedDPAux 12 oP oN pT nT eE 120 0 w5_12 120 =",
                "    checkWordSignedDP 12 oP oN pT nT eE w5_12 := by",
                "  have hc : isCanonLinkFast 12 w5_12 = true := by decide +kernel",
                "  unfold enumDegSignedDPAux",
                "  rw [hc]",
                "",
                "theorem ok_555555555555 :",
                "    enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 5",
                "      (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by",
                "  have h586 := SignedH9D12.ok_555555555555",
                "  rw [try_w5_step, aux0_w5_step] at h586 ⊢",
                "  rw [checkWord_w5_eq]",
                "  exact h586",
                "",
                "end SignedH9D12_583",
                "",
            ]
            write_if_changed(LEAN583_DIR / "SignedH9Deg12_583_0b.lean", "\n".join(sub_b))
            write_if_changed(
                LEAN583_DIR / "SignedH9Deg12_583_0.lean",
                "import SignedH9Deg12_583_0a\nimport SignedH9Deg12_583_0b\n",
            )
            continue
        if j == 0 and pruned_leaves:
            if d >= 10:
                for _, rem_c, pref, cur_cp, val in pruned_leaves:
                    sh_lines.append(
                        f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := by decide +kernel"
                    )
                sh_lines.append("")
            else:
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
        if d == 10 and j == 4 and len(shard_items[j]) > 10:
            non557 = [it for it in shard_items[j] if not (it[2] == (5, 5) and it[4] == 7)]
            half = len(non557) // 2
            for suf, sub_items in (("a", non557[:half]), ("b", non557[half:])):
                sub_lines = list(sh_lines)
                for _, rem_c, pref, cur_cp, val, _cost, _nw in sub_items:
                    sub_lines.append(
                        f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := by decide +kernel"
                    )
                sub_lines += ["", f"end {ns}", ""]
                write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583_{j}{suf}.lean", "\n".join(sub_lines))
            sub_c = list(sh_lines)
            for v1, nc1 in ((5, 20), (6, 18)):
                for v2 in range(5, 10):
                    sub_c.append(
                        f"theorem ok_557{v1}{v2} : {fmt_try_stmt(5, (5, 5, 7, v1), nc1, v2)} := by decide +kernel"
                    )
            sub_c += ["", f"end {ns}", ""]
            write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583_{j}c.lean", "\n".join(sub_c))
            sub_d = list(sh_lines)
            for v1, nc1 in ((7, 14), (8, 12), (9, 12)):
                for v2 in range(5, 10):
                    sub_d.append(
                        f"theorem ok_557{v1}{v2} : {fmt_try_stmt(5, (5, 5, 7, v1), nc1, v2)} := by decide +kernel"
                    )
            sub_d += ["", f"end {ns}", ""]
            write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583_{j}d.lean", "\n".join(sub_d))
            wrap_lines = "\n".join([
                "import SignedH9Deg10_583_4a",
                "import SignedH9Deg10_583_4b",
                "import SignedH9Deg10_583_4c",
                "import SignedH9Deg10_583_4d",
                "",
                f"namespace {ns}",
                "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
                "",
                "theorem ok_557 : enumTryValSigned 10 80 7 [5, 5] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by",
                "  have h_5575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 5] 20 = true :=",
                "    enumDegSignedDPAux_of_vals ok_55755 ok_55756 ok_55757 ok_55758 ok_55759",
                "  have h_5576 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 6] 18 = true :=",
                "    enumDegSignedDPAux_of_vals ok_55765 ok_55766 ok_55767 ok_55768 ok_55769",
                "  have h_5577 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 7] 14 = true :=",
                "    enumDegSignedDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779",
                "  have h_5578 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 8] 12 = true :=",
                "    enumDegSignedDPAux_of_vals ok_55785 ok_55786 ok_55787 ok_55788 ok_55789",
                "  have h_5579 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 9] 12 = true :=",
                "    enumDegSignedDPAux_of_vals ok_55795 ok_55796 ok_55797 ok_55798 ok_55799",
                "  have h_557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 5, 7] 8 = true :=",
                "    enumDegSignedDPAux_of_vals",
                "      (enumTryValSigned_of_cont h_5575)",
                "      (enumTryValSigned_of_cont h_5576)",
                "      (enumTryValSigned_of_cont h_5577)",
                "      (enumTryValSigned_of_cont h_5578)",
                "      (enumTryValSigned_of_cont h_5579)",
                "  exact enumTryValSigned_of_cont h_557",
                "",
                f"end {ns}",
                "",
            ])
            write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583_{j}.lean", wrap_lines)
        else:
            for _, rem_c, pref, cur_cp, val, _cost, _nw in shard_items[j]:
                sh_lines.append(
                    f"theorem {thm_name(pref, val)} : {fmt_try_stmt(rem_c, pref, cur_cp, val)} := by decide +kernel"
                )
            sh_lines += ["", f"end {ns}", ""]
            write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583_{j}.lean", "\n".join(sh_lines))

    mast_lines = [f"import SignedH9Deg{d:02d}_583_{j}" for j in range(num_shards)]
    mast_lines += [
        "",
        f"namespace {ns}",
        "open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583",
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
    mast_lines += ["", f"end {ns}", ""]
    write_if_changed(LEAN583_DIR / f"SignedH9Deg{d:02d}_583.lean", "\n".join(mast_lines))

    return {
        "d": d,
        "topo_embs": len(sorted_items),
        "words": total_words,
        "total_bb_nodes": total_bb_nodes,
        "num_shards": num_shards,
        "pruned_leaves": len(pruned_leaves),
        "active_leaves": len(active_leaves),
    }


def gen_soundness_and_main583() -> None:
    snd_src = (ROUTE1_DIR / "SignedH9DPSoundness586.lean").read_text(encoding="utf-8").splitlines()
    idx_cut = next(i for i, ln in enumerate(snd_src) if ln.startswith("/-- Per-degree pure-kernel (`by decide +kernel`) signed Circular DP certificate"))
    prefix_lines = []
    for ln in snd_src[:idx_cut]:
        if ln == "import VerifiedRot586":
            prefix_lines.append("import VerifiedRot583")
            prefix_lines.append("import SignedH9CoreSoundness583")
        elif ln == "open Route1Proto586 SignedH9DP586":
            prefix_lines.append("open Route1Proto586 SignedH9DP586 Route2Sub583")
        else:
            prefix_lines.append(ln)

    # Extract dihedral-frame pullback skeleton (`finishDih` application on `isRev = false | true`) READ-ONLY
    idx_cases = next(i for i, ln in enumerate(snd_src) if ln.strip() == "cases isRev with")
    idx_emb_end = next(i for i, ln in enumerate(snd_src) if ln.startswith("/-- Per-degree soundness bridge:"))
    cases_is_rev_block = "\n".join(snd_src[idx_cases:idx_emb_end])

    bridge_319 = f"""
/-! ## 4. `rules319` Transfer, `d ∈ {{5, 6}}` Invariance, `d ≥ 15` Tail Elimination, & `583`-Config Bridge -/

noncomputable def outTransfer319 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransferList T e rules319.toList

noncomputable def φ_319 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransfer319 T e.symm - outTransfer319 T e

theorem φ_319_skew {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    φ_319 T e.symm + φ_319 T e = 0 := by
  unfold φ_319; rw [Dart.symm_symm]; omega

private theorem outTransferList_append_583 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    ∀ (a b : List Part3B),
      outTransferList T e (a ++ b) = outTransferList T e a + outTransferList T e b
  | [], _ => by simp [outTransferList]
  | p :: rest, b => by
      simp only [List.cons_append, outTransferList, outTransferList_append_583 T e rest]; omega

theorem outTransfer319_eq_add_extra38 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    outTransfer319 T e = outTransfer281 T e + outTransferList T e extra38 := by
  unfold outTransfer319 outTransfer281
  rw [rules319_toList_eq_append, outTransferList_append_583]

/-- Any rule satisfying `ruleFrom7ToGe7` fires ONLY on darts `e` with `deg(e.fst) = 7 ∧ 7 ≤ deg(e.snd)`! -/
theorem ruleFiresAtDart_eq_false_of_ruleFrom7ToGe7 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    {{p : Part3B}} (hp : ruleFrom7ToGe7 p = true)
    (hnot : ¬ (T.graph.degree e.fst = 7 ∧ 7 ≤ T.graph.degree e.snd)) :
    ruleFiresAtDart T e p = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  apply hnot
  unfold ruleFrom7ToGe7 at hp
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hp
  have hnU7 : p.nU = 7 := hp.1.1.1.1.1
  have hlo7 : 7 ≤ (p.subsU.getD 2 default).sp.lo := hp.2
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
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hspC
  have hclGe7 : 7 ≤ clampedDeg T e.snd := Nat.le_trans hlo7 hspC.1
  unfold clampedDeg at hclGe7
  exact ⟨hdegU, by omega⟩

theorem outTransfer319_eq_outTransfer281_of_not_7_ge7 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    (hnot : ¬ (T.graph.degree e.fst = 7 ∧ 7 ≤ T.graph.degree e.snd)) :
    outTransfer319 T e = outTransfer281 T e := by
  rw [outTransfer319_eq_add_extra38]
  have hzero : ∀ ps : List Part3B, (∀ p ∈ ps, ruleFrom7ToGe7 p = true) → outTransferList T e ps = 0 := by
    intro ps hps; induction ps with
    | nil => rfl
    | cons p rest ih =>
        unfold outTransferList ruleTerm
        rw [ruleFiresAtDart_eq_false_of_ruleFrom7ToGe7 T e (hps p List.mem_cons_self) hnot,
            ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        simp
  rw [hzero extra38 extra38_mem_from7_toGe7, add_zero]

/-- **Key `d ∈ {{5, 6}}` Invariance Lemma (`dartNet_φ319_eq_φ281_of_deg_lt_7`)**:
Every vertex `v` of degree `< 7` (`d ∈ {{5, 6}}`) has IDENTICAL net charge under `rules319` and `rules281`! -/
theorem dartNet_φ319_eq_φ281_of_deg_lt_7 {{m : ℕ}} (T : SphericalMap m) (v : Fin m)
    (hlt7 : T.graph.degree v < 7) :
    dartNet T (φ_319 T) v = dartNet T (φ_281 T) v := by
  classical
  unfold dartNet
  apply Finset.sum_congr rfl
  intro e he
  have hfst : e.fst = v := (Finset.mem_filter.mp he).2
  unfold φ_319 φ_281
  have h1 : outTransfer319 T e = outTransfer281 T e :=
    outTransfer319_eq_outTransfer281_of_not_7_ge7 T e (fun h => by rw [hfst] at h; omega)
  have h2 : outTransfer319 T e.symm = outTransfer281 T e.symm :=
    outTransfer319_eq_outTransfer281_of_not_7_ge7 T e.symm (fun h => by
      have hsnd : e.symm.snd = v := hfst
      rw [hsnd] at h; omega)
  rw [h1, h2]

attribute [local irreducible] Route2Sub583.rules319 Route2Sub583.mirrorPerm319

private theorem outTransferList_arr_eq_finSum_319 {{m : ℕ}} (T : SphericalMap m) (e : T.Dart)
    (arr : Array Part3B) (hszArr : arr.size = 319) :
    outTransferList T e arr.toList = ∑ i : Fin 319, ruleTerm T e (arr.getD i.val default) := by
  have hsz : arr.toList.length = 319 := by rw [Array.length_toList]; exact hszArr
  rw [outTransferList_eq_sum_fin_281 T e arr.toList]
  refine Fintype.sum_equiv (finCongr hsz) _ _ (fun i => ?_)
  exact congrArg (ruleTerm T e) (array_getD_toList_281 arr i.val default)

theorem outTransfer319_eq_finSum {{m : ℕ}} (T : SphericalMap m) (e : T.Dart) :
    outTransfer319 T e = ∑ i : Fin 319, ruleTerm T e (rules319.getD i.val default) :=
  outTransferList_arr_eq_finSum_319 T e rules319 rules319_size_ok

theorem outTransfer319_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    outTransfer319 T.mirror (toMirrorDart T e) = outTransfer319 T e := by
  rw [outTransfer319_eq_finSum, outTransfer319_eq_finSum]
  have hinv := mirrorPerm319_ok
  unfold checkMirrorInv319 at hinv
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hinv
  have hval := rules319_valid_ok
  unfold checkRulesValid319 at hval
  rw [Bool.and_eq_true, List.all_eq_true] at hval
  have hinvSpec : ∀ x < 319,
      (mirrorPerm319.getD x 999 < 319 ∧ mirrorPerm319.getD (mirrorPerm319.getD x 999) 999 = x) ∧
      mirrorPart3B (rules319.getD x default) = rules319.getD (mirrorPerm319.getD x 999) default := by
    intro x hx
    have h := hinv.2 x (List.mem_range.mpr hx)
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at h
    exact h
  have hvalSpec : ∀ x < 319, validRulePure (rules319.getD x default) = true :=
    fun x hx => hval.2 x (List.mem_range.mpr hx)
  let σ : Fin 319 ≃ Fin 319 :=
    {{ toFun := fun i => ⟨mirrorPerm319.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      invFun := fun i => ⟨mirrorPerm319.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      left_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2 }}
  rw [← Fintype.sum_equiv σ _
      (fun j => ruleTerm T.mirror (toMirrorDart T e) (rules319.getD j.val default))
      (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hmirrEq : mirrorPart3B (rules319.getD i.val default) =
      rules319.getD (σ i).val default := (hinvSpec i.val i.isLt).2
  have hpv : validRulePure (rules319.getD i.val default) = true := hvalSpec i.val i.isLt
  unfold ruleTerm
  rw [← hmirrEq, ruleFiresAtDart_mirror htri hmin e hpv]
  rfl

theorem φ_319_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    φ_319 T.mirror (toMirrorDart T e) = φ_319 T e := by
  unfold φ_319
  have hsymm : (toMirrorDart T e).symm = toMirrorDart T e.symm := rfl
  rw [hsymm, outTransfer319_mirror htri hmin e.symm, outTransfer319_mirror htri hmin e]

theorem dartNet_φ319_mirror {{m : ℕ}} {{T : SphericalMap m}} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    dartNet T.mirror (φ_319 T.mirror) v = dartNet T (φ_319 T) v := by
  classical
  change (∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v),
            φ_319 T.mirror (toMirrorDart T d)) =
    ∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v), φ_319 T d
  exact Finset.sum_congr rfl (fun d _ => φ_319_mirror htri hmin d)

theorem exists_canon_pos_dart_319 {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        isCanonLinkPure (linkListOf T' D0) = true ∧
        0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst := by
  classical
  obtain ⟨v0, hv0⟩ := spherical_kirchhoff_exists_pos_discharged_vertex T hInt6 20
    (by decide) (φ_319 T) (φ_319_skew T)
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
    · change (linkListOf T er).length = d; unfold linkListOf; rw [hfst]; simp [d]
    · change (linkListOf T.mirror (toMirrorDart T er)).length = d
      unfold linkListOf; change ((List.range (T.graph.degree er.fst)).map _).length = d
      rw [hfst]; simp [d]
  obtain ⟨⟨bStar, rStar⟩, hmemStar, hminStar⟩ := exists_min_by_cmpLex evalCand cands hcands_ne
  have hrStar : rStar < d := by
    simp [cands] at hmemStar; rcases hmemStar with h | h <;> exact h.1
  have hCanon : isCanonLinkPure (evalCand (bStar, rStar)) = true := by
    unfold isCanonLinkPure; dsimp only; rw [hCandLen (bStar, rStar)]
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    intro s hs
    cases bStar with
    | false =>
      let pRot : Bool × ℕ := (false, (rStar + s) % d)
      let pRev : Bool × ℕ := (true, (rStar + s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((i + s) % d) 0) = evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ his]
        have h2 := hCandFalse ((rStar + s) % d) i (by simpa using hi1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((s + d - i % d) % d) 0) = evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ hidx]
        have h2 := hCandTrue ((rStar + s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt hi_lt]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [show (rStar + s) % d + d - i = (rStar + s) % d + (d - i) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [eRot, eRev]; exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
    | true =>
      let pRot : Bool × ℕ := (true, (rStar + d - s) % d)
      let pRev : Bool × ℕ := (false, (rStar + d - s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((i + s) % d) 0) = evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ his]
        have h2 := hCandTrue ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (i + s) % d) % d = (rStar + 2 * d - (i + s)) % d := by
          by_cases hlt : i + s < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + 2 * d - (i + s) = (rStar + d - (i + s)) + d by omega, Nat.add_mod_right]
          · have hlt2 : i + s - d < d := by omega
            have hmod : (i + s) % d = i + s - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [hmod, show rStar + d - (i + s - d) = rStar + 2 * d - (i + s) by omega]
        rw [h1]
        conv_rhs => rw [show (rStar + d - s) % d + d - i = (rStar + d - s) % d + (d - i) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((s + d - i % d) % d) 0) = evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ hidx]
        have h2 := hCandFalse ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (s + d - i) % d) % d = (i + (rStar + d - s)) % d := by
          by_cases hlt : s + d - i < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + d - (s + d - i) = i + rStar - s by omega]
            rw [show i + (rStar + d - s) = (i + rStar - s) + d by omega, Nat.add_mod_right]
          · have hlt2 : s - i < d := by omega
            have hmod : (s + d - i) % d = s - i := by
              rw [show s + d - i = (s - i) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; congr 1; omega
        rw [h1]; conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
      rw [eRot, eRev]; exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
  cases bStar with
  | false =>
    let D0 : T.Dart := (⇑T.rotation.next)^[rStar] e0
    have hfst : D0.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T, Or.inl rfl, hInt6, D0, hCanon, ?_⟩; rwa [hfst]
  | true =>
    let er : T.Dart := (⇑T.rotation.next)^[rStar] e0
    let D0 : T.mirror.Dart := toMirrorDart T er
    have hfst : er.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T.mirror, Or.inr rfl, hInt6M, D0, hCanon, ?_⟩
    have hdegM : T.mirror.graph.degree D0.fst = T.graph.degree v0 := by
      change T.graph.degree er.fst = T.graph.degree v0; rw [hfst]
    have hfstM : D0.fst = v0 := hfst
    rw [hdegM, hfstM, dartNet_φ319_mirror hInt6.triangulated hInt6.minDeg v0]; exact hv0

theorem dartNet319_eq_sum_sectors {{m : ℕ}} (T' : SphericalMap m) (D0 : T'.Dart) :
    let d := T'.graph.degree D0.fst
    dartNet T' (φ_319 T') D0.fst =
      (∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i)) -
      (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) := by
  classical
  set d := T'.graph.degree D0.fst
  have hd_pos : 0 < d := (T'.graph.degree_pos_iff_exists_adj D0.fst).mpr ⟨D0.snd, D0.adj⟩
  obtain ⟨hp, hinj⟩ := orbitN (M := T') (v := D0.fst) (d := d) rfl D0 rfl
  set S := (Finset.univ : Finset T'.Dart).filter (fun e => e.fst = D0.fst)
  have hbij : ∑ e ∈ S, φ_319 T' e = ∑ i ∈ Finset.range d, φ_319 T' ((⇑T'.rotation.next)^[i] D0) := by
    symm
    refine Finset.sum_bij (fun i _ => (⇑T'.rotation.next)^[i] D0) ?_ ?_ ?_ ?_
    · intro i _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact iterate_next_fst T' i D0
    · intro i hi j hj heq; exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := T'.rotation.cyclic D0 e he.symm
      refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
      rw [iterate_mod_period hp, hk]
    · intros; rfl
  unfold dartNet; change (∑ e ∈ S, φ_319 T' e) = _; rw [hbij]
  have hsymm : ∀ i, ((⇑T'.rotation.next)^[i] D0).symm = dartW T' D0 i := fun i => by rw [oneRing_dart_iter]; rfl
  have hsplit : ∀ i ∈ Finset.range d,
      φ_319 T' ((⇑T'.rotation.next)^[i] D0) =
        outTransfer319 T' (dartW T' D0 i) - outTransfer319 T' ((⇑T'.rotation.next)^[i] D0) := by
    intro i _; unfold φ_319; rw [hsymm i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]

theorem outTransfer319_eq_zero_of_deg_gt_8 {{m : ℕ}} (T' : SphericalMap m) (e : T'.Dart)
    (hgt : 8 < T'.graph.degree e.fst) : outTransfer319 T' e = 0 := by
  rw [outTransfer319_eq_finSum]
  apply Finset.sum_eq_zero; intro k _
  have hv := rules319_valid_ok
  unfold checkRulesValid319 at hv
  rw [Bool.and_eq_true, List.all_eq_true] at hv
  have hvk := hv.2 k.val (List.mem_range.mpr k.isLt)
  generalize rules319.getD k.val default = p at hvk ⊢
  simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hvk
  have hnU8 : p.nU ≤ 8 := hvk.1.1.1.2.2
  have hne : T'.graph.degree e.fst ≠ p.nU := by omega
  have hrf : ruleFiresAtDart T' e p = false := by unfold ruleFiresAtDart; simp [hne]
  simp [ruleTerm, hrf]

private theorem outTransfer319_inSector_eq_w10 {{m : ℕ}} {{T' : SphericalMap m}}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd9 : 9 ≤ T'.graph.degree D0.fst) {{i : ℕ}} (hi : i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                         lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
    let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
    let α_i := assignOf T' D0 w10 10 sec_i
    let bm := buildInSectorPure 10 w10 2 rules319.toList
    outTransfer319 T' (dartW T' D0 i) =
      if lk i ≤ 8 then
        DampedB2Core.evalInstListLocal α_i bm.1 - DampedB2Core.evalInstListLocal α_i bm.2
      else 0 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
  let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                       lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
  let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
  have hsec2 : sec_i 2 = i := by
    simp only [sec_i, show i + d + 2 - 2 = i + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  by_cases hc8 : lk i ≤ 8
  · rw [if_pos hc8, ← evalInstList_eq_local_586, ← evalInstList_eq_local_586]
    have h1 := buildInSectorPure_eval_eq D0 10 w10 sec_i 2 rules319.toList (fun p hp => by
      apply fitRulePure_incoming_iff htri hmin D0 10 w10 sec_i 2 (by decide) (by decide) (by decide)
      · rfl
      · intro u hu
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [w10, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
      · unfold clampedDeg; simp; omega
      · intro ⟨_, h10_8⟩; omega
      · change sec_i 1 = (sec_i 2 + d - 1) % d; rw [hsec2]; simp [sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
      · change sec_i 0 = (sec_i 1 + d - 1) % d
        simp only [sec_i, show i + d + 0 - 2 = i + d - 2 by omega, show i + d + 1 - 2 = i + d - 1 by omega]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega
      · change sec_i 3 = (sec_i 2 + 1) % d
        rw [hsec2]; simp only [sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
      · change sec_i 4 = (sec_i 3 + 1) % d
        simp only [sec_i, show i + d + 4 - 2 = (i + 2) + d by omega, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        rw [Nat.add_mod ((i + 1) % d), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega]
      · intro u hu
        simp only [show (2 + 10 - 2) % 10 = 0 by decide, show (2 + 10 - 1) % 10 = 1 by decide,
          show (2 + 1) % 10 = 3 by decide, show (2 + 2) % 10 = 4 by decide,
          List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · simp [w10, lk, sec_i]
        · simp [w10, lk, sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
        · rw [hsec2]; simp [w10, lk]
        · simp [w10, lk, sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        · simp [w10, lk, sec_i, show i + d + 4 - 2 = (i + 2) + d by omega, Nat.add_mod_right]
      · exact Route2Sub583.rules319_mem_valid p hp)
    dsimp only at h1; rw [hsec2] at h1; exact h1.symm
  · rw [if_neg hc8]
    have hgt : 8 < T'.graph.degree (dartW T' D0 i).fst := by
      have hcl : clampedDeg T' (oneRing T' D0 i) > 8 := by change lk i > 8; omega
      unfold clampedDeg at hcl; change 8 < T'.graph.degree (oneRing T' D0 i); omega
    exact outTransfer319_eq_zero_of_deg_gt_8 T' (dartW T' D0 i) hgt

/-- **Universal Signed `d ≥ 15` Tail Elimination (`rules319`, `SCALE = 20`)**. -/
theorem deg_le_14_of_pos_319 {{m : ℕ}} {{T' : SphericalMap m}}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst) :
    5 ≤ T'.graph.degree D0.fst ∧ T'.graph.degree D0.fst ≤ 14 := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  refine ⟨hd5, ?_⟩
  by_contra hgt
  have hd15 : 15 ≤ d := by omega
  have hd9 : 9 ≤ d := by omega
  have hOut0 : (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply outTransfer319_eq_zero_of_deg_gt_8; rw [iterate_next_fst]; omega
  have hNetIn : dartNet T' (φ_319 T') D0.fst =
      ∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i) := by
    rw [dartNet319_eq_sum_sectors T' D0, hOut0, sub_zero]
  have hSec12 : ∀ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i) ≤ 12 := by
    intro i hiMem
    have hi : i < d := Finset.mem_range.mp hiMem
    have hEq := outTransfer319_inSector_eq_w10 hI6.triangulated hI6.minDeg D0 hd9 hi
    dsimp only at hEq; rw [hEq]
    split_ifs with hc8
    · set a := clampedDeg T' (oneRing T' D0 ((i + d - 2) % d)) - 5
      set b := clampedDeg T' (oneRing T' D0 ((i + d - 1) % d)) - 5
      set c := clampedDeg T' (oneRing T' D0 i) - 5
      set dd := clampedDeg T' (oneRing T' D0 ((i + 1) % d)) - 5
      set e := clampedDeg T' (oneRing T' D0 ((i + 2) % d)) - 5
      have ha59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 2) % d))
      have hb59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 1) % d))
      have hc59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 i)
      have hd59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 1) % d))
      have he59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 2) % d))
      let w10 : List ℕ :=
        [clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 2) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 i),
         clampedDeg T' (oneRing T' D0 ((i + 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + 2) % T'.graph.degree D0.fst)), 5, 5, 5, 5, 5]
      let sec_i (u : ℕ) : ℕ := (i + T'.graph.degree D0.fst + u - 2) % T'.graph.degree D0.fst
      have hkp := Route2Sub583.karp_319_sector_bound_10
        (a := a) (b := b) (c := c) (dd := dd) (e := e)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (α10 := assignOf T' D0 w10 10 sec_i)
        (assignOf_bounds hI6.minDeg D0 w10 10 sec_i)
      dsimp only [w10, sec_i] at hkp
      rw [Nat.sub_add_cancel ha59.1, Nat.sub_add_cancel hb59.1, Nat.sub_add_cancel hc59.1,
          Nat.sub_add_cancel hd59.1, Nat.sub_add_cancel he59.1] at hkp
      have hkp' :
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules319.toList).1 -
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules319.toList).2 ≤
            (cp5Nat281 a b c dd e : ℤ) := hkp
      have h12 : cp5Nat281 a b c dd e ≤ 12 := cp5Nat281_le_12 (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only [w10, sec_i] at hkp'; omega
    · omega
  have hNetLe : dartNet T' (φ_319 T') D0.fst ≤ (12 : ℤ) * (d : ℤ) := by
    rw [hNetIn]
    calc ∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i)
        ≤ ∑ _i ∈ Finset.range d, (12 : ℤ) := Finset.sum_le_sum hSec12
      _ = (12 : ℤ) * (d : ℤ) := by simp [mul_comm]
  have hNonPos := tail_eliminates_deg_ge_15 d hd15 (dartNet T' (φ_319 T') D0.fst) hNetLe
  omega

theorem dartNet319_eq_buildUbGen {{m : ℕ}} {{T' : SphericalMap m}}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd14 : T'.graph.degree D0.fst ≤ 14) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let ub := buildUbGen rules319.toList d linkL
    dartNet T' (φ_319 T') D0.fst =
      DampedB2Core.evalInstListLocal α ub.1 - DampedB2Core.evalInstListLocal α ub.2 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  rw [← evalInstList_eq_local_586, ← evalInstList_eq_local_586, dartNet319_eq_sum_sectors T' D0]
  have hd5 : 5 ≤ d := hmin D0.fst
  have hd20 : d ≤ 20 := by omega
  have hLenL : (linkListOf T' D0).length = d := by simp [linkListOf, d]
  have hLink59 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 5 ∧ (linkListOf T' D0).getD u 5 ≤ 9 := by
    intro u hu
    have h0 : (linkListOf T' D0).getD u 5 = (linkListOf T' D0).getD u 0 := by
      unfold List.getD; have hu' : u < (linkListOf T' D0).length := by omega
      simp [List.getElem?_eq_getElem hu']
    rw [h0]; unfold linkListOf; rw [list_map_range_getD_586 _ hu]; exact clampedDeg_bounds hmin _
  have hInOne : ∀ i < d,
      evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInSectorPure d (linkListOf T' D0) i rules319.toList).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInSectorPure d (linkListOf T' D0) i rules319.toList).2 =
        outTransfer319 T' (dartW T' D0 i) := by
    intro i hi
    apply buildInSectorPure_eval_eq D0 d (linkListOf T' D0) id i rules319.toList
    intro p hp
    exact fitRulePure_incoming_iff htri hmin D0 d (linkListOf T' D0) id i
      hd5 hd20 hi hLenL hLink59 rfl
      (fun ⟨_, _⟩ => ⟨rfl, fun r hr => by
        have hmod : (i + r) % d < d := Nat.mod_lt _ (by omega)
        unfold linkListOf; rw [list_map_range_getD_586 _ hmod, oneRing_mod]; rfl⟩)
      rfl
      (by
        dsimp only [id]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega)
      rfl
      (by dsimp only [id]; rw [Nat.add_mod ((i + 1) % _), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega])
      (fun u hu => by
        have hu_lt : u < d := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
          · exact hi
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
        exact list_map_range_getD_586 _ hu_lt)
      (Route2Sub583.rules319_mem_valid p hp)
  have hInAll : ∀ (is : List ℕ), (∀ i ∈ is, i < d) →
      evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInAllGen rules319.toList d (linkListOf T' D0) is).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInAllGen rules319.toList d (linkListOf T' D0) is).2 =
        (is.map (fun i => outTransfer319 T' (dartW T' D0 i))).foldr (· + ·) 0 := by
    intro is his; induction is with
    | nil => simp [buildInAllGen, evalInstList]
    | cons i rest ih =>
      have h1 := hInOne i (his i List.mem_cons_self)
      have h2 := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.foldr_cons]
      exact evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
        (buildInAllGen.eq_2 rules319.toList d (linkListOf T' D0) i rest) h1 h2
  have hInEq := hInAll (List.range d) (fun i hi => List.mem_range.mp hi)
  rw [list_foldr_map_range_eq_sum_586] at hInEq
  unfold buildUbGen
  by_cases hd8 : d ≤ 8
  · have hcondT : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
    simp only [hcondT, ite_true]
    have hOutEq :
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
            (buildOutAllPure d (linkListOf T' D0) rules319.toList).1 -
          evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
            (buildOutAllPure d (linkListOf T' D0) rules319.toList).2 =
          - ∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0) := by
      have hGen : ∀ ps : List Part3B, (∀ p ∈ ps, validRulePure p = true) →
          evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
              (buildOutAllPure d (linkListOf T' D0) ps).1 -
            evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
              (buildOutAllPure d (linkListOf T' D0) ps).2 =
            - ∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps := by
        intro ps hps; induction ps with
        | nil => simp [buildOutAllPure, evalInstList, outTransferList]
        | cons p rest ih =>
          have h1 := buildOutSectorPure_eval_eq htri hmin D0 (hps p List.mem_cons_self)
            (List.range d) (fun i hi => List.mem_range.mp hi)
          dsimp only at h1
          have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          rw [list_foldr_map_range_eq_sum_586] at h1
          have h3 := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
            (buildOutAllPure.eq_2 d (linkListOf T' D0) p rest) h1 h2
          rw [h3]
          have hsum : ∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) (p :: rest) =
              (∑ i ∈ Finset.range d, ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p) +
              (∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) rest) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [hsum]; omega
      exact hGen rules319.toList Route2Sub583.rules319_mem_valid
    have hUb := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _ rfl hOutEq hInEq
    dsimp only [d] at hUb ⊢; omega
  · have hcondF : (5 ≤ d && d ≤ 8) = false := by simp [hd8]
    simp only [hcondF, Bool.false_eq_true, ite_false, List.nil_append]
    have hOut0 : (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply outTransfer319_eq_zero_of_deg_gt_8; rw [iterate_next_fst]; omega
    dsimp only [d] at hInEq hOut0 ⊢; omega

private theorem list_len7_eq {{l : List ℕ}} (hlen : l.length = 7) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen; rfl

private theorem checkOneEmb583_sound {{d : ℕ}} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {{e : DampedB2Core.EmbWildItem}} (hAct : isActive583 e.1 = true)
    (hchk : checkOneEmb583 d e = true)
    {{link : List ℕ}} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {{α : ℕ → ℕ}} (heval : DampedB2Core.evalCondIv (DampedB2Core.valAt d link α) (DampedB2Core.reqsOfEmbItem e) = true) :
    ∃ reqs, verifyEmbPure d link VerifiedRot583.activeCfgs583 (DampedB2Core.toEmbCert e) = some reqs ∧
      ∀ vc gr, (vc, gr) ∈ reqs → α vc = gr := by
  unfold checkOneEmb583 at hchk
  by_cases h633 : e.1 = 633
  · simp only [Nat.beq_eq.mpr h633, ite_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    have hreqEq : DampedB2Core.reqsOfEmbItem dcSuperTopoEmb =
        [(0, 5, 5), (3, 6, 6), (4, 7, 7), (5, 6, 6), (6, 7, 7), (10, 5, 5), (13, 5, 5), (26, 5, 5)] := rfl
    rw [hreqEq, DampedB2Core.evalCondIv_iff_all] at heval
    have hc0 := heval (0, 5, 5) (by simp)
    have hc3 := heval (3, 6, 6) (by simp)
    have hc4 := heval (4, 7, 7) (by simp)
    have hc5 := heval (5, 6, 6) (by simp)
    have hc6 := heval (6, 7, 7) (by simp)
    have hc10 := heval (10, 5, 5) (by simp)
    have hc13 := heval (13, 5, 5) (by simp)
    have hc26 := heval (26, 5, 5) (by simp)
    dsimp only at hc0 hc3 hc4 hc5 hc6 hc10 hc13 hc26
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc0
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc3
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc4
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc5
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc6
    have hv10 : DampedB2Core.valAt 7 link α 10 = α 103 := rfl
    have hv13 : DampedB2Core.valAt 7 link α 13 = α 106 := rfl
    have hv26 : DampedB2Core.valAt 7 link α 26 = α 212 := rfl
    rw [hv10] at hc10; rw [hv13] at hc13; rw [hv26] at hc26
    have hlEq : link = [5, link.getD 1 0, link.getD 2 0, 6, 7, 6, 7] := by
      have h7 := list_len7_eq hlen
      have e0 : link.getD 0 0 = 5 := by omega
      have e3 : link.getD 3 0 = 6 := by omega
      have e4 : link.getD 4 0 = 7 := by omega
      have e5 : link.getD 5 0 = 6 := by omega
      have e6 : link.getD 6 0 = 7 := by omega
      rw [e0, e3, e4, e5, e6] at h7; exact h7
    have h1b := h59 1 (by decide)
    have h2b := h59 2 (by decide)
    refine ⟨[(106, 5), (103, 5), (212, 5)], ?_, ?_⟩
    · rw [hlEq]
      exact VerifiedRot583.dcSuper_verifyEmbPure_of_bounds h1b.1 h1b.2 h2b.1 h2b.2
    · intro vc gr hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hbeqF : Nat.beq e.1 633 = false := Bool.eq_false_iff.mpr fun hc => h633 (Nat.eq_of_beq_eq_true hc)
    simp only [hbeqF, Bool.false_eq_true, ite_false] at hchk
    have hlt633 : e.1 < 633 := by
      unfold DampedB2Core.checkOneEmbTrie at hchk
      rcases e with ⟨cid, _, _, _, _, _⟩
      rw [Bool.and_eq_true] at hchk
      exact Nat.blt_eq.mp hchk.1
    obtain ⟨reqPure, hpure, hαSat⟩ := DampedB2Core.checkOneEmbTrie_sound hd5 hd14 hchk hlen h59 heval
    have hcidEq : (DampedB2Core.toEmbCert e).cfgId = e.1 := by rcases e with ⟨_, _, _, _, _, _⟩; rfl
    refine ⟨reqPure, ?_, hαSat⟩
    exact VerifiedRot583.verifyEmbPure_activeCfgs583_of_activeCfgs633
      (hcidEq ▸ hlt633) (hcidEq ▸ hAct) hpure

private theorem embPure_active583_of_evalCondIvDihV {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {{d : ℕ}} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (embs : List DampedB2Core.EmbWildItem)
    (hEmbs583 : checkEmbsActive583 d embs = true)
    {{eid rot : ℕ}} {{isRev : Bool}}
    (heid : eid < embs.length) (hrot : rot < d)
    (hevalDih : DampedB2Core.evalCondIvDihV d rot isRev
      (DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id))
      (DampedB2Core.reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hAll583 := Route2Sub583.checkEmbsActive583_sound hEmbs583
  let e := embs.getD eid (0, [], false, [], [], [])
  have heMem : e ∈ embs := by
    simp only [e, List.getD, List.getElem?_eq_getElem heid, Option.getD_some]
    exact List.getElem_mem heid
  obtain ⟨heAct1, hchkE⟩ := hAll583 e heMem
  have heActive : isActive583 (DampedB2Core.toEmbCert e).cfgId = true := by
    rcases e with ⟨_, _, _, _, _, _⟩; exact heAct1
  let v0 := DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id)
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have hlink0_get : ∀ u < d, (linkListOf T' D0).getD u 0 = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu; unfold linkListOf; rw [hdEq]; exact list_map_range_getD_586 _ hu
  have hv0_sp : ∀ u < d, v0 u = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu; dsimp only [v0]; rw [DampedB2Core.valAt_spoke hlen0 hu, hlink0_get u hu]
  have hv0_hat : ∀ i < d, v0 (d + i) = clampedDeg T' (rotW T' D0 ((i + 1) % d) 2) := by
    intro i hi
    have hlt2 : d + i < 2 * d := by omega
    have hnotd : ¬ (d + i < d) := by omega
    dsimp only [v0]; unfold DampedB2Core.valAt
    simp only [hnotd, hlt2, ite_false, ite_true, Nat.add_sub_cancel_left]
    unfold assignOf varVert; rw [ite_eq_left (by omega)]
    dsimp only [id]; rw [show 100 + i - 100 = i by omega, hdEq]
  have hv0_fan : ∀ i < d, ∀ r < 3,
      v0 (2 * d + 3 * i + r) = clampedDeg T' (rotW T' D0 i
        (if r = 0 then 3 else if r = 1 then 4 else T'.graph.degree (oneRing T' D0 i) - 3)) := by
    intro i hi r hr
    have h1 : ¬ (2 * d + 3 * i + r < d) := by omega
    have h2 : ¬ (2 * d + 3 * i + r < 2 * d) := by omega
    have h3 : 2 * d + 3 * i + r < 5 * d := by omega
    dsimp only [v0]; unfold DampedB2Core.valAt
    simp only [h1, h2, h3, ite_false, ite_true]
    rw [show 2 * d + 3 * i + r - 2 * d = 3 * i + r by omega]
    unfold assignOf varVert; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only [id]
    rw [show 200 + (3 * i + r) - 200 = 3 * i + r by omega, show (3 * i + r) / 3 = i by omega, show (3 * i + r) % 3 = r by omega]
  let er : T'.Dart := (⇑T'.rotation.next)^[rot] D0
  have her_fst : er.fst = D0.fst := iterate_next_fst T' rot D0
  have her_deg : T'.graph.degree er.fst = d := by rw [her_fst, hdEq]
  have finishDih : ∀ (T'' : SphericalMap m) (hT'' : T'' = T ∨ T'' = T.mirror)
      (hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
      T''.graph.degree D'.fst = d →
      (∀ k tk, DampedB2Core.dihB2CoordV d rot isRev v0 k = some tk →
        DampedB2Core.valAt d (linkListOf T'' D') (assignOf T'' D' (linkListOf T'' D') d id) k = v0 tk) →
      ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
        ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
          T''.graph.degree D'.fst ≤ 14 ∧
          ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
            isActive583 ec.cfgId = true ∧
            verifyEmbPure (T''.graph.degree D'.fst)
              ((List.range (T''.graph.degree D'.fst)).map fun j =>
                min (T''.graph.degree (oneRing T'' D' j)) 9)
              VerifiedRot583.activeCfgs583 ec = some reqs ∧
            ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
    intro T'' hT'' hI6'' D' hdeg' hvalEq
    have hlen' : (linkListOf T'' D').length = d := by simp [linkListOf, hdeg']
    have h59' : ∀ u < d, 5 ≤ (linkListOf T'' D').getD u 0 ∧ (linkListOf T'' D').getD u 0 ≤ 9 := by
      intro u hu
      have hu' : u < (linkListOf T'' D').length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
      simpa [linkListOf, hdeg'] using clampedDeg_bounds hI6''.minDeg (oneRing T'' D' u)
    let α' := assignOf T'' D' (linkListOf T'' D') d id
    have heval' : DampedB2Core.evalCondIv (DampedB2Core.valAt d (linkListOf T'' D') α')
        (DampedB2Core.reqsOfEmbItem e) = true := by
      have hgen : ∀ cs : List DampedB2Core.CondIv,
          DampedB2Core.evalCondIvDihV d rot isRev v0 cs = true →
          DampedB2Core.evalCondIv (DampedB2Core.valAt d (linkListOf T'' D') α') cs = true := by
        intro cs; induction cs with
        | nil => intro _; rfl
        | cons c rest ih =>
          rcases c with ⟨k, clo, chi⟩; intro hc
          unfold DampedB2Core.evalCondIvDihV at hc
          cases hcd : DampedB2Core.dihB2CoordV d rot isRev v0 k with
          | none => rw [hcd] at hc; cases hc
          | some tk =>
            rw [hcd] at hc; unfold DampedB2Core.evalCondIv; rw [hvalEq k tk hcd]
            by_cases hsat : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = true
            · simp only [hsat, ite_true] at hc ⊢; exact ih hc
            · have hf : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = false := Bool.eq_false_iff.mpr hsat
              simp [hf] at hc
      exact hgen _ hevalDih
    obtain ⟨reqPure, hpure583, hαSat⟩ := checkOneEmb583_sound hd5 hd14 heAct1 hchkE hlen' h59' heval'
    have hSatPure : ∀ vc degReq, (vc, degReq) ∈ reqPure → b2VarDeg T'' D' vc = degReq := by
      intro vc degReq hmemP
      have hαEq : α' vc = degReq := hαSat vc degReq hmemP
      obtain ⟨hvcRange, _, hdeg8⟩ := verifyEmbPure_req_bounds_586 (by omega) hpure583 hmemP
      have hminEq : α' vc = min (walkB2VarDeg T'' D' vc) 9 :=
        assignOf_id_eq_walkB2VarDeg T'' D' (linkListOf T'' D') d hvcRange
      have hwEq : walkB2VarDeg T'' D' vc = b2VarDeg T'' D' vc := rfl
      rw [hminEq, hwEq] at hαEq; omega
    refine ⟨T'', hT'', hI6'', D', by omega, DampedB2Core.toEmbCert e, reqPure, heActive, ?_, hSatPure⟩
    simpa [hdeg', linkListOf, clampedDeg] using hpure583
{cases_is_rev_block}

/-- Per-degree pure-kernel (`by decide +kernel`) signed Circular DP certificate for `583` configs (`rules319`). -/
structure DegreeCert583 (d : ℕ) where
  outPos : List DampedB2Core.OutRule
  outNegClq : List DampedB2Core.InClique
  posTbl : PosSubTable
  negTbl : NegSubTable
  embs : List DampedB2Core.EmbWildItem
  outPos_ok : ((if 7 ≤ d then outPos319 d else outPos281 d) == outPos) = true
  outNegClq_ok : (outNegClq281 d == outNegClq) = true
  posTbl_ok : beqPosSubTable (if 7 ≤ d then buildPosSubTable319 d else buildPosSubTable281 d) posTbl = true
  negTbl_ok : beqNegSubTable (buildNegSubTable281 d) negTbl = true
  ok_embs : checkEmbsActive583 d embs = true
  ok_dp : checkDegSignedDP d outPos outNegClq posTbl negTbl embs = true

theorem exists_active583_embPure_of_deg {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {{d : ℕ}} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst)
    (cert : DegreeCert583 d) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have h59_0 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 0 ∧ (linkListOf T' D0).getD u 0 ≤ 9 := by
    intro u hu
    have hu' : u < (linkListOf T' D0).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simpa [linkListOf, hdEq] using clampedDeg_bounds hI6'.minDeg (oneRing T' D0 u)
  by_cases hd7 : 7 ≤ d
  · have hNet := dartNet319_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 (by omega)
    dsimp only at hNet; rw [hdEq] at hNet hPos
    have hPosUb : 0 < 20 * (6 - (d : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules319.toList d (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules319.toList d (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    have houtP : (outPos319 d == cert.outPos) = true := by simpa [hd7] using cert.outPos_ok
    have hposT : beqPosSubTable (buildPosSubTable319 d) cert.posTbl = true := by simpa [hd7] using cert.posTbl_ok
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      Route2Sub583.signedH9_extract_319 hd7 hd14
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        houtP cert.outNegClq_ok hposT cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosUb
    exact embPure_active583_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih
  · have hlt7 : T'.graph.degree D0.fst < 7 := by omega
    have hEqNet := dartNet_φ319_eq_φ281_of_deg_lt_7 T' D0.fst hlt7
    rw [hEqNet] at hPos
    have hNet := dartNet281_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 (by omega)
    dsimp only at hNet; rw [hdEq] at hNet hPos
    have hPosUb : 0 < 20 * (6 - (d : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    have houtP : (outPos281 d == cert.outPos) = true := by simpa [hd7] using cert.outPos_ok
    have hposT : beqPosSubTable (buildPosSubTable281 d) cert.posTbl = true := by simpa [hd7] using cert.posTbl_ok
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      SignedH9DP586.signedH9_extract hd5 hd14
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        houtP cert.outNegClq_ok hposT cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosUb
    exact embPure_active583_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih

theorem exists_active583_embPure_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {{m : ℕ}} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr := by
  obtain ⟨T', hT'Choice, hI6', D0, hCanon, hPos⟩ := exists_canon_pos_dart_319 T hInt6 hInt6M
  obtain ⟨hd5, hd14⟩ := deg_le_14_of_pos_319 hI6' D0 hPos
  exact exists_active583_embPure_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 rfl hd5 hd14
    hCanon hPos (certs (T'.graph.degree D0.fst) hd5 hd14)

theorem embWitnessUnavoidable583_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d) :
    VerifiedRot583.EmbWitnessUnavoidable583 := by
  intro m T hI6 hI6M
  obtain ⟨T', hT', _hI6', D0, hd14, ec, reqs, _hAct583, hpure, hreqs⟩ :=
    exists_active583_embPure_of_certs certs T hI6 hI6M
  have hd100 : T'.graph.degree D0.fst ≤ 100 := Nat.le_trans hd14 (by decide)
  rcases hT' with rfl | rfl
  · exact Or.inl ⟨D0, ec, reqs, hd100, hpure, hreqs⟩
  · exact Or.inr ⟨D0, ec, reqs, hd100, hpure, hreqs⟩

theorem four_color_spherical_of_signed583_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {{n : ℕ}} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot583.four_color_spherical_of_embWitness583
    (embWitnessUnavoidable583_of_certs certs) M

theorem four_color_planeMap_of_signed583_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {{n : ℕ}} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot583.four_color_planeMap_of_embWitness583
    (embWitnessUnavoidable583_of_certs certs) M

end SimpleGraph.SphericalMap
"""
    snd583_full = "\n".join(prefix_lines) + "\n" + bridge_319
    write_if_changed(LEAN583_DIR / "SignedH9DPSoundness583.lean", snd583_full)

    ufc_lines = [
        "import SignedH9DPSoundness583",
        "import SignedH9DegWrappers583",
        "import SignedH9Deg07_583",
        "import SignedH9Deg08_583",
        "import SignedH9Deg09_583",
        "import SignedH9Deg10_583",
        "import SignedH9Deg11_583",
        "import SignedH9Deg12_583",
        "import SignedH9Deg13_583",
        "import SignedH9Deg14_583",
        "",
        "/-!",
        "# UnconditionalFourColor583: Zero-`native_decide`, Witness-Free `583`-Configuration Four-Color Theorem",
        "",
        "Unconditionally proves the Four-Color Theorem in Lean 4's pure C++ kernel (`0 sorry`, `0 native_decide`,",
        "`0` custom axioms — depending strictly on `[propext, Classical.choice, Quot.sound]`) using ONLY",
        "**`583` active reducible configurations** (`225 D + 358 C`, strictly `50` fewer than RSST's `633`: `582`",
        "RSST dropping `[167, 295, 299, 315]` plus `1` custom `r = 14, m = 9` adjacent-edge C-reducible",
        "configuration `dcSuper270Cfg` at `cid = 633`) and **`319` mirror-closed signed discharging rules**",
        "(`163` schemas = `rules281 ++ extra38`, `SCALE = 20`, `max_cp = 12`, `tail_d0 = 15`).",
        "-/",
        "",
        "namespace UnconditionalFourColor583",
        "",
        "open SimpleGraph SimpleGraph.SphericalMap Window2BallRigidity DischargingExec EmbWitnessPure",
        "open Route1Proto586 Route2Sub583",
        "",
    ]
    for dd in range(5, 15):
        if dd in (5, 6):
            src_ns = f"SignedH9D{dd:02d}"
            w_ns = f"SignedH9D{dd:02d}_583"
        else:
            src_ns = f"SignedH9D{dd:02d}_583"
            w_ns = f"SignedH9D{dd:02d}_583"
        ufc_lines += [
            f"def cert{dd:02d} : DegreeCert583 {dd} :=",
            f"  ⟨{src_ns}.outPos, {src_ns}.outNegClq, {src_ns}.posTbl, {src_ns}.negTbl, {src_ns}.embs,",
            f"   {src_ns}.outPos_ok, {src_ns}.outNegClq_ok, {src_ns}.posTbl_ok, {src_ns}.negTbl_ok,",
            f"   {w_ns}.ok_embs, {w_ns}.ok_dp⟩",
            "",
        ]
    ufc_lines += [
        "def allCerts583 : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d := fun d h5 h14 =>",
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
        "theorem active583_card_eq_583 :",
        "    ((List.range 634).filter Route2Sub583.isActive583).length = 583 :=",
        "  Route2Sub583.active583_card_eq_583",
        "",
        "theorem fastTangleRegistry583_strata :",
        "    FastTangleRegistry583.fastTangleRegistry583.D.length = 225 ∧",
        "    FastTangleRegistry583.fastTangleRegistry583.C.length = 358 :=",
        "  FastTangleRegistry583.fastTangleRegistry583_strata",
        "",
        "theorem fastTangleRegistry583_total :",
        "    FastTangleRegistry583.fastTangleRegistry583.D.length +",
        "    FastTangleRegistry583.fastTangleRegistry583.C.length = 583 :=",
        "  FastTangleRegistry583.fastTangleRegistry583_total",
        "",
        "theorem unavoidable_active583 {m : ℕ} (T : SphericalMap m)",
        "    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :",
        "    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧",
        "      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),",
        "        T'.graph.degree D0.fst ≤ 14 ∧",
        "        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),",
        "          isActive583 ec.cfgId = true ∧",
        "          verifyEmbPure (T'.graph.degree D0.fst)",
        "            ((List.range (T'.graph.degree D0.fst)).map fun j =>",
        "              min (T'.graph.degree (oneRing T' D0 j)) 9)",
        "            VerifiedRot583.activeCfgs583 ec = some reqs ∧",
        "          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr :=",
        "  exists_active583_embPure_of_certs allCerts583 T hInt6 hInt6M",
        "",
        "theorem four_color_spherical_583 {n : ℕ} (M : SphericalMap n) : M.graph.Colorable 4 :=",
        "  four_color_spherical_of_signed583_dp allCerts583 M",
        "",
        "theorem four_color_planeMap_583 {n : ℕ} (M : PlaneMap n) : M.graph.Colorable 4 :=",
        "  four_color_planeMap_of_signed583_dp allCerts583 M",
        "",
        "theorem four_color_fintype_583 {V : Type*} [Fintype V]",
        "    (G : SimpleGraph V)",
        "    (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding))",
        "    (hFills : R.Fills) :",
        "    G.Colorable 4 := by",
        "  obtain ⟨c⟩ := four_color_spherical_583 ⟨G.map (Fintype.equivFin V).toEmbedding, R, hFills⟩",
        "  exact ⟨c.comp (SimpleGraph.Iso.map (Fintype.equivFin V) G).toHom⟩",
        "",
        "end UnconditionalFourColor583",
        "",
    ]
    write_if_changed(LEAN583_DIR / "UnconditionalFourColor583.lean", "\n".join(ufc_lines))

    main_src = (ROUTE1_DIR / "Main586.lean").read_text(encoding="utf-8")
    main_583 = main_src.replace("586", "583").replace("47", "50")
    main_583 = "\n".join(ln for ln in main_583.splitlines() if not ln.startswith("#print axioms ")) + "\n"
    write_if_changed(LEAN583_DIR / "Main583.lean", main_583)


def main() -> None:
    LEAN583_DIR.mkdir(parents=True, exist_ok=True)
    gen_active583_and_pure_certs()
    gen_fast_tangle_and_rot_583()
    rules319_s20 = gen_rules319_karp_and_core_soundness()
    plan = gen_all_degree_certs_583(rules319_s20)
    gen_soundness_and_main583()
    (LEAN583_DIR / "deg_583_shard_plan.json").write_text(json.dumps(plan, indent=2), encoding="utf-8")
    print(f"[gen_lean583] Generated all lean583 modules! plan: {json.dumps(plan)}")


if __name__ == "__main__":
    main()
