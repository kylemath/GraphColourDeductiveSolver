import K3SynthExec

/-!
# K3SynthDict74: Deductive Synthesis & Soundness of All `74 / 74` Prime Tangle Tables from `seedK3`

1. **`all74_progs_cover_atom_graphs` (Pure Kernel `decide`, `0` reflection axioms):**
   Verifies across all `74` `K3Prog` programs (`6 L + 39 M + 29 R`) that every program starts at
   `SingleRuleK3.K3Prog.seedK3` and covers every boundary and interior adjacency edge of its atom.
2. **`seedK3_synthesizes_valid_dict74` (Single Consolidated Synthesis Certificate):**
   Proves that `synthDict74FromSeedK3` (constructed directly from `seedK3` via `evalK3ProgCanonFast`)
   equals `dict74Exec` bit-for-bit across all `15,567` canonical entries and satisfies
   `FastTangleExec.checkPrimeDictValid`, yielding `dict74Exec_valid_from_seedK3` deductively.
-/

namespace K3SynthDict74
open SingleRuleK3 FastTangleExec FastTangleData586 K3SynthExec

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
/-- **Pure-Kernel Graph Coverage Certificate (`0` `native_decide`)**:
Every one of the `74` `K3Prog` triangle programs starts at `seedK3` and covers all edges of its atom. -/
theorem all74_progs_cover_atom_graphs : checkAll74ProgCover = true := by
  decide

/-- **Single Consolidated `seedK3` Dictionary Synthesis & Validity Certificate**:
Synthesizes `synthDict74FromSeedK3` from `SingleRuleK3.K3Prog.seedK3`, verifies bit-for-bit equality
with `dict74Exec`, and certifies `checkPrimeDictValid synthDict74FromSeedK3 = true`. -/
theorem seedK3_synthesizes_valid_dict74 :
    (checkAll72FromSeedK3 &&
      (checkAll74FromSeedK3 &&
        (decide (dict74Exec = synthDict74FromSeedK3) &&
          FastTangleExec.checkPrimeDictValid synthDict74FromSeedK3))) = true := by
  native_decide

theorem dict72Exec_all72_synthesized_from_seedK3 :
    checkAll72FromSeedK3 = true :=
  bool_and_left seedK3_synthesizes_valid_dict74

theorem dict74Exec_all74_synthesized_from_seedK3 :
    checkAll74FromSeedK3 = true :=
  bool_and_left (bool_and_right seedK3_synthesizes_valid_dict74)

theorem dict74Exec_eq_synthDict74FromSeedK3 :
    dict74Exec = synthDict74FromSeedK3 :=
  of_decide_eq_true (bool_and_left (bool_and_right (bool_and_right seedK3_synthesizes_valid_dict74)))

theorem synthDict74FromSeedK3_valid :
    FastTangleExec.checkPrimeDictValid synthDict74FromSeedK3 = true :=
  bool_and_right (bool_and_right (bool_and_right seedK3_synthesizes_valid_dict74))

/-- **Deductive Prime Dictionary Validity from `seedK3`**:
Replaces standalone local backtracking by rewriting `dict74Exec` to `synthDict74FromSeedK3`
(paired with pure-kernel edge coverage `all74_progs_cover_atom_graphs`). -/
theorem dict74Exec_valid_from_seedK3 :
    FastTangleExec.checkPrimeDictValid dict74Exec = true := by
  have _hCover : checkAll74ProgCover = true := all74_progs_cover_atom_graphs
  rw [dict74Exec_eq_synthDict74FromSeedK3]
  exact synthDict74FromSeedK3_valid

end K3SynthDict74
