import UnconditionalI6CGenus2Positivity
import UnconditionalI6CB2AndFanoE6

private theorem rangeAscAux_eq_aux : ∀ cur rem,
    UnconditionalI6CGenus2Positivity.rangeAscAux cur rem = UnconditionalI6CB2AndFanoE6.rangeAscAux cur rem
  | _, 0 => rfl
  | cur, rem + 1 => congrArg (cur :: ·) (rangeAscAux_eq_aux (cur + 1) rem)

private theorem rangeAscAux_eq :
    UnconditionalI6CGenus2Positivity.rangeAscAux = UnconditionalI6CB2AndFanoE6.rangeAscAux :=
  funext fun c => funext fun r => rangeAscAux_eq_aux c r

private theorem genBellRGS_eq_aux : ∀ k m,
    UnconditionalI6CGenus2Positivity.genBellRGS k m = UnconditionalI6CB2AndFanoE6.genBellRGS k m
  | 0, _ => rfl
  | k + 1, m => by
    dsimp [UnconditionalI6CGenus2Positivity.genBellRGS, UnconditionalI6CB2AndFanoE6.genBellRGS]
    rw [rangeAscAux_eq]
    congr 1
    funext v acc
    rw [genBellRGS_eq_aux k _]

private theorem allBell6_eq :
    UnconditionalI6CGenus2Positivity.allBell6 = UnconditionalI6CB2AndFanoE6.allBell6 := by
  dsimp [UnconditionalI6CGenus2Positivity.allBell6, UnconditionalI6CB2AndFanoE6.allBell6]
  rw [genBellRGS_eq_aux]

private theorem chooseSubsetsAux_eq_aux : ∀ xs m,
    UnconditionalI6CGenus2Positivity.chooseSubsetsAux xs m = UnconditionalI6CB2AndFanoE6.chooseSubsetsAux xs m
  | [], 0 => rfl
  | _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | x :: xs, m + 1 => by
    dsimp [UnconditionalI6CGenus2Positivity.chooseSubsetsAux, UnconditionalI6CB2AndFanoE6.chooseSubsetsAux]
    rw [chooseSubsetsAux_eq_aux xs m, chooseSubsetsAux_eq_aux xs (m + 1)]

private theorem chooseSubsets6_eq :
    UnconditionalI6CGenus2Positivity.chooseSubsets6 = UnconditionalI6CB2AndFanoE6.chooseSubsets6 :=
  funext fun k => chooseSubsetsAux_eq_aux [0, 1, 2, 3, 4, 5] k

private theorem p6AuditSummary_eq :
    UnconditionalI6CGenus2Positivity.p6AuditSummary = UnconditionalI6CB2AndFanoE6.p6AuditSummary := by
  have hv : UnconditionalI6CGenus2Positivity.valid2ColoredP6 = UnconditionalI6CB2AndFanoE6.valid2ColoredP6 := rfl
  have hn : @UnconditionalI6CGenus2Positivity.nubByEq = @UnconditionalI6CB2AndFanoE6.nubByEq := rfl
  have hl : UnconditionalI6CGenus2Positivity.listGetNat = UnconditionalI6CB2AndFanoE6.listGetNat := rfl
  dsimp [UnconditionalI6CGenus2Positivity.p6AuditSummary, UnconditionalI6CB2AndFanoE6.p6AuditSummary]
  simp only [allBell6_eq, chooseSubsets6_eq, hv, hn, hl]; try rfl

theorem UnconditionalI6CGenus2PositivityProved.theoremProved :
    UnconditionalI6CGenus2Positivity.Statement := by
  dsimp [UnconditionalI6CGenus2Positivity.Statement]
  rw [p6AuditSummary_eq]
  exact ⟨UnconditionalI6CB2AndFanoE6.genus2_six_unit_master_identity,
         UnconditionalI6CB2AndFanoE6.i6c_genus2_sharp_universal_ceiling_n_le_13,
         UnconditionalI6CB2AndFanoE6.bell203_p6_corner_classification,
         UnconditionalI6CB2AndFanoE6.unconditional_i6c_R2_delta2_b2_positivity,
         UnconditionalI6CB2AndFanoE6.symplectic_wallach_staircase_k8_hook_law⟩
