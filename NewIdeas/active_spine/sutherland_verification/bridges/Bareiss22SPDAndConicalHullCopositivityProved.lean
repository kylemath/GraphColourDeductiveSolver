import Bareiss22SPDAndConicalHullCopositivity
import K6Hex33GlobalPositivity

private theorem sumFin_eq_aux : ∀ (n : Nat) (f : Fin n → Int),
    Bareiss22SPDAndConicalHullCopositivity.sumFin n f = K6Hex33GlobalPositivity.sumFin n f
  | 0, _ => rfl
  | n + 1, f => congrArg (· + f (Fin.last n)) (sumFin_eq_aux n _)

private theorem sumFin_eq : Bareiss22SPDAndConicalHullCopositivity.sumFin = K6Hex33GlobalPositivity.sumFin :=
  funext fun n => funext fun f => sumFin_eq_aux n f

private theorem quadForm_eq {n : Nat} :
    @Bareiss22SPDAndConicalHullCopositivity.quadForm n = @K6Hex33GlobalPositivity.quadForm n := by
  funext G x
  dsimp [Bareiss22SPDAndConicalHullCopositivity.quadForm, K6Hex33GlobalPositivity.quadForm]
  simp only [sumFin_eq]

private theorem coneVec_eq {r n : Nat} :
    @Bareiss22SPDAndConicalHullCopositivity.coneVec r n = @K6Hex33GlobalPositivity.coneVec r n := by
  funext ray α i
  dsimp [Bareiss22SPDAndConicalHullCopositivity.coneVec, K6Hex33GlobalPositivity.coneVec]
  simp only [sumFin_eq]

private theorem rayGram_eq {r n : Nat} :
    @Bareiss22SPDAndConicalHullCopositivity.rayGram r n = @K6Hex33GlobalPositivity.rayGram r n := by
  funext G ray a b
  dsimp [Bareiss22SPDAndConicalHullCopositivity.rayGram, K6Hex33GlobalPositivity.rayGram]
  simp only [sumFin_eq]

private theorem allFin_eq_aux : ∀ (n : Nat) (P : Fin n → Bool),
    Bareiss22SPDAndConicalHullCopositivity.allFin n P = K6Hex33GlobalPositivity.allFin n P
  | 0, _ => rfl
  | n + 1, P => congrArg (· && P (Fin.last n)) (allFin_eq_aux n _)

private theorem allFin_eq : Bareiss22SPDAndConicalHullCopositivity.allFin = K6Hex33GlobalPositivity.allFin :=
  funext fun n => funext fun P => allFin_eq_aux n P

private theorem isBareissPD_eq_aux : ∀ (m : Nat) (pPrev : Int) (A : Fin m → Fin m → Int),
    Bareiss22SPDAndConicalHullCopositivity.isBareissPD m pPrev A = K6Hex33GlobalPositivity.isBareissPD m pPrev A
  | 0, _, _ => rfl
  | m + 1, pPrev, A => by
    dsimp [Bareiss22SPDAndConicalHullCopositivity.isBareissPD, K6Hex33GlobalPositivity.isBareissPD]
    simp only [allFin_eq]
    exact congrArg (_ && ·) (isBareissPD_eq_aux m (A (Fin.last m) (Fin.last m)) (K6Hex33GlobalPositivity.bareissNext pPrev A))

private theorem isBareissPD_eq : Bareiss22SPDAndConicalHullCopositivity.isBareissPD = K6Hex33GlobalPositivity.isBareissPD :=
  funext fun m => funext fun pPrev => funext fun A => isBareissPD_eq_aux m pPrev A

private theorem evalPolyZ_eq_aux : ∀ (cs : List Int) (u : Int),
    Bareiss22SPDAndConicalHullCopositivity.evalPolyZ cs u = K6Hex33GlobalPositivity.evalPolyZ cs u
  | [], _ => rfl
  | c :: cs, u => congrArg (c + u * ·) (evalPolyZ_eq_aux cs u)

private theorem evalPolyZ_eq : Bareiss22SPDAndConicalHullCopositivity.evalPolyZ = K6Hex33GlobalPositivity.evalPolyZ :=
  funext fun cs => funext fun u => evalPolyZ_eq_aux cs u

theorem Bareiss22SPDAndConicalHullCopositivityProved.theoremProved :
    Bareiss22SPDAndConicalHullCopositivity.Statement := by
  dsimp [Bareiss22SPDAndConicalHullCopositivity.Statement]
  simp only [isBareissPD_eq, quadForm_eq, evalPolyZ_eq, rayGram_eq, coneVec_eq]
  exact ⟨K6Hex33GlobalPositivity.isBareissPD_implies_quadForm_pos,
         K6Hex33GlobalPositivity.pent2_0_hex33_0_strict_pos,
         K6Hex33GlobalPositivity.bipent33_0_hex33_0_strict_pos,
         K6Hex33GlobalPositivity.snark_u1_positive_yet_u0_tait_zero,
         K6Hex33GlobalPositivity.kempe_core_domination_forces_u0_tait_pos,
         fun G ray hR α hα hnz => K6Hex33GlobalPositivity.strict_conical_positivity_from_pos_rayGram G ray hR α hα hnz,
         K6Hex33GlobalPositivity.conical_positivity_coexists_with_linear_span_indefiniteness⟩
