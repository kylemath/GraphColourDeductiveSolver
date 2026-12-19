import Universal130DSingleLyapunovAndMultiConeNoGo
import K6BrauerSynthesisAnd130dNoGo

private theorem dot_eq_aux : ∀ (u v : List Int),
    Universal130DSingleLyapunovAndMultiConeNoGo.dot u v = K6BrauerSynthesisAnd130dNoGo.dot u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg (x * y + ·) (dot_eq_aux xs ys)

private theorem dot_eq : Universal130DSingleLyapunovAndMultiConeNoGo.dot = K6BrauerSynthesisAnd130dNoGo.dot :=
  funext fun u => funext fun v => dot_eq_aux u v

private theorem matVec_eq : Universal130DSingleLyapunovAndMultiConeNoGo.matVec = K6BrauerSynthesisAnd130dNoGo.matVec := by
  funext M v
  dsimp [Universal130DSingleLyapunovAndMultiConeNoGo.matVec, K6BrauerSynthesisAnd130dNoGo.matVec]
  simp only [dot_eq]

private theorem quadForm_eq : Universal130DSingleLyapunovAndMultiConeNoGo.quadForm = K6BrauerSynthesisAnd130dNoGo.quadForm := by
  funext M v
  dsimp [Universal130DSingleLyapunovAndMultiConeNoGo.quadForm, K6BrauerSynthesisAnd130dNoGo.quadForm]
  simp only [dot_eq, matVec_eq]

private theorem weightedLorentzianSum_eq_aux (v : List Int) :
    ∀ cs, Universal130DSingleLyapunovAndMultiConeNoGo.weightedLorentzianSum v cs =
      K6BrauerSynthesisAnd130dNoGo.weightedLorentzianSum v cs
  | [] => rfl
  | (w, ell, Q) :: rest => by
    dsimp [Universal130DSingleLyapunovAndMultiConeNoGo.weightedLorentzianSum,
           K6BrauerSynthesisAnd130dNoGo.weightedLorentzianSum]
    rw [dot_eq, quadForm_eq, weightedLorentzianSum_eq_aux v rest]

private theorem weightedLorentzianSum_eq :
    Universal130DSingleLyapunovAndMultiConeNoGo.weightedLorentzianSum =
      K6BrauerSynthesisAnd130dNoGo.weightedLorentzianSum :=
  funext fun v => funext fun cs => weightedLorentzianSum_eq_aux v cs

private theorem weightedQuadSum_eq_aux (v : List Int) :
    ∀ cs, Universal130DSingleLyapunovAndMultiConeNoGo.weightedQuadSum v cs =
      K6BrauerSynthesisAnd130dNoGo.weightedQuadSum v cs
  | [] => rfl
  | (w, M) :: rest => by
    dsimp [Universal130DSingleLyapunovAndMultiConeNoGo.weightedQuadSum,
           K6BrauerSynthesisAnd130dNoGo.weightedQuadSum]
    rw [quadForm_eq, weightedQuadSum_eq_aux v rest]

private theorem weightedQuadSum_eq :
    Universal130DSingleLyapunovAndMultiConeNoGo.weightedQuadSum =
      K6BrauerSynthesisAnd130dNoGo.weightedQuadSum :=
  funext fun v => funext fun cs => weightedQuadSum_eq_aux v cs

theorem Universal130DSingleLyapunovAndMultiConeNoGoProved.theoremProved :
    Universal130DSingleLyapunovAndMultiConeNoGo.Statement := by
  dsimp [Universal130DSingleLyapunovAndMultiConeNoGo.Statement]
  simp only [dot_eq, matVec_eq, quadForm_eq, weightedLorentzianSum_eq, weightedQuadSum_eq]
  exact ⟨K6BrauerSynthesisAnd130dNoGo.universal_all_signature_single_lyapunov_nogo,
         K6BrauerSynthesisAnd130dNoGo.multi_lorentzian_slemma_rank_obstruction,
         K6BrauerSynthesisAnd130dNoGo.collatz_wielandt_multi_lorentzian_slemma_nogo⟩
