import K6Hex33EquatorDualityAndLorentzianCone
import K6ForwardConePositivity

set_option linter.unusedSimpArgs false

private theorem dot_eq_aux : ∀ (u v : List Int), K6Hex33EquatorDualityAndLorentzianCone.dot u v = K6ForwardConePositivity.dot u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg (x * y + ·) (dot_eq_aux xs ys)
private theorem dot_eq : K6Hex33EquatorDualityAndLorentzianCone.dot = K6ForwardConePositivity.dot := funext fun u => funext fun v => dot_eq_aux u v

private theorem sumSq_eq_aux : ∀ (u : List Int), K6Hex33EquatorDualityAndLorentzianCone.sumSq u = K6ForwardConePositivity.sumSq u
  | [] => rfl
  | x :: xs => congrArg (x * x + ·) (sumSq_eq_aux xs)
private theorem sumSq_eq : K6Hex33EquatorDualityAndLorentzianCone.sumSq = K6ForwardConePositivity.sumSq := funext sumSq_eq_aux

private theorem sumAbs_eq_aux : ∀ (u : List Int), K6Hex33EquatorDualityAndLorentzianCone.sumAbs u = K6ForwardConePositivity.sumAbs u
  | [] => rfl
  | x :: xs => congrArg (K6ForwardConePositivity.absInt x + ·) (sumAbs_eq_aux xs)
private theorem sumAbs_eq : K6Hex33EquatorDualityAndLorentzianCone.sumAbs = K6ForwardConePositivity.sumAbs := funext sumAbs_eq_aux

private theorem vecAdd_eq_aux : ∀ (u v : List Int), K6Hex33EquatorDualityAndLorentzianCone.vecAdd u v = K6ForwardConePositivity.vecAdd u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x + y) :: ·) (vecAdd_eq_aux xs ys)
private theorem vecAdd_eq : K6Hex33EquatorDualityAndLorentzianCone.vecAdd = K6ForwardConePositivity.vecAdd := funext fun u => funext fun v => vecAdd_eq_aux u v

private theorem vecSub_eq_aux : ∀ (u v : List Int), K6Hex33EquatorDualityAndLorentzianCone.vecSub u v = K6ForwardConePositivity.vecSub u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x - y) :: ·) (vecSub_eq_aux xs ys)
private theorem vecSub_eq : K6Hex33EquatorDualityAndLorentzianCone.vecSub = K6ForwardConePositivity.vecSub := funext fun u => funext fun v => vecSub_eq_aux u v

private theorem zeroVec_eq_aux : ∀ (n : Nat), K6Hex33EquatorDualityAndLorentzianCone.zeroVec n = K6ForwardConePositivity.zeroVec n
  | 0 => rfl
  | n + 1 => congrArg (0 :: ·) (zeroVec_eq_aux n)
private theorem zeroVec_eq : K6Hex33EquatorDualityAndLorentzianCone.zeroVec = K6ForwardConePositivity.zeroVec := funext zeroVec_eq_aux

private theorem matAdd_eq_aux : ∀ (A B : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.matAdd A B = K6ForwardConePositivity.matAdd A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [K6Hex33EquatorDualityAndLorentzianCone.matAdd, K6ForwardConePositivity.matAdd]
    rw [vecAdd_eq, matAdd_eq_aux rs1 rs2]
private theorem matAdd_eq : K6Hex33EquatorDualityAndLorentzianCone.matAdd = K6ForwardConePositivity.matAdd := funext fun A => funext fun B => matAdd_eq_aux A B

private theorem matSub_eq_aux : ∀ (A B : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.matSub A B = K6ForwardConePositivity.matSub A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [K6Hex33EquatorDualityAndLorentzianCone.matSub, K6ForwardConePositivity.matSub]
    rw [vecSub_eq, matSub_eq_aux rs1 rs2]
private theorem matSub_eq : K6Hex33EquatorDualityAndLorentzianCone.matSub = K6ForwardConePositivity.matSub := funext fun A => funext fun B => matSub_eq_aux A B

private theorem gramRows_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.gramRows n M = K6ForwardConePositivity.gramRows n M
  | [] => by dsimp [K6Hex33EquatorDualityAndLorentzianCone.gramRows, K6ForwardConePositivity.gramRows, K6Hex33EquatorDualityAndLorentzianCone.zeroMat, K6ForwardConePositivity.zeroMat]; simp only [zeroVec_eq]
  | r :: rs => by dsimp [K6Hex33EquatorDualityAndLorentzianCone.gramRows, K6ForwardConePositivity.gramRows]; rw [matAdd_eq, gramRows_eq_aux n rs]; try rfl
private theorem gramRows_eq : K6Hex33EquatorDualityAndLorentzianCone.gramRows = K6ForwardConePositivity.gramRows := funext fun n => funext fun M => gramRows_eq_aux n M

private theorem matTrans_eq_aux : ∀ (k : Nat) (M : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.matTrans k M = K6ForwardConePositivity.matTrans k M
  | 0, _ => rfl
  | k + 1, M => congrArg ((M.map (fun (r : List Int) => r.headD 0)) :: ·) (matTrans_eq_aux k (M.map List.tail))
private theorem matTrans_eq : K6Hex33EquatorDualityAndLorentzianCone.matTrans = K6ForwardConePositivity.matTrans := funext fun k => funext fun M => matTrans_eq_aux k M

private theorem subAt_eq_aux : ∀ (k : Nat) (c : Int) (xs : List Int), K6Hex33EquatorDualityAndLorentzianCone.subAt k c xs = K6ForwardConePositivity.subAt k c xs
  | 0, _, [] => rfl
  | _ + 1, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | k + 1, c, x :: xs => congrArg (x :: ·) (subAt_eq_aux k c xs)
private theorem subAt_eq : K6Hex33EquatorDualityAndLorentzianCone.subAt = K6ForwardConePositivity.subAt := funext fun k => funext fun c => funext fun xs => subAt_eq_aux k c xs

private theorem subDiag_eq_aux : ∀ (k : Nat) (bs : List Int) (rows : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.subDiag k bs rows = K6ForwardConePositivity.subDiag k bs rows
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | k, b :: bs, r :: rows => by
    dsimp [K6Hex33EquatorDualityAndLorentzianCone.subDiag, K6ForwardConePositivity.subDiag]
    rw [subAt_eq, subDiag_eq_aux (k + 1) bs rows]; try rfl
private theorem subDiag_eq : K6Hex33EquatorDualityAndLorentzianCone.subDiag = K6ForwardConePositivity.subDiag := funext fun k => funext fun bs => funext fun rows => subDiag_eq_aux k bs rows

private theorem allMinLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.allMinLen n M = K6ForwardConePositivity.allMinLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (n ≤ r.length) && ·) (allMinLen_eq_aux n rs)
private theorem allMinLen_eq : K6Hex33EquatorDualityAndLorentzianCone.allMinLen = K6ForwardConePositivity.allMinLen := funext fun n => funext fun M => allMinLen_eq_aux n M

private theorem allExactLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.allExactLen n M = K6ForwardConePositivity.allExactLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (r.length == n) && ·) (allExactLen_eq_aux n rs)
private theorem allExactLen_eq : K6Hex33EquatorDualityAndLorentzianCone.allExactLen = K6ForwardConePositivity.allExactLen := funext fun n => funext fun M => allExactLen_eq_aux n M

private theorem isBorderSymmDiagDomAux_eq_aux : ∀ (fuel : Nat) (M : List (List Int)), K6Hex33EquatorDualityAndLorentzianCone.isBorderSymmDiagDomAux fuel M = K6ForwardConePositivity.isBorderSymmDiagDomAux fuel M
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [] :: _ => rfl
  | fuel + 1, (d :: b) :: rest => by
    dsimp [K6Hex33EquatorDualityAndLorentzianCone.isBorderSymmDiagDomAux, K6ForwardConePositivity.isBorderSymmDiagDomAux]
    rw [sumAbs_eq, allMinLen_eq, subDiag_eq, isBorderSymmDiagDomAux_eq_aux fuel _]
private theorem isBorderSymmDiagDomAux_eq : K6Hex33EquatorDualityAndLorentzianCone.isBorderSymmDiagDomAux = K6ForwardConePositivity.isBorderSymmDiagDomAux := funext fun f => funext fun M => isBorderSymmDiagDomAux_eq_aux f M

private theorem matVec_eq : K6Hex33EquatorDualityAndLorentzianCone.matVec = K6ForwardConePositivity.matVec := by
  funext M v; dsimp [K6Hex33EquatorDualityAndLorentzianCone.matVec, K6ForwardConePositivity.matVec]; simp only [dot_eq]
private theorem quadForm_eq : K6Hex33EquatorDualityAndLorentzianCone.quadForm = K6ForwardConePositivity.quadForm := by
  funext M v; dsimp [K6Hex33EquatorDualityAndLorentzianCone.quadForm, K6ForwardConePositivity.quadForm]; simp only [dot_eq, matVec_eq]
private theorem matMul_eq : K6Hex33EquatorDualityAndLorentzianCone.matMul = K6ForwardConePositivity.matMul := by
  funext n X Y; dsimp [K6Hex33EquatorDualityAndLorentzianCone.matMul, K6ForwardConePositivity.matMul]; simp only [matVec_eq, matTrans_eq]
private theorem inForwardCone_eq : K6Hex33EquatorDualityAndLorentzianCone.inForwardCone = K6ForwardConePositivity.inForwardCone := by
  funext n ell M v; dsimp [K6Hex33EquatorDualityAndLorentzianCone.inForwardCone, K6ForwardConePositivity.inForwardCone]; simp only [quadForm_eq, dot_eq]
private theorem checkSosDiagDom_eq : K6Hex33EquatorDualityAndLorentzianCone.checkSosDiagDom = K6ForwardConePositivity.checkSosDiagDom := by
  funext n K X R; dsimp [K6Hex33EquatorDualityAndLorentzianCone.checkSosDiagDom, K6ForwardConePositivity.checkSosDiagDom, K6Hex33EquatorDualityAndLorentzianCone.isBorderSymmDiagDom, K6ForwardConePositivity.isBorderSymmDiagDom]
  simp only [allExactLen_eq, matSub_eq, gramRows_eq, isBorderSymmDiagDomAux_eq]; try rfl
private theorem sLemmaMat_eq : K6Hex33EquatorDualityAndLorentzianCone.sLemmaMat = K6ForwardConePositivity.sLemmaMat := by
  funext n p q M A; dsimp [K6Hex33EquatorDualityAndLorentzianCone.sLemmaMat, K6ForwardConePositivity.sLemmaMat]; simp only [matSub_eq, matMul_eq, matTrans_eq]; try rfl
private theorem nappeStrictMat_eq : K6Hex33EquatorDualityAndLorentzianCone.nappeStrictMat = K6ForwardConePositivity.nappeStrictMat := by
  funext p q n ell Q A; dsimp [K6Hex33EquatorDualityAndLorentzianCone.nappeStrictMat, K6ForwardConePositivity.nappeStrictMat]; simp only [vecSub_eq, matVec_eq, matTrans_eq, matSub_eq]; try rfl

theorem K6Hex33EquatorDualityAndLorentzianConeProved.theoremProved :
    K6Hex33EquatorDualityAndLorentzianCone.Statement := by
  dsimp [K6Hex33EquatorDualityAndLorentzianCone.Statement]
  simp only [dot_eq, sumSq_eq, vecAdd_eq, vecSub_eq, matAdd_eq, matSub_eq, gramRows_eq, matTrans_eq, allExactLen_eq, matVec_eq, quadForm_eq, matMul_eq, inForwardCone_eq, checkSosDiagDom_eq, sLemmaMat_eq, nappeStrictMat_eq]
  exact ⟨K6ForwardConePositivity.pent2_hex33_all_six_eigenvalues_pos_all_u_pos,
         K6ForwardConePositivity.monotone_fiber_dominance_all_depths,
         K6ForwardConePositivity.lorentzian_cone_step_universal⟩
