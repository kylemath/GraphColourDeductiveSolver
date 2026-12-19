import K6DualSosCrossPairingPolarization
import K6CrossPairingPositivity

set_option linter.unusedSimpArgs false

private theorem dot_eq_aux : ∀ (u v : List Int), K6DualSosCrossPairingPolarization.dot u v = K6CrossPairingPositivity.dot u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg (x * y + ·) (dot_eq_aux xs ys)
private theorem dot_eq : K6DualSosCrossPairingPolarization.dot = K6CrossPairingPositivity.dot := funext fun u => funext fun v => dot_eq_aux u v

private theorem sumSq_eq_aux : ∀ (u : List Int), K6DualSosCrossPairingPolarization.sumSq u = K6CrossPairingPositivity.sumSq u
  | [] => rfl
  | x :: xs => congrArg (x * x + ·) (sumSq_eq_aux xs)
private theorem sumSq_eq : K6DualSosCrossPairingPolarization.sumSq = K6CrossPairingPositivity.sumSq := funext sumSq_eq_aux

private theorem sumAbs_eq_aux : ∀ (u : List Int), K6DualSosCrossPairingPolarization.sumAbs u = K6CrossPairingPositivity.sumAbs u
  | [] => rfl
  | x :: xs => congrArg (K6CrossPairingPositivity.absInt x + ·) (sumAbs_eq_aux xs)
private theorem sumAbs_eq : K6DualSosCrossPairingPolarization.sumAbs = K6CrossPairingPositivity.sumAbs := funext sumAbs_eq_aux

private theorem vecAdd_eq_aux : ∀ (u v : List Int), K6DualSosCrossPairingPolarization.vecAdd u v = K6CrossPairingPositivity.vecAdd u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x + y) :: ·) (vecAdd_eq_aux xs ys)
private theorem vecAdd_eq : K6DualSosCrossPairingPolarization.vecAdd = K6CrossPairingPositivity.vecAdd := funext fun u => funext fun v => vecAdd_eq_aux u v

private theorem vecSub_eq_aux : ∀ (u v : List Int), K6DualSosCrossPairingPolarization.vecSub u v = K6CrossPairingPositivity.vecSub u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x - y) :: ·) (vecSub_eq_aux xs ys)
private theorem vecSub_eq : K6DualSosCrossPairingPolarization.vecSub = K6CrossPairingPositivity.vecSub := funext fun u => funext fun v => vecSub_eq_aux u v

private theorem zeroVec_eq_aux : ∀ (n : Nat), K6DualSosCrossPairingPolarization.zeroVec n = K6CrossPairingPositivity.zeroVec n
  | 0 => rfl
  | n + 1 => congrArg (0 :: ·) (zeroVec_eq_aux n)
private theorem zeroVec_eq : K6DualSosCrossPairingPolarization.zeroVec = K6CrossPairingPositivity.zeroVec := funext zeroVec_eq_aux

private theorem matAdd_eq_aux : ∀ (A B : List (List Int)), K6DualSosCrossPairingPolarization.matAdd A B = K6CrossPairingPositivity.matAdd A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [K6DualSosCrossPairingPolarization.matAdd, K6CrossPairingPositivity.matAdd]
    rw [vecAdd_eq, matAdd_eq_aux rs1 rs2]
private theorem matAdd_eq : K6DualSosCrossPairingPolarization.matAdd = K6CrossPairingPositivity.matAdd := funext fun A => funext fun B => matAdd_eq_aux A B

private theorem matSub_eq_aux : ∀ (A B : List (List Int)), K6DualSosCrossPairingPolarization.matSub A B = K6CrossPairingPositivity.matSub A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [K6DualSosCrossPairingPolarization.matSub, K6CrossPairingPositivity.matSub]
    rw [vecSub_eq, matSub_eq_aux rs1 rs2]
private theorem matSub_eq : K6DualSosCrossPairingPolarization.matSub = K6CrossPairingPositivity.matSub := funext fun A => funext fun B => matSub_eq_aux A B

private theorem gramRows_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6DualSosCrossPairingPolarization.gramRows n M = K6CrossPairingPositivity.gramRows n M
  | [] => by dsimp [K6DualSosCrossPairingPolarization.gramRows, K6CrossPairingPositivity.gramRows, K6DualSosCrossPairingPolarization.zeroMat, K6CrossPairingPositivity.zeroMat]; simp only [zeroVec_eq]
  | r :: rs => by dsimp [K6DualSosCrossPairingPolarization.gramRows, K6CrossPairingPositivity.gramRows]; rw [matAdd_eq, gramRows_eq_aux n rs]; try rfl
private theorem gramRows_eq : K6DualSosCrossPairingPolarization.gramRows = K6CrossPairingPositivity.gramRows := funext fun n => funext fun M => gramRows_eq_aux n M

private theorem matTrans_eq_aux : ∀ (k : Nat) (M : List (List Int)), K6DualSosCrossPairingPolarization.matTrans k M = K6CrossPairingPositivity.matTrans k M
  | 0, _ => rfl
  | k + 1, M => congrArg ((M.map (fun (r : List Int) => r.headD 0)) :: ·) (matTrans_eq_aux k (M.map List.tail))
private theorem matTrans_eq : K6DualSosCrossPairingPolarization.matTrans = K6CrossPairingPositivity.matTrans := funext fun k => funext fun M => matTrans_eq_aux k M

private theorem subAt_eq_aux : ∀ (k : Nat) (c : Int) (xs : List Int), K6DualSosCrossPairingPolarization.subAt k c xs = K6CrossPairingPositivity.subAt k c xs
  | 0, _, [] => rfl
  | _ + 1, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | k + 1, c, x :: xs => congrArg (x :: ·) (subAt_eq_aux k c xs)
private theorem subAt_eq : K6DualSosCrossPairingPolarization.subAt = K6CrossPairingPositivity.subAt := funext fun k => funext fun c => funext fun xs => subAt_eq_aux k c xs

private theorem subDiag_eq_aux : ∀ (k : Nat) (bs : List Int) (rows : List (List Int)), K6DualSosCrossPairingPolarization.subDiag k bs rows = K6CrossPairingPositivity.subDiag k bs rows
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | k, b :: bs, r :: rows => by
    dsimp [K6DualSosCrossPairingPolarization.subDiag, K6CrossPairingPositivity.subDiag]
    rw [subAt_eq, subDiag_eq_aux (k + 1) bs rows]; try rfl
private theorem subDiag_eq : K6DualSosCrossPairingPolarization.subDiag = K6CrossPairingPositivity.subDiag := funext fun k => funext fun bs => funext fun rows => subDiag_eq_aux k bs rows

private theorem allMinLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6DualSosCrossPairingPolarization.allMinLen n M = K6CrossPairingPositivity.allMinLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (n ≤ r.length) && ·) (allMinLen_eq_aux n rs)
private theorem allMinLen_eq : K6DualSosCrossPairingPolarization.allMinLen = K6CrossPairingPositivity.allMinLen := funext fun n => funext fun M => allMinLen_eq_aux n M

private theorem allExactLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), K6DualSosCrossPairingPolarization.allExactLen n M = K6CrossPairingPositivity.allExactLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (r.length == n) && ·) (allExactLen_eq_aux n rs)
private theorem allExactLen_eq : K6DualSosCrossPairingPolarization.allExactLen = K6CrossPairingPositivity.allExactLen := funext fun n => funext fun M => allExactLen_eq_aux n M

private theorem isBorderSymmDiagDomAux_eq_aux : ∀ (fuel : Nat) (M : List (List Int)), K6DualSosCrossPairingPolarization.isBorderSymmDiagDomAux fuel M = K6CrossPairingPositivity.isBorderSymmDiagDomAux fuel M
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [] :: _ => rfl
  | fuel + 1, (d :: b) :: rest => by
    dsimp [K6DualSosCrossPairingPolarization.isBorderSymmDiagDomAux, K6CrossPairingPositivity.isBorderSymmDiagDomAux]
    rw [sumAbs_eq, allMinLen_eq, subDiag_eq, isBorderSymmDiagDomAux_eq_aux fuel _]
private theorem isBorderSymmDiagDomAux_eq : K6DualSosCrossPairingPolarization.isBorderSymmDiagDomAux = K6CrossPairingPositivity.isBorderSymmDiagDomAux := funext fun f => funext fun M => isBorderSymmDiagDomAux_eq_aux f M

private theorem matVec_eq : K6DualSosCrossPairingPolarization.matVec = K6CrossPairingPositivity.matVec := by
  funext M v; dsimp [K6DualSosCrossPairingPolarization.matVec, K6CrossPairingPositivity.matVec]; simp only [dot_eq]
private theorem quadForm_eq : K6DualSosCrossPairingPolarization.quadForm = K6CrossPairingPositivity.quadForm := by
  funext M v; dsimp [K6DualSosCrossPairingPolarization.quadForm, K6CrossPairingPositivity.quadForm]; simp only [dot_eq, matVec_eq]
private theorem matMul_eq : K6DualSosCrossPairingPolarization.matMul = K6CrossPairingPositivity.matMul := by
  funext n X Y; dsimp [K6DualSosCrossPairingPolarization.matMul, K6CrossPairingPositivity.matMul]; simp only [matVec_eq, matTrans_eq]
private theorem inForwardCone_eq : K6DualSosCrossPairingPolarization.inForwardCone = K6CrossPairingPositivity.inForwardCone := by
  funext n ell M v; dsimp [K6DualSosCrossPairingPolarization.inForwardCone, K6CrossPairingPositivity.inForwardCone]; simp only [quadForm_eq, dot_eq]
private theorem checkSosDiagDom_eq : K6DualSosCrossPairingPolarization.checkSosDiagDom = K6CrossPairingPositivity.checkSosDiagDom := by
  funext n K X R; dsimp [K6DualSosCrossPairingPolarization.checkSosDiagDom, K6CrossPairingPositivity.checkSosDiagDom]
  simp only [allExactLen_eq, matSub_eq, gramRows_eq, isBorderSymmDiagDomAux_eq]; try rfl
private theorem sLemmaMat_eq : K6DualSosCrossPairingPolarization.sLemmaMat = K6CrossPairingPositivity.sLemmaMat := by
  funext n p q M A; dsimp [K6DualSosCrossPairingPolarization.sLemmaMat, K6CrossPairingPositivity.sLemmaMat]; simp only [matSub_eq, matMul_eq, matTrans_eq]; try rfl
private theorem checkDualCholeskyWitness_eq : K6DualSosCrossPairingPolarization.checkDualCholeskyWitness = K6CrossPairingPositivity.checkDualCholeskyWitness := by
  funext n L ell f pC qC D y; dsimp [K6DualSosCrossPairingPolarization.checkDualCholeskyWitness, K6CrossPairingPositivity.checkDualCholeskyWitness]
  simp only [matVec_eq, vecSub_eq, sumSq_eq]; try rfl
private theorem checkNappeCholeskyWitness_eq : K6DualSosCrossPairingPolarization.checkNappeCholeskyWitness = K6CrossPairingPositivity.checkNappeCholeskyWitness := by
  funext n L A ell pG qG D y; dsimp [K6DualSosCrossPairingPolarization.checkNappeCholeskyWitness, K6CrossPairingPositivity.checkNappeCholeskyWitness]
  simp only [matVec_eq, vecSub_eq, matTrans_eq, sumSq_eq]; try rfl
private theorem allPosVec_eq_aux : ∀ (v : List Int), K6DualSosCrossPairingPolarization.allPosVec v = K6CrossPairingPositivity.allPosVec v
  | [] => rfl
  | x :: xs => congrArg (decide (0 < x) && ·) (allPosVec_eq_aux xs)
private theorem allPosVec_eq : K6DualSosCrossPairingPolarization.allPosVec = K6CrossPairingPositivity.allPosVec := funext allPosVec_eq_aux

theorem K6DualSosCrossPairingPolarizationProved.theoremProved :
    K6DualSosCrossPairingPolarization.Statement := by
  dsimp [K6DualSosCrossPairingPolarization.Statement]
  simp only [dot_eq, sumSq_eq, vecAdd_eq, vecSub_eq, matAdd_eq, matSub_eq, gramRows_eq, matTrans_eq, allExactLen_eq, matVec_eq, quadForm_eq, matMul_eq, inForwardCone_eq, checkSosDiagDom_eq, sLemmaMat_eq, checkDualCholeskyWitness_eq, checkNappeCholeskyWitness_eq, allPosVec_eq]
  exact ⟨K6CrossPairingPositivity.cauchy_schwarz_int_vec,
         K6CrossPairingPositivity.dual_functional_pos_of_cholesky_witness,
         K6CrossPairingPositivity.lorentzian_cone_step_cs_universal,
         K6CrossPairingPositivity.bilinear_pos_of_dual_sos_polarization⟩
