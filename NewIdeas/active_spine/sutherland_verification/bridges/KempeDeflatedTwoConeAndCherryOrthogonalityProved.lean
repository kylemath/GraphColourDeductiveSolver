import KempeDeflatedTwoConeAndCherryOrthogonality
import K6SubUnitaryCrossAndR130Tait

set_option linter.unusedSimpArgs false

private theorem dot_eq_aux : ∀ (u v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.dot u v = K6SubUnitaryCrossAndR130Tait.dot u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg (x * y + ·) (dot_eq_aux xs ys)
private theorem dot_eq : KempeDeflatedTwoConeAndCherryOrthogonality.dot = K6SubUnitaryCrossAndR130Tait.dot := funext fun u => funext fun v => dot_eq_aux u v

private theorem sumSq_eq_aux : ∀ (u : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.sumSq u = K6SubUnitaryCrossAndR130Tait.sumSq u
  | [] => rfl
  | x :: xs => congrArg (x * x + ·) (sumSq_eq_aux xs)
private theorem sumSq_eq : KempeDeflatedTwoConeAndCherryOrthogonality.sumSq = K6SubUnitaryCrossAndR130Tait.sumSq := funext sumSq_eq_aux

private theorem sumAbs_eq_aux : ∀ (u : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.sumAbs u = K6SubUnitaryCrossAndR130Tait.sumAbs u
  | [] => rfl
  | x :: xs => congrArg (K6SubUnitaryCrossAndR130Tait.absInt x + ·) (sumAbs_eq_aux xs)
private theorem sumAbs_eq : KempeDeflatedTwoConeAndCherryOrthogonality.sumAbs = K6SubUnitaryCrossAndR130Tait.sumAbs := funext sumAbs_eq_aux

private theorem vecAdd_eq_aux : ∀ (u v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.vecAdd u v = K6SubUnitaryCrossAndR130Tait.vecAdd u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x + y) :: ·) (vecAdd_eq_aux xs ys)
private theorem vecAdd_eq : KempeDeflatedTwoConeAndCherryOrthogonality.vecAdd = K6SubUnitaryCrossAndR130Tait.vecAdd := funext fun u => funext fun v => vecAdd_eq_aux u v

private theorem vecSub_eq_aux : ∀ (u v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.vecSub u v = K6SubUnitaryCrossAndR130Tait.vecSub u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x - y) :: ·) (vecSub_eq_aux xs ys)
private theorem vecSub_eq : KempeDeflatedTwoConeAndCherryOrthogonality.vecSub = K6SubUnitaryCrossAndR130Tait.vecSub := funext fun u => funext fun v => vecSub_eq_aux u v

private theorem zeroVec_eq_aux : ∀ (n : Nat), KempeDeflatedTwoConeAndCherryOrthogonality.zeroVec n = K6SubUnitaryCrossAndR130Tait.zeroVec n
  | 0 => rfl
  | n + 1 => congrArg (0 :: ·) (zeroVec_eq_aux n)
private theorem zeroVec_eq : KempeDeflatedTwoConeAndCherryOrthogonality.zeroVec = K6SubUnitaryCrossAndR130Tait.zeroVec := funext zeroVec_eq_aux

private theorem matAdd_eq_aux : ∀ (A B : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.matAdd A B = K6SubUnitaryCrossAndR130Tait.matAdd A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.matAdd, K6SubUnitaryCrossAndR130Tait.matAdd]
    rw [vecAdd_eq, matAdd_eq_aux rs1 rs2]
private theorem matAdd_eq : KempeDeflatedTwoConeAndCherryOrthogonality.matAdd = K6SubUnitaryCrossAndR130Tait.matAdd := funext fun A => funext fun B => matAdd_eq_aux A B

private theorem matSub_eq_aux : ∀ (A B : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.matSub A B = K6SubUnitaryCrossAndR130Tait.matSub A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r1 :: rs1, r2 :: rs2 => by
    dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.matSub, K6SubUnitaryCrossAndR130Tait.matSub]
    rw [vecSub_eq, matSub_eq_aux rs1 rs2]
private theorem matSub_eq : KempeDeflatedTwoConeAndCherryOrthogonality.matSub = K6SubUnitaryCrossAndR130Tait.matSub := funext fun A => funext fun B => matSub_eq_aux A B

private theorem gramRows_eq_aux (n : Nat) : ∀ (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.gramRows n M = K6SubUnitaryCrossAndR130Tait.gramRows n M
  | [] => by dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.gramRows, K6SubUnitaryCrossAndR130Tait.gramRows, KempeDeflatedTwoConeAndCherryOrthogonality.zeroMat, K6SubUnitaryCrossAndR130Tait.zeroMat]; simp only [zeroVec_eq]
  | r :: rs => by dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.gramRows, K6SubUnitaryCrossAndR130Tait.gramRows]; rw [matAdd_eq, gramRows_eq_aux n rs]; try rfl
private theorem gramRows_eq : KempeDeflatedTwoConeAndCherryOrthogonality.gramRows = K6SubUnitaryCrossAndR130Tait.gramRows := funext fun n => funext fun M => gramRows_eq_aux n M

private theorem matTrans_eq_aux : ∀ (k : Nat) (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.matTrans k M = K6SubUnitaryCrossAndR130Tait.matTrans k M
  | 0, _ => rfl
  | k + 1, M => congrArg ((M.map (fun (r : List Int) => r.headD 0)) :: ·) (matTrans_eq_aux k (M.map List.tail))
private theorem matTrans_eq : KempeDeflatedTwoConeAndCherryOrthogonality.matTrans = K6SubUnitaryCrossAndR130Tait.matTrans := funext fun k => funext fun M => matTrans_eq_aux k M

private theorem subAt_eq_aux : ∀ (k : Nat) (c : Int) (xs : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.subAt k c xs = K6SubUnitaryCrossAndR130Tait.subAt k c xs
  | 0, _, [] => rfl
  | _ + 1, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | k + 1, c, x :: xs => congrArg (x :: ·) (subAt_eq_aux k c xs)
private theorem subAt_eq : KempeDeflatedTwoConeAndCherryOrthogonality.subAt = K6SubUnitaryCrossAndR130Tait.subAt := funext fun k => funext fun c => funext fun xs => subAt_eq_aux k c xs

private theorem subDiag_eq_aux : ∀ (k : Nat) (bs : List Int) (rows : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.subDiag k bs rows = K6SubUnitaryCrossAndR130Tait.subDiag k bs rows
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | k, b :: bs, r :: rows => by
    dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.subDiag, K6SubUnitaryCrossAndR130Tait.subDiag]
    rw [subAt_eq, subDiag_eq_aux (k + 1) bs rows]; try rfl
private theorem subDiag_eq : KempeDeflatedTwoConeAndCherryOrthogonality.subDiag = K6SubUnitaryCrossAndR130Tait.subDiag := funext fun k => funext fun bs => funext fun rows => subDiag_eq_aux k bs rows

private theorem allMinLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.allMinLen n M = K6SubUnitaryCrossAndR130Tait.allMinLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (n ≤ r.length) && ·) (allMinLen_eq_aux n rs)
private theorem allMinLen_eq : KempeDeflatedTwoConeAndCherryOrthogonality.allMinLen = K6SubUnitaryCrossAndR130Tait.allMinLen := funext fun n => funext fun M => allMinLen_eq_aux n M

private theorem allExactLen_eq_aux (n : Nat) : ∀ (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.allExactLen n M = K6SubUnitaryCrossAndR130Tait.allExactLen n M
  | [] => rfl
  | r :: rs => congrArg (decide (r.length == n) && ·) (allExactLen_eq_aux n rs)
private theorem allExactLen_eq : KempeDeflatedTwoConeAndCherryOrthogonality.allExactLen = K6SubUnitaryCrossAndR130Tait.allExactLen := funext fun n => funext fun M => allExactLen_eq_aux n M

private theorem isBorderSymmDiagDomAux_eq_aux : ∀ (fuel : Nat) (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.isBorderSymmDiagDomAux fuel M = K6SubUnitaryCrossAndR130Tait.isBorderSymmDiagDomAux fuel M
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [] :: _ => rfl
  | fuel + 1, (d :: b) :: rest => by
    dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.isBorderSymmDiagDomAux, K6SubUnitaryCrossAndR130Tait.isBorderSymmDiagDomAux]
    rw [sumAbs_eq, allMinLen_eq, subDiag_eq, isBorderSymmDiagDomAux_eq_aux fuel _]
private theorem isBorderSymmDiagDomAux_eq : KempeDeflatedTwoConeAndCherryOrthogonality.isBorderSymmDiagDomAux = K6SubUnitaryCrossAndR130Tait.isBorderSymmDiagDomAux := funext fun f => funext fun M => isBorderSymmDiagDomAux_eq_aux f M

private theorem matVec_eq : KempeDeflatedTwoConeAndCherryOrthogonality.matVec = K6SubUnitaryCrossAndR130Tait.matVec := by
  funext M v; dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.matVec, K6SubUnitaryCrossAndR130Tait.matVec]; simp only [dot_eq]
private theorem quadForm_eq : KempeDeflatedTwoConeAndCherryOrthogonality.quadForm = K6SubUnitaryCrossAndR130Tait.quadForm := by
  funext M v; dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.quadForm, K6SubUnitaryCrossAndR130Tait.quadForm]; simp only [dot_eq, matVec_eq]
private theorem matMul_eq : KempeDeflatedTwoConeAndCherryOrthogonality.matMul = K6SubUnitaryCrossAndR130Tait.matMul := by
  funext n X Y; dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.matMul, K6SubUnitaryCrossAndR130Tait.matMul]; simp only [matVec_eq, matTrans_eq]
private theorem inForwardCone_eq : KempeDeflatedTwoConeAndCherryOrthogonality.inForwardCone = K6SubUnitaryCrossAndR130Tait.inForwardCone := by
  funext n ell M v; dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.inForwardCone, K6SubUnitaryCrossAndR130Tait.inForwardCone]; simp only [quadForm_eq, dot_eq]
private theorem checkSosDiagDom_eq : KempeDeflatedTwoConeAndCherryOrthogonality.checkSosDiagDom = K6SubUnitaryCrossAndR130Tait.checkSosDiagDom := by
  funext n K X R; dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.checkSosDiagDom, K6SubUnitaryCrossAndR130Tait.checkSosDiagDom]
  simp only [allExactLen_eq, matSub_eq, gramRows_eq, isBorderSymmDiagDomAux_eq]; try rfl
private theorem allPosVec_eq_aux : ∀ (v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.allPosVec v = K6SubUnitaryCrossAndR130Tait.allPosVec v
  | [] => rfl
  | x :: xs => congrArg (decide (0 < x) && ·) (allPosVec_eq_aux xs)
private theorem allPosVec_eq : KempeDeflatedTwoConeAndCherryOrthogonality.allPosVec = K6SubUnitaryCrossAndR130Tait.allPosVec := funext allPosVec_eq_aux
private theorem allNonnegVec_eq_aux : ∀ (v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.allNonnegVec v = K6SubUnitaryCrossAndR130Tait.allNonnegVec v
  | [] => rfl
  | x :: xs => congrArg (decide (0 ≤ x) && ·) (allNonnegVec_eq_aux xs)
private theorem allNonnegVec_eq : KempeDeflatedTwoConeAndCherryOrthogonality.allNonnegVec = K6SubUnitaryCrossAndR130Tait.allNonnegVec := funext allNonnegVec_eq_aux
private theorem anyPosVec_eq_aux : ∀ (v : List Int), KempeDeflatedTwoConeAndCherryOrthogonality.anyPosVec v = K6SubUnitaryCrossAndR130Tait.anyPosVec v
  | [] => rfl
  | x :: xs => congrArg (decide (0 < x) || ·) (anyPosVec_eq_aux xs)
private theorem anyPosVec_eq : KempeDeflatedTwoConeAndCherryOrthogonality.anyPosVec = K6SubUnitaryCrossAndR130Tait.anyPosVec := funext anyPosVec_eq_aux
private theorem allNonnegMat_eq_aux : ∀ (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.allNonnegMat M = K6SubUnitaryCrossAndR130Tait.allNonnegMat M
  | [] => rfl
  | r :: rs => by dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.allNonnegMat, K6SubUnitaryCrossAndR130Tait.allNonnegMat]; rw [allNonnegVec_eq, allNonnegMat_eq_aux rs]
private theorem allNonnegMat_eq : KempeDeflatedTwoConeAndCherryOrthogonality.allNonnegMat = K6SubUnitaryCrossAndR130Tait.allNonnegMat := funext allNonnegMat_eq_aux
private theorem anyPosMat_eq_aux : ∀ (M : List (List Int)), KempeDeflatedTwoConeAndCherryOrthogonality.anyPosMat M = K6SubUnitaryCrossAndR130Tait.anyPosMat M
  | [] => rfl
  | r :: rs => by dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.anyPosMat, K6SubUnitaryCrossAndR130Tait.anyPosMat]; rw [anyPosVec_eq, anyPosMat_eq_aux rs]
private theorem anyPosMat_eq : KempeDeflatedTwoConeAndCherryOrthogonality.anyPosMat = K6SubUnitaryCrossAndR130Tait.anyPosMat := funext anyPosMat_eq_aux

theorem KempeDeflatedTwoConeAndCherryOrthogonalityProved.theoremProved :
    KempeDeflatedTwoConeAndCherryOrthogonality.Statement := by
  dsimp [KempeDeflatedTwoConeAndCherryOrthogonality.Statement]
  simp only [dot_eq, sumSq_eq, vecAdd_eq, vecSub_eq, matAdd_eq, matSub_eq, gramRows_eq, matTrans_eq, allExactLen_eq, matVec_eq, quadForm_eq, matMul_eq, inForwardCone_eq, checkSosDiagDom_eq, allPosVec_eq, allNonnegMat_eq, anyPosMat_eq]
  exact ⟨K6SubUnitaryCrossAndR130Tait.bilinear_pos_of_two_cone_tensor_dual_polarization,
         K6SubUnitaryCrossAndR130Tait.kempe_deflated_two_cone_bilinear_pos_universal,
         K6SubUnitaryCrossAndR130Tait.r130_strict_i6c_hex01_perron_cherry_orthogonality_and_closed_cone_nogo.2.2.2.2.2⟩
