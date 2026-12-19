import BarNatanLieSkeinAndBernsteinControls
import BarNatanSlNBernstein

private theorem popcountNat_eq_aux : ∀ fuel m,
    BarNatanLieSkeinAndBernsteinControls.popcountNat fuel m = BarNatanSlNBernstein.popcountNat fuel m
  | 0, _ => rfl
  | fuel + 1, m => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.popcountNat, BarNatanSlNBernstein.popcountNat]
    split
    · rfl
    · exact congrArg ((m % 2) + ·) (popcountNat_eq_aux fuel (m >>> 1))

private theorem popcountNat_eq :
    BarNatanLieSkeinAndBernsteinControls.popcountNat = BarNatanSlNBernstein.popcountNat :=
  funext fun f => funext fun m => popcountNat_eq_aux f m

private theorem dropRev_eq : ∀ xs,
    BarNatanLieSkeinAndBernsteinControls.polyTrim.dropRev xs = BarNatanSlNBernstein.polyTrim.dropRev xs
  | [] => rfl
  | x :: xs => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.polyTrim.dropRev, BarNatanSlNBernstein.polyTrim.dropRev]
    split
    · exact dropRev_eq xs
    · rfl

private theorem polyTrim_eq :
    BarNatanLieSkeinAndBernsteinControls.polyTrim = BarNatanSlNBernstein.polyTrim :=
  funext fun p => dropRev_eq p.reverse

private theorem polyIsZero_eq :
    BarNatanLieSkeinAndBernsteinControls.polyIsZero = BarNatanSlNBernstein.polyIsZero := by
  funext p
  dsimp [BarNatanLieSkeinAndBernsteinControls.polyIsZero, BarNatanSlNBernstein.polyIsZero]
  rw [polyTrim_eq]

private theorem polyAddRaw_eq_aux : ∀ a b,
    BarNatanLieSkeinAndBernsteinControls.polyAddRaw a b = BarNatanSlNBernstein.polyAddRaw a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => congrArg ((x + y) :: ·) (polyAddRaw_eq_aux xs ys)

private theorem polyAddRaw_eq :
    BarNatanLieSkeinAndBernsteinControls.polyAddRaw = BarNatanSlNBernstein.polyAddRaw :=
  funext fun a => funext fun b => polyAddRaw_eq_aux a b

private theorem polyAdd_eq :
    BarNatanLieSkeinAndBernsteinControls.polyAdd = BarNatanSlNBernstein.polyAdd := by
  funext a b
  dsimp [BarNatanLieSkeinAndBernsteinControls.polyAdd, BarNatanSlNBernstein.polyAdd]
  rw [polyTrim_eq, polyAddRaw_eq]

private theorem polySub_eq :
    BarNatanLieSkeinAndBernsteinControls.polySub = BarNatanSlNBernstein.polySub := by
  funext a b
  dsimp [BarNatanLieSkeinAndBernsteinControls.polySub, BarNatanSlNBernstein.polySub]
  rw [polyAdd_eq]; try rfl

private theorem polyMulAux_eq_aux : ∀ a b,
    BarNatanLieSkeinAndBernsteinControls.polyMulAux a b = BarNatanSlNBernstein.polyMulAux a b
  | [], _ => rfl
  | x :: xs, b => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.polyMulAux, BarNatanSlNBernstein.polyMulAux]
    split
    · exact congrArg (0 :: ·) (polyMulAux_eq_aux xs b)
    · rw [polyAddRaw_eq, polyMulAux_eq_aux xs b]

private theorem polyMulRaw_eq :
    BarNatanLieSkeinAndBernsteinControls.polyMulRaw = BarNatanSlNBernstein.polyMulRaw :=
  funext fun a => funext fun b => polyMulAux_eq_aux a b

private theorem polyMul_eq :
    BarNatanLieSkeinAndBernsteinControls.polyMul = BarNatanSlNBernstein.polyMul := by
  funext a b
  dsimp [BarNatanLieSkeinAndBernsteinControls.polyMul, BarNatanSlNBernstein.polyMul]
  rw [polyTrim_eq]; exact congrArg _ (polyMulAux_eq_aux a b)

private theorem polyPow_eq_aux (p : List Int) : ∀ k,
    BarNatanLieSkeinAndBernsteinControls.polyPow p k = BarNatanSlNBernstein.polyPow p k
  | 0 => rfl
  | k + 1 => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.polyPow, BarNatanSlNBernstein.polyPow]
    rw [polyMul_eq, polyPow_eq_aux p k]

private theorem polyPow_eq :
    BarNatanLieSkeinAndBernsteinControls.polyPow = BarNatanSlNBernstein.polyPow :=
  funext fun p => funext fun k => polyPow_eq_aux p k

private theorem polyMonom_go_eq (c : Int) : ∀ k,
    BarNatanLieSkeinAndBernsteinControls.polyMonom.go c k = BarNatanSlNBernstein.polyMonom.go c k
  | 0 => rfl
  | k + 1 => congrArg (0 :: ·) (polyMonom_go_eq c k)

private theorem polyMonom_eq :
    BarNatanLieSkeinAndBernsteinControls.polyMonom = BarNatanSlNBernstein.polyMonom := by
  funext deg c
  dsimp [BarNatanLieSkeinAndBernsteinControls.polyMonom, BarNatanSlNBernstein.polyMonom]
  simp only [polyMonom_go_eq]

private theorem addCoeffAt_eq_aux : ∀ k c p,
    BarNatanLieSkeinAndBernsteinControls.addCoeffAt k c p = BarNatanSlNBernstein.addCoeffAt k c p
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | k + 1, c, [] => congrArg (0 :: ·) (addCoeffAt_eq_aux k c [])
  | k + 1, c, x :: xs => congrArg (x :: ·) (addCoeffAt_eq_aux k c xs)

private theorem addCoeffAt_eq :
    BarNatanLieSkeinAndBernsteinControls.addCoeffAt = BarNatanSlNBernstein.addCoeffAt :=
  funext fun k => funext fun c => funext fun p => addCoeffAt_eq_aux k c p

private theorem polyEvalHomog_go_eq : ∀ p n d,
    BarNatanLieSkeinAndBernsteinControls.polyEvalHomog.go p n d = BarNatanSlNBernstein.polyEvalHomog.go p n d
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: c2 :: cs, n, d => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.polyEvalHomog.go, BarNatanSlNBernstein.polyEvalHomog.go]
    rw [polyEvalHomog_go_eq (c2 :: cs) n d]

private theorem polyEvalHomog_eq :
    BarNatanLieSkeinAndBernsteinControls.polyEvalHomog = BarNatanSlNBernstein.polyEvalHomog := by
  funext p n d
  dsimp [BarNatanLieSkeinAndBernsteinControls.polyEvalHomog, BarNatanSlNBernstein.polyEvalHomog]
  rw [polyTrim_eq, polyEvalHomog_go_eq]

private theorem traceFaceCyclePacked_eq_aux : ∀ fuel t0H t1H tvH mask cur vis,
    BarNatanLieSkeinAndBernsteinControls.traceFaceCyclePacked fuel t0H t1H tvH mask cur vis =
      BarNatanSlNBernstein.traceFaceCyclePacked fuel t0H t1H tvH mask cur vis
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, t0H, t1H, tvH, mask, cur, vis => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.traceFaceCyclePacked,
           BarNatanSlNBernstein.traceFaceCyclePacked]
    have hbit : BarNatanLieSkeinAndBernsteinControls.hasBit = BarNatanSlNBernstein.hasBit := rfl
    have hgb : BarNatanLieSkeinAndBernsteinControls.getByte = BarNatanSlNBernstein.getByte := rfl
    rw [hbit, hgb]
    split
    · rfl
    · exact traceFaceCyclePacked_eq_aux fuel t0H t1H tvH mask _ _

private theorem countFacesPackedAux_eq_aux (nDarts t0H t1H tvH mask : Nat) : ∀ fuel d vis nf,
    BarNatanLieSkeinAndBernsteinControls.countFacesPackedAux nDarts t0H t1H tvH mask fuel d vis nf =
      BarNatanSlNBernstein.countFacesPackedAux nDarts t0H t1H tvH mask fuel d vis nf
  | 0, _, _, _ => rfl
  | fuel + 1, d, vis, nf => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.countFacesPackedAux,
           BarNatanSlNBernstein.countFacesPackedAux]
    have hbit : BarNatanLieSkeinAndBernsteinControls.hasBit = BarNatanSlNBernstein.hasBit := rfl
    rw [hbit]
    split
    · rfl
    · split
      · exact countFacesPackedAux_eq_aux nDarts t0H t1H tvH mask fuel (d + 1) vis nf
      · rw [traceFaceCyclePacked_eq_aux]
        exact countFacesPackedAux_eq_aux nDarts t0H t1H tvH mask fuel (d + 1) _ (nf + 1)

private theorem countFacesPacked_eq :
    BarNatanLieSkeinAndBernsteinControls.countFacesPacked = BarNatanSlNBernstein.countFacesPacked := by
  funext ⟨vCnt, rotH, oppH, t0H, t1H, tvH⟩ mask
  dsimp [BarNatanLieSkeinAndBernsteinControls.countFacesPacked, BarNatanSlNBernstein.countFacesPacked]
  exact countFacesPackedAux_eq_aux _ _ _ _ mask _ 0 0 0

private theorem evalBarNatan_loop_eq (w : Nat × Nat × Nat × Nat × Nat × Nat) (vCnt halfMasks : Nat) :
    ∀ fuel m accW accQ,
      BarNatanLieSkeinAndBernsteinControls.evalBarNatanAndGenus.loop w vCnt halfMasks fuel m accW accQ =
        BarNatanSlNBernstein.evalBarNatanAndGenus.loop w vCnt halfMasks fuel m accW accQ
  | 0, _, accW, accQ => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.evalBarNatanAndGenus.loop,
           BarNatanSlNBernstein.evalBarNatanAndGenus.loop]
    simp only [polyTrim_eq]
  | fuel + 1, m, accW, accQ => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.evalBarNatanAndGenus.loop,
           BarNatanSlNBernstein.evalBarNatanAndGenus.loop]
    split
    · simp only [polyTrim_eq]
    · simp only [countFacesPacked_eq, popcountNat_eq, addCoeffAt_eq]
      exact evalBarNatan_loop_eq w vCnt halfMasks fuel (m + 1) _ _

private theorem evalBarNatanAndGenus_eq :
    BarNatanLieSkeinAndBernsteinControls.evalBarNatanAndGenus = BarNatanSlNBernstein.evalBarNatanAndGenus := by
  funext ⟨vCnt, rotH, oppH, t0H, t1H, tvH⟩
  dsimp [BarNatanLieSkeinAndBernsteinControls.evalBarNatanAndGenus, BarNatanSlNBernstein.evalBarNatanAndGenus]
  exact evalBarNatan_loop_eq _ _ _ _ 0 [] []

private theorem reduceQtoR_pref_eq : ∀ xs acc,
    BarNatanLieSkeinAndBernsteinControls.reduceQtoR.pref xs acc = BarNatanSlNBernstein.reduceQtoR.pref xs acc
  | [], _ => rfl
  | [_], _ => rfl
  | c :: c2 :: cs, acc => congrArg ((acc + c) :: ·) (reduceQtoR_pref_eq (c2 :: cs) (acc + c))

private theorem reduceQtoR_eq :
    BarNatanLieSkeinAndBernsteinControls.reduceQtoR = BarNatanSlNBernstein.reduceQtoR := by
  funext q
  dsimp [BarNatanLieSkeinAndBernsteinControls.reduceQtoR, BarNatanSlNBernstein.reduceQtoR]
  simp only [polyTrim_eq, reduceQtoR_pref_eq]

private theorem bernsteinQuarter_go_eq (d : Nat) : ∀ g xs,
    BarNatanLieSkeinAndBernsteinControls.bernsteinQuarter.go d g xs = BarNatanSlNBernstein.bernsteinQuarter.go d g xs
  | _, [] => rfl
  | g, rg :: rgs => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.bernsteinQuarter.go, BarNatanSlNBernstein.bernsteinQuarter.go]
    simp only [polyAddRaw_eq, polyMulRaw_eq, polyMonom_eq, polyPow_eq]
    exact congrArg (BarNatanSlNBernstein.polyAddRaw _ ·) (bernsteinQuarter_go_eq d (g + 1) rgs)

private theorem bernsteinQuarter_eq :
    BarNatanLieSkeinAndBernsteinControls.bernsteinQuarter = BarNatanSlNBernstein.bernsteinQuarter := by
  funext r
  dsimp [BarNatanLieSkeinAndBernsteinControls.bernsteinQuarter, BarNatanSlNBernstein.bernsteinQuarter]
  simp only [polyTrim_eq, bernsteinQuarter_go_eq]

private theorem reconstruct_sumB_eq (d : Nat) : ∀ k xs,
    BarNatanLieSkeinAndBernsteinControls.reconstructWFromBernstein.sumB d k xs =
      BarNatanSlNBernstein.reconstructWFromBernstein.sumB d k xs
  | _, [] => rfl
  | k, bk :: bks => by
    dsimp [BarNatanLieSkeinAndBernsteinControls.reconstructWFromBernstein.sumB,
           BarNatanSlNBernstein.reconstructWFromBernstein.sumB]
    have hsr : BarNatanLieSkeinAndBernsteinControls.polyScaleRaw = BarNatanSlNBernstein.polyScaleRaw := rfl
    simp only [polyAddRaw_eq, hsr, polyPow_eq]
    exact congrArg (BarNatanSlNBernstein.polyAddRaw _ ·) (reconstruct_sumB_eq d (k + 1) bks)

private theorem reconstructWFromBernstein_eq :
    BarNatanLieSkeinAndBernsteinControls.reconstructWFromBernstein =
      BarNatanSlNBernstein.reconstructWFromBernstein := by
  funext vCnt b
  dsimp [BarNatanLieSkeinAndBernsteinControls.reconstructWFromBernstein,
         BarNatanSlNBernstein.reconstructWFromBernstein]
  simp only [polyTrim_eq, reconstruct_sumB_eq, polyMul_eq, polyMonom_eq]

private theorem checkControlNonzero_eq :
    BarNatanLieSkeinAndBernsteinControls.checkControlNonzero = BarNatanSlNBernstein.checkControlNonzero := by
  funext w
  have hv : BarNatanLieSkeinAndBernsteinControls.checkPackedWebValid = BarNatanSlNBernstein.checkPackedWebValid := rfl
  dsimp [BarNatanLieSkeinAndBernsteinControls.checkControlNonzero, BarNatanSlNBernstein.checkControlNonzero]
  simp only [hv, evalBarNatanAndGenus_eq, reduceQtoR_eq, bernsteinQuarter_eq, polyMul_eq,
             reconstructWFromBernstein_eq, polyEvalHomog_eq, polyIsZero_eq]; try rfl

private theorem checkControlZero_eq :
    BarNatanLieSkeinAndBernsteinControls.checkControlZero = BarNatanSlNBernstein.checkControlZero := by
  funext w
  have hv : BarNatanLieSkeinAndBernsteinControls.checkPackedWebValid = BarNatanSlNBernstein.checkPackedWebValid := rfl
  dsimp [BarNatanLieSkeinAndBernsteinControls.checkControlZero, BarNatanSlNBernstein.checkControlZero]
  simp only [hv, evalBarNatanAndGenus_eq, polyIsZero_eq]; try rfl

private theorem checkAllControls_eq :
    BarNatanLieSkeinAndBernsteinControls.checkAllControls = BarNatanSlNBernstein.checkAllControls := by
  dsimp [BarNatanLieSkeinAndBernsteinControls.checkAllControls, BarNatanSlNBernstein.checkAllControls]
  simp only [checkControlNonzero_eq, checkControlZero_eq]
  rfl

private theorem checkIHXTriple_eq :
    BarNatanLieSkeinAndBernsteinControls.checkIHXTriple = BarNatanSlNBernstein.checkIHXTriple := by
  funext wI wH wX u v
  have hv : BarNatanLieSkeinAndBernsteinControls.checkPackedWebValid = BarNatanSlNBernstein.checkPackedWebValid := rfl
  have hi : BarNatanLieSkeinAndBernsteinControls.idxInRot = BarNatanSlNBernstein.idxInRot := rfl
  have hg : BarNatanLieSkeinAndBernsteinControls.getByte = BarNatanSlNBernstein.getByte := rfl
  have hr : BarNatanLieSkeinAndBernsteinControls.webRotTriple = BarNatanSlNBernstein.webRotTriple := rfl
  dsimp [BarNatanLieSkeinAndBernsteinControls.checkIHXTriple, BarNatanSlNBernstein.checkIHXTriple]
  simp only [hv, hi, hg, hr, evalBarNatanAndGenus_eq, countFacesPacked_eq, polySub_eq]; try rfl

theorem BarNatanLieSkeinAndBernsteinControlsProved.theoremProved :
    BarNatanLieSkeinAndBernsteinControls.Statement := by
  dsimp [BarNatanLieSkeinAndBernsteinControls.Statement]
  rw [checkAllControls_eq, checkIHXTriple_eq]
  exact ⟨BarNatanSlNBernstein.barnatan_bernstein_identity_controls,
         BarNatanSlNBernstein.ihx_jacobi_skein_verified⟩
