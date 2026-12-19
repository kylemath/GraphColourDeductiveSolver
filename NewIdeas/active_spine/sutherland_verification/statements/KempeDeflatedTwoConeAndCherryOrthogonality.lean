namespace KempeDeflatedTwoConeAndCherryOrthogonality

abbrev Vec := List Int
abbrev Mat := List (List Int)
def absInt (x : Int) : Int := if 0 ≤ x then x else -x
def dot : Vec → Vec → Int | [], _ => 0 | _, [] => 0 | x :: xs, y :: ys => x * y + dot xs ys
def sumSq : Vec → Int | [] => 0 | x :: xs => x * x + sumSq xs
def sumAbs : Vec → Int | [] => 0 | x :: xs => absInt x + sumAbs xs
def dotAbsSq : Vec → Vec → Int | [], _ => 0 | _, [] => 0 | b :: bs, y :: ys => absInt b * (y * y) + dotAbsSq bs ys
def vecAdd : Vec → Vec → Vec | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
def vecSub : Vec → Vec → Vec | [], ys => ys.map (fun y => -y) | xs, [] => xs | x :: xs, y :: ys => (x - y) :: vecSub xs ys
def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)
def outer (u v : Vec) : Mat := u.map (fun ui => v.map (fun vj => ui * vj))
def zeroVec : Nat → Vec | 0 => [] | n + 1 => 0 :: zeroVec n
def zeroMat (r c : Nat) : Mat := (zeroVec r).map (fun _ => zeroVec c)
def matAdd : Mat → Mat → Mat | [], B => B | A, [] => A | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2
def matSub : Mat → Mat → Mat | [], B => B.map (fun r => r.map (fun x => -x)) | A, [] => A | r1 :: rs1, r2 :: rs2 => vecSub r1 r2 :: matSub rs1 rs2
def matScale (c : Int) (M : Mat) : Mat := M.map (vecScale c)
def matTrans : Nat → Mat → Mat | 0, _ => [] | k + 1, M => (M.map (fun r => r.headD 0)) :: matTrans k (M.map List.tail)
def matMul (c : Nat) (X Y : Mat) : Mat := X.map (fun row => matVec (matTrans c Y) row)
def subAt : Nat → Int → Vec → Vec | _, _, [] => [] | 0, c, x :: xs => (x - c) :: xs | k + 1, c, x :: xs => x :: subAt k c xs
def subDiag : Nat → Vec → Mat → Mat | _, [], M => M | _, _, [] => [] | k, b :: bs, r :: rows => subAt k (absInt b) r :: subDiag (k + 1) bs rows
def allMinLen (n : Nat) : Mat → Bool | [] => true | r :: rs => decide (n ≤ r.length) && allMinLen n rs
def allExactLen (n : Nat) : Mat → Bool | [] => true | r :: rs => decide (r.length == n) && allExactLen n rs
def allPosVec : Vec → Bool | [] => true | x :: xs => decide (0 < x) && allPosVec xs
def allNonnegVec : Vec → Bool | [] => true | x :: xs => decide (0 ≤ x) && allNonnegVec xs
def anyPosVec : Vec → Bool | [] => false | x :: xs => decide (0 < x) || anyPosVec xs
def allNonnegMat : Mat → Bool | [] => true | r :: rs => allNonnegVec r && allNonnegMat rs
def anyPosMat : Mat → Bool | [] => false | r :: rs => anyPosVec r || anyPosMat rs
def gramRows (n : Nat) : Mat → Mat | [] => zeroMat n n | r :: rs => matAdd (outer r r) (gramRows n rs)
def isBorderSymmDiagDomAux : Nat → Mat → Bool
  | 0, [] => true | 0, _ :: _ => false | _ + 1, [] => true | _ + 1, [] :: _ => false
  | fuel + 1, (d :: b) :: rest =>
      let col0 := rest.map (fun r => r.headD 0)
      let sub := rest.map List.tail
      (b == col0) && decide (sumAbs b < d) && decide (b.length == rest.length) &&
      allMinLen (b.length + 1) rest && isBorderSymmDiagDomAux fuel (subDiag 0 b sub)
def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) && decide (X.length == n) && allExactLen n X && allExactLen n R &&
  isBorderSymmDiagDomAux (matSub (matScale (K * K) X) (gramRows n R)).length
    (matSub (matScale (K * K) X) (gramRows n R))

def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v

def Statement : Prop :=
  (∀ (n m : Nat) (ell0 ell1 : Vec)
     (Q0 M0 Q1 M1 H F W E0 E1 Dp0 Dm0 R_Dp0 R_Dm0 Dp1 Dm1 R_Dp1 R_Dm1 : Mat)
     (qM dGam pGam0 pGam1 Kp0 Km0 Kp1 Km1 : Int) (v1 v2 : Vec),
    M0 = matSub (outer ell0 ell0) Q0 → M1 = matSub (outer ell1 ell1) Q1 →
    matScale qM H = matAdd (matScale dGam (matMul n (matTrans n F) (matMul n W F)))
        (matAdd (matAdd (matScale pGam0 (outer ell0 ell0)) E0) (matAdd (matScale pGam1 (outer ell1 ell1)) E1)) →
    Dp0 = matAdd (matScale pGam0 Q0) E0 → Dm0 = matSub (matScale pGam0 Q0) E0 →
    Dp1 = matAdd (matScale pGam1 Q1) E1 → Dm1 = matSub (matScale pGam1 Q1) E1 →
    ell0.length = n → Q0.length = n → allExactLen n Q0 = true →
    ell1.length = n → Q1.length = n → allExactLen n Q1 = true →
    E0.length = n → allExactLen n E0 = true → matTrans n E0 = E0 →
    E1.length = n → allExactLen n E1 = true → matTrans n E1 = E1 →
    F.length = m → allExactLen n F = true →
    W.length = m → allExactLen m W = true →
    allNonnegMat W = true → anyPosMat W = true →
    0 < qM → 0 < dGam → 0 < pGam0 → 0 < pGam1 →
    checkSosDiagDom n Kp0 Dp0 R_Dp0 = true → checkSosDiagDom n Km0 Dm0 R_Dm0 = true →
    checkSosDiagDom n Kp1 Dp1 R_Dp1 = true → checkSosDiagDom n Km1 Dm1 R_Dm1 = true →
    inForwardCone n ell0 M0 v1 → inForwardCone n ell1 M1 v1 →
    inForwardCone n ell0 M0 v2 → inForwardCone n ell1 M1 v2 →
    allPosVec (matVec F v1) = true → allPosVec (matVec F v2) = true →
    0 < dot v1 (matVec H v2)) ∧
  (∀ (n k : Nat) (ell0 ell1 zK0 zK1 : Vec) (M0 M1 G MK0 MK1 Hk : Mat)
     (denK0 pt0_0 pt1_0 denK1 pt0_1 pt1_1 : Int) (x1 x2 : Vec),
    G.length = k → allExactLen n G = true →
    Hk.length = k → allExactLen k Hk = true →
    0 < denK0 → 0 ≤ pt0_0 → 0 ≤ pt1_0 →
    0 < denK1 → 0 ≤ pt0_1 → 0 ≤ pt1_1 →
    (∀ x : Vec, inForwardCone n ell0 M0 x → inForwardCone n ell1 M1 x →
      pt0_0 * quadForm M0 x + pt1_0 * quadForm M1 x ≤ denK0 * quadForm MK0 (matVec G x) ∧ 0 < dot zK0 (matVec G x)) →
    (∀ x : Vec, inForwardCone n ell0 M0 x → inForwardCone n ell1 M1 x →
      pt0_1 * quadForm M0 x + pt1_1 * quadForm M1 x ≤ denK1 * quadForm MK1 (matVec G x) ∧ 0 < dot zK1 (matVec G x)) →
    (∀ y1 y2 : Vec,
      inForwardCone k zK0 MK0 y1 → inForwardCone k zK1 MK1 y1 →
      inForwardCone k zK0 MK0 y2 → inForwardCone k zK1 MK1 y2 → 0 < dot y1 (matVec Hk y2)) →
    inForwardCone n ell0 M0 x1 → inForwardCone n ell1 M1 x1 →
    inForwardCone n ell0 M0 x2 → inForwardCone n ell1 M1 x2 →
    0 < dot x1 (matVec (matMul n (matTrans n G) (matMul n Hk G)) x2)) ∧
  (∀ (H : Mat) (InClosedCone : Vec → Prop) (sCherry vInf : Vec),
    InClosedCone sCherry → InClosedCone vInf → dot sCherry (matVec H vInf) = 0 →
    ¬ (∀ x1 x2 : Vec, InClosedCone x1 → InClosedCone x2 → 0 < dot x1 (matVec H x2)))

end KempeDeflatedTwoConeAndCherryOrthogonality
