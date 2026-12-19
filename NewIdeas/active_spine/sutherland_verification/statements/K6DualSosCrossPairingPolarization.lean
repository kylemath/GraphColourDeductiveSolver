namespace K6DualSosCrossPairingPolarization

abbrev Vec := List Int
abbrev Mat := List (List Int)

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

def dot : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

def sumSq : Vec → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumAbs : Vec → Int
  | [] => 0
  | x :: xs => absInt x + sumAbs xs

def dotAbsSq : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, y :: ys => absInt b * (y * y) + dotAbsSq bs ys

def vecAdd : Vec → Vec → Vec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : Vec → Vec → Vec
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)
def outer (u v : Vec) : Mat := u.map (fun ui => v.map (fun vj => ui * vj))

def zeroVec : Nat → Vec
  | 0 => []
  | n + 1 => 0 :: zeroVec n

def zeroMat (r c : Nat) : Mat := (zeroVec r).map (fun _ => zeroVec c)

def matAdd : Mat → Mat → Mat
  | [], B => B
  | A, [] => A
  | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2

def matSub : Mat → Mat → Mat
  | [], B => B.map (fun r => r.map (fun x => -x))
  | A, [] => A
  | r1 :: rs1, r2 :: rs2 => vecSub r1 r2 :: matSub rs1 rs2

def matScale (c : Int) (M : Mat) : Mat := M.map (vecScale c)

def gramRows (n : Nat) : Mat → Mat
  | [] => zeroMat n n
  | r :: rs => matAdd (outer r r) (gramRows n rs)

def matTrans : Nat → Mat → Mat
  | 0, _ => []
  | k + 1, M => (M.map (fun r => r.headD 0)) :: matTrans k (M.map List.tail)

def matMul (n : Nat) (X Y : Mat) : Mat :=
  X.map (fun row => matVec (matTrans n Y) row)

def subAt : Nat → Int → Vec → Vec
  | _, _, [] => []
  | 0, c, x :: xs => (x - c) :: xs
  | k + 1, c, x :: xs => x :: subAt k c xs

def subDiag : Nat → Vec → Mat → Mat
  | _, [], M => M
  | _, _, [] => []
  | k, b :: bs, r :: rows => subAt k (absInt b) r :: subDiag (k + 1) bs rows

def allMinLen (n : Nat) : Mat → Bool
  | [] => true
  | r :: rs => decide (n ≤ r.length) && allMinLen n rs

def allExactLen (n : Nat) : Mat → Bool
  | [] => true
  | r :: rs => decide (r.length == n) && allExactLen n rs

def isBorderSymmDiagDomAux : Nat → Mat → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | _ + 1, [] :: _ => false
  | fuel + 1, (d :: b) :: rest =>
      let col0 := rest.map (fun r => r.headD 0)
      let sub := rest.map List.tail
      (b == col0) && decide (sumAbs b < d) &&
      decide (b.length == rest.length) &&
      allMinLen (b.length + 1) rest &&
      isBorderSymmDiagDomAux fuel (subDiag 0 b sub)

def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) && decide (X.length == n) &&
  allExactLen n X && allExactLen n R &&
  isBorderSymmDiagDomAux (matSub (matScale (K * K) X) (gramRows n R)).length
    (matSub (matScale (K * K) X) (gramRows n R))

def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v

def checkDualCholeskyWitness (n : Nat) (L : Mat) (ell f : Vec) (pC qC D : Int) (y : Vec) : Bool :=
  decide (0 < pC) && decide (0 < qC) && decide (0 < D) &&
  decide (y.length == n) && decide (f.length == n) &&
  (matVec L y == vecScale D (vecSub (vecScale pC ell) (vecScale qC f))) &&
  decide (sumSq y < (pC * D) * (pC * D))

def sLemmaMat (n : Nat) (pTau qTau : Int) (M A : Mat) : Mat :=
  matSub (matScale qTau (matMul n (matTrans n A) (matMul n M A))) (matScale pTau M)

def checkNappeCholeskyWitness (n : Nat) (L A : Mat) (ell : Vec) (pG qG D : Int) (y : Vec) : Bool :=
  decide (0 < pG) && decide (0 < qG) && decide (0 < D) && decide (y.length == n) &&
  (matVec L y == vecScale D (vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell))) &&
  decide (sumSq y < (pG * D) * (pG * D))

def allPosVec : Vec → Bool
  | [] => true
  | x :: xs => decide (0 < x) && allPosVec xs

def Statement : Prop :=
  (∀ (u v : Vec), u.length = v.length → dot u v * dot u v ≤ sumSq u * sumSq v) ∧
  (∀ (n : Nat) (L Q M : Mat) (ell f y : Vec) (pC qC D : Int) (v : Vec),
    Q = matMul n L (matTrans n L) → M = matSub (outer ell ell) Q →
    ell.length = n → L.length = n → allExactLen n L = true →
    checkDualCholeskyWitness n L ell f pC qC D y = true →
    inForwardCone n ell M v → 0 < dot f v) ∧
  (∀ (n : Nat) (ell yN : Vec) (L Q M A R_S : Mat) (pTau qTau pG qG D_N K_S : Int) (v : Vec),
    Q = matMul n L (matTrans n L) → M = matSub (outer ell ell) Q →
    ell.length = n → L.length = n → allExactLen n L = true →
    M.length = n → allExactLen n M = true → A.length = n → allExactLen n A = true →
    0 < pTau → 0 < qTau →
    checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S = true →
    checkNappeCholeskyWitness n L A ell pG qG D_N yN = true →
    inForwardCone n ell M v → inForwardCone n ell M (matVec A v)) ∧
  (∀ (n : Nat) (ell : Vec) (Q M H F E Dp Dm R_Dp R_Dm : Mat)
     (pGam qGam K_Dp K_Dm : Int) (v1 v2 : Vec),
    M = matSub (outer ell ell) Q →
    E = matSub (matSub (matScale qGam H) (matScale qGam (gramRows n F))) (matScale pGam (outer ell ell)) →
    Dp = matAdd (matScale pGam Q) E → Dm = matSub (matScale pGam Q) E →
    ell.length = n → Q.length = n → allExactLen n Q = true →
    H.length = n → allExactLen n H = true → matTrans n H = H →
    allExactLen n F = true → 0 < pGam → 0 < qGam →
    checkSosDiagDom n K_Dp Dp R_Dp = true → checkSosDiagDom n K_Dm Dm R_Dm = true →
    inForwardCone n ell M v1 → inForwardCone n ell M v2 →
    allPosVec (matVec F v1) = true → allPosVec (matVec F v2) = true →
    0 < dot v1 (matVec H v2))

end K6DualSosCrossPairingPolarization
