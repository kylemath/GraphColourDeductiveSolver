namespace K6Hex33EquatorDualityAndLorentzianCone

abbrev Poly := List Int
abbrev Vec := List Int
abbrev Mat := List (List Int)

def polyEvalHom (a b : Int) : Poly → Int
  | [] => 0
  | c :: cs => c * (b ^ cs.length) + a * polyEvalHom a b cs

def eigPent2_0 : Poly := [128, 96, 24, 2]
def eigPent2_11 : Poly := [108, 72, 15, 1]
def eigPent2_2 : Poly := [256, 102, 15, 1]
def eigPent2_22 : Poly := [20, 6]
def eigPent2_31 : Poly := [72, 12]
def eigPent2_4 : Poly := [128, 24]

def diffPent2_0_22 : Poly := [108, 90, 24, 2]
def diffPent2_11_22 : Poly := [88, 66, 15, 1]
def diffPent2_2_22 : Poly := [236, 96, 15, 1]
def diffPent2_31_22 : Poly := [52, 6]
def diffPent2_4_22 : Poly := [108, 18]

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

def isBorderSymmDiagDom (M : Mat) : Bool := isBorderSymmDiagDomAux M.length M

def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) &&
  decide (X.length == n) &&
  allExactLen n X &&
  allExactLen n R &&
  isBorderSymmDiagDom (matSub (matScale (K * K) X) (gramRows n R))

def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v

def sLemmaMat (n : Nat) (pTau qTau : Int) (M A : Mat) : Mat :=
  matSub (matScale qTau (matMul n (matTrans n A) (matMul n M A))) (matScale pTau M)

def nappeStrictMat (pG qG : Int) (n : Nat) (ell : Vec) (Q A : Mat) : Mat :=
  let rVec := vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell)
  matSub (matScale (pG * pG) Q) (outer rVec rVec)

def Statement : Prop :=
  (∀ a b : Int, 0 < a → 0 < b →
    0 < polyEvalHom a b eigPent2_0 ∧
    0 < polyEvalHom a b eigPent2_11 ∧
    0 < polyEvalHom a b eigPent2_2 ∧
    0 < polyEvalHom a b eigPent2_22 ∧
    0 < polyEvalHom a b eigPent2_31 ∧
    0 < polyEvalHom a b eigPent2_4 ∧
    0 < polyEvalHom a b diffPent2_0_22 ∧
    0 < polyEvalHom a b diffPent2_11_22 ∧
    0 < polyEvalHom a b diffPent2_2_22 ∧
    0 < polyEvalHom a b diffPent2_31_22 ∧
    0 < polyEvalHom a b diffPent2_4_22) ∧
  (∀ (lPos lGh pPos pGh qPos qGh : Int) (k m : Nat),
    0 ≤ lGh → lGh ≤ lPos → 0 ≤ pGh → pGh ≤ pPos → 0 ≤ qPos → qGh ≤ qPos →
    qGh * ((lGh ^ k) * (pGh ^ m)) ^ 2 ≤ qPos * ((lPos ^ k) * (pPos ^ m)) ^ 2) ∧
  (∀ (n : Nat) (ell : Vec) (Q M A R_S R_N : Mat) (pTau qTau pG qG K_S K_N : Int) (v : Vec),
    M = matSub (outer ell ell) Q → ell.length = n →
    Q.length = n → allExactLen n Q = true →
    M.length = n → allExactLen n M = true →
    A.length = n → allExactLen n A = true →
    0 < pTau → 0 < qTau → 0 < pG → 0 < qG →
    checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S = true →
    checkSosDiagDom n K_N (nappeStrictMat pG qG n ell Q A) R_N = true →
    inForwardCone n ell M v →
    inForwardCone n ell M (matVec A v))

end K6Hex33EquatorDualityAndLorentzianCone
