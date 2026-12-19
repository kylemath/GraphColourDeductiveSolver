namespace Universal130DSingleLyapunovAndMultiConeNoGo

abbrev Vec := List Int
abbrev Mat := List (List Int)

def dot : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)

def weightedLorentzianSum (v : Vec) : List (Int × Vec × Mat) → Int
  | [] => 0
  | (w, ell, Q) :: rest => w * (dot ell v * dot ell v - quadForm Q v) + weightedLorentzianSum v rest

def weightedQuadSum (v : Vec) : List (Int × Mat) → Int
  | [] => 0
  | (w, M) :: rest => w * quadForm M v + weightedQuadSum v rest

def Statement : Prop :=
  (∀ (M H A0 A2 : Mat) (g p2 z : Vec)
     (pMu qMu pTau0 qTau0 pTau2 qTau2 lam0 lam2 : Int),
    0 < pMu → 0 < qMu →
    matVec A0 g = vecScale lam0 g → matVec A0 z = vecScale lam0 z →
    matVec A2 p2 = vecScale lam2 p2 → matVec A2 z = vecScale lam2 z →
    quadForm H g ≤ 0 → 0 ≤ quadForm M p2 →
    ¬ (0 < qMu * quadForm H g - pMu * quadForm M g ∧
       0 < qTau0 * quadForm M (matVec A0 g) - pTau0 * quadForm M g ∧
       0 < qTau0 * quadForm M (matVec A0 z) - pTau0 * quadForm M z ∧
       0 < qTau2 * quadForm M (matVec A2 p2) - pTau2 * quadForm M p2 ∧
       0 < qTau2 * quadForm M (matVec A2 z) - pTau2 * quadForm M z)) ∧
  (∀ (v : Vec) (cones : List (Int × Vec × Mat)),
    (∀ c ∈ cones, 0 ≤ c.1 ∧ c.2.1.length = v.length ∧ dot c.2.1 v = 0 ∧ 0 ≤ quadForm c.2.2 v) →
    weightedLorentzianSum v cones ≤ 0) ∧
  (∀ (A : Mat) (v p : Vec) (cones : List (Int × Mat)) (qTau pRho lam : Int),
    matVec A v = vecScale lam v → matVec A p = vecScale lam p →
    weightedQuadSum v cones < 0 → 0 ≤ weightedQuadSum p cones →
    ¬ (0 < qTau * weightedQuadSum (matVec A v) cones - pRho * weightedQuadSum v cones ∧
       0 < qTau * weightedQuadSum (matVec A p) cones - pRho * weightedQuadSum p cones))

end Universal130DSingleLyapunovAndMultiConeNoGo
