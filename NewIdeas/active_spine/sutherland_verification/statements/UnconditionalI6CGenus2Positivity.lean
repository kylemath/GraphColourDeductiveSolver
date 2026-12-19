namespace UnconditionalI6CGenus2Positivity

def rangeAscAux : Nat → Nat → List Nat
  | _, 0 => []
  | cur, rem + 1 => cur :: rangeAscAux (cur + 1) rem

def rangeNat (lo hi : Nat) : List Nat :=
  if hi < lo then [] else rangeAscAux lo (hi - lo + 1)

def genBellRGS : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, maxNext =>
      (rangeAscAux 0 (maxNext + 1)).foldr (fun v acc =>
        let nextMax := if v == maxNext then maxNext + 1 else maxNext
        (genBellRGS k nextMax).map (fun tl => v :: tl) ++ acc) []

def allBell6 : List (List Nat) :=
  (genBellRGS 5 1).map (fun tl => 0 :: tl)

def listGetNat (xs : List Nat) (i : Nat) : Nat :=
  match xs.drop i with
  | x :: _ => x
  | [] => 0

def sort3Nat (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if y ≤ c then (x, y, c)
  else if x ≤ c then (x, c, y)
  else (c, x, y)

def edgePair (u v : Nat) : Nat × Nat :=
  if u ≤ v then (u, v) else (v, u)

def nubByEq {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def chooseSubsetsAux : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 => (chooseSubsetsAux xs m).map (fun s => x :: s) ++ chooseSubsetsAux xs (m + 1)

def chooseSubsets6 (k : Nat) : List (List Nat) :=
  chooseSubsetsAux [0, 1, 2, 3, 4, 5] k

def valid2ColoredP6 (vid : List Nat) (tc : List Nat) : Bool :=
  let idxs := [0, 1, 2, 3, 4, 5]
  let noLoops := idxs.all (fun i => listGetNat vid i != listGetNat vid ((i + 1) % 6))
  let noBack := idxs.all (fun i => listGetNat vid ((i + 5) % 6) != listGetNat vid ((i + 1) % 6))
  let states := idxs.map (fun i => (listGetNat vid ((i + 5) % 6), listGetNat vid i, i % 2))
  let period6 := (nubByEq states).length == 6
  if !(noLoops && noBack && period6) then false
  else
    let bTris := nubByEq ((tc.filter (fun i => i % 2 == 1)).map (fun i =>
      sort3Nat (listGetNat vid ((i + 5) % 6)) (listGetNat vid i) (listGetNat vid ((i + 1) % 6))))
    let wTris := nubByEq ((tc.filter (fun i => i % 2 == 0)).map (fun i =>
      sort3Nat (listGetNat vid ((i + 5) % 6)) (listGetNat vid i) (listGetNat vid ((i + 1) % 6))))
    let noSharedK3 := bTris.all (fun t => !(wTris.contains t))
    let triEdges (ts : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
      ts.foldr (fun (u, v, w) acc => edgePair u v :: edgePair v w :: edgePair u w :: acc) []
    let bEdges := triEdges bTris
    let wEdges := triEdges wTris
    let bDisjoint := (nubByEq bEdges).length == bEdges.length
    let wDisjoint := (nubByEq wEdges).length == wEdges.length
    let nonTriOk := idxs.all (fun i =>
      if tc.contains i then true
      else
        let e1 := edgePair (listGetNat vid ((i + 5) % 6)) (listGetNat vid i)
        let e2 := edgePair (listGetNat vid i) (listGetNat vid ((i + 1) % 6))
        let own := if i % 2 == 1 then bEdges else wEdges
        !(own.contains e1) && !(own.contains e2))
    noSharedK3 && bDisjoint && wDisjoint && nonTriOk

def p6AuditSummary : Nat × Nat × Nat × (Nat × Nat × Nat) :=
  let b6 := allBell6
  let s0 := b6.filter (fun vid => valid2ColoredP6 vid [0, 1, 2, 3, 4, 5])
  let c1Sets := chooseSubsets6 5
  let s1 := b6.foldr (fun vid acc =>
    (c1Sets.filter (fun tc => valid2ColoredP6 vid tc)).map (fun tc => (vid, tc)) ++ acc) []
  let c2Sets := chooseSubsets6 4
  let s2 := b6.foldr (fun vid acc =>
    (c2Sets.filter (fun tc => valid2ColoredP6 vid tc)).map (fun tc => (vid, tc)) ++ acc) []
  let classifyC2 (p : List Nat × List Nat) : Nat :=
    let (vid, tc) := p
    let nv := (nubByEq vid).length
    let nonTc := [0, 1, 2, 3, 4, 5].filter (fun i => !(tc.contains i))
    let a := listGetNat nonTc 0
    let b := listGetNat nonTc 1
    if nv == 6 then
      if a % 2 == b % 2 then 0 else 1
    else if nv == 4 && (a % 2 != b % 2) && (a + 3 == b || b + 3 == a) then 2
    else 3
  let tags := s2.map classifyC2
  let nDeg4 := (tags.filter (· == 0)).length
  let nDeg3 := (tags.filter (· == 1)).length
  let nPinch4 := (tags.filter (· == 2)).length
  let nOther := (tags.filter (· == 3)).length
  (b6.length, s0.length, s1.length, (nDeg4, nDeg3, nPinch4 + 100 * nOther))

def wallachK8HookHomog (p q : Int) : Int :=
  (p + 2 * q) * (p + q) * (p * p) * ((p - q) * (p - q)) * (p - 2 * q) * (p - 3 * q) * (p - 4 * q)

def Statement : Prop :=
  (∀ (n m f3 f4 f_ge5 S5 p4 p6 p_ge8 P_ex : Int),
    n - m + (f3 + f4 + f_ge5) = 2 →
    2 * m = 3 * f3 + 4 * f4 + 3 * f_ge5 + S5 →
    n - (p4 + p6 + p_ge8) = 4 →
    2 * m = 4 * p4 + 6 * p6 + 6 * p_ge8 + 2 * P_ex →
    P_ex + (f4 - p4) + S5 = 6) ∧
  (∀ (n p4 p6 p_ge8 P_ex D4 S5 f_ge5 : Int),
    P_ex + D4 + S5 = 6 →
    (0 ≤ P_ex ∧ 0 ≤ D4 ∧ 0 ≤ S5 ∧ 0 ≤ f_ge5 ∧ 0 ≤ p4 ∧ 0 ≤ p6 ∧ 0 ≤ p_ge8) →
    p_ge8 ≤ P_ex → 2 * f_ge5 ≤ S5 → (p4 ≤ 3 ∧ (f_ge5 < 2 → p4 = 0)) →
    n = 4 + p4 + p6 + p_ge8 →
    (3 * p6 ≤ 4 * D4 + 3 * f_ge5 + S5 ∨ (S5 = 6 ∧ f_ge5 = 2 ∧ 2 * p6 ≤ 4 * D4 + 3 * f_ge5 + S5)) →
    n ≤ 13) ∧
  p6AuditSummary = (203, 1, 6, (6, 9, 3)) ∧
  (∀ (V_T d n5 c6_00 tridiam : Int),
    12 ≤ V_T → 2 ≤ d → (0 ≤ n5 ∧ n5 ≤ V_T) → 0 ≤ c6_00 → 0 ≤ tridiam →
    let R1 := 2 * V_T - 2
    let Q2_dw := (V_T - 2) * (V_T - 13)
    let Q2_2c := 2 * (6 * V_T - 12 - n5 + c6_00 + tridiam)
    let R2 := R1 + Q2_dw + Q2_2c
    let delta2 := 4 * (d - 1) * R1 + R2
    let b2 := 16 * (d * (d - 1)) + delta2
    R2 = V_T * V_T - 3 * V_T + 2 * ((V_T - n5) + c6_00 + tridiam) ∧
    108 ≤ R2 ∧ V_T * V_T + 5 * V_T - 8 ≤ delta2 ∧ 196 ≤ delta2 ∧ 228 ≤ b2) ∧
  (wallachK8HookHomog 3 1 = 0 ∧
   wallachK8HookHomog 4 1 = 0 ∧
   (∀ p q : Int, 0 < q → 3 * q < p → p < 4 * q → wallachK8HookHomog p q < 0) ∧
   (∀ p q : Int, 0 < q → 4 * q < p → 0 < wallachK8HookHomog p q))

end UnconditionalI6CGenus2Positivity
