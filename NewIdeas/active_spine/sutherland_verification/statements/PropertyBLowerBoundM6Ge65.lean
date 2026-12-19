namespace PropertyBLowerBoundM6Ge65

def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    let rec go (rem t acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | r + 1 => go r (t + 1) (acc * (n - t) / (t + 1))
    go k' 0 1

def schoenheimLB (n v : Nat) : Nat :=
  let d := (v - 1 + (n - 2)) / (n - 1)
  (v * d + (n - 1)) / n

def randomColoringLB (n v : Nat) : Nat :=
  let a := v / 2
  let b := v - a
  let den := choose a n + choose b n
  if den = 0 then 1000000 else (choose v n + den - 1) / den

structure Q where
  num : Nat
  den : Nat
deriving Repr, DecidableEq

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

def mkQ (p q : Nat) : Q :=
  if p = 0 then ⟨0, 1⟩
  else
    let g := gcdFuel 32 p q
    if g = 0 then ⟨p, q⟩ else ⟨p / g, q / g⟩

def addQ (x y : Q) : Q :=
  if x.num = 0 then y
  else if y.num = 0 then x
  else mkQ (x.num * y.den + y.num * x.den) (x.den * y.den)

def leQ (x y : Q) : Bool :=
  x.num * y.den ≤ y.num * x.den

def minQ (x y : Q) : Q :=
  if leQ x y then x else y

def ltOneQ (x : Q) : Bool :=
  x.num < x.den

def bitOf (mask i : Nat) : Nat := (mask / (2 ^ i)) % 2

def hasBit (mask i : Nat) : Bool := bitOf mask i == 1

def popcount4 (m : Nat) : Nat :=
  bitOf m 0 + bitOf m 1 + bitOf m 2 + bitOf m 3

def subsetMask4 (sub sup : Nat) : Bool :=
  (if hasBit sub 0 then hasBit sup 0 else true) &&
  (if hasBit sub 1 then hasBit sup 1 else true) &&
  (if hasBit sub 2 then hasBit sup 2 else true) &&
  (if hasBit sub 3 then hasBit sup 3 else true)

def clearBit (mask i : Nat) : Nat :=
  if hasBit mask i then mask - 2 ^ i else mask

def findPosIdx (pos : List Nat) (k : Nat) : Option Nat :=
  let rec go : List Nat → Nat → Option Nat
    | [], _ => none
    | p :: ps, i => if p = k then some i else go ps (i + 1)
  go pos 0

def leftRightMasks (pos : List Nat) (k : Nat) : Nat × Nat × Nat × Nat :=
  let rec go : List Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
    | [], _, lm, rm, nl, nr => (lm, rm, nl, nr)
    | p :: ps, i, lm, rm, nl, nr =>
      if p < k then go ps (i + 1) (lm + 2 ^ i) rm (nl + 1) nr
      else if p > k then go ps (i + 1) lm (rm + 2 ^ i) nl (nr + 1)
      else go ps (i + 1) lm rm nl nr
  go pos 0 0 0 0 0

def posCriticalBound (v U : Nat) (pos : List Nat)
    (active : List (Nat × Nat × Nat)) (k : Nat) : Q :=
  let (lm, rm, nl, nr) := leftRightMasks pos k
  match findPosIdx pos k with
  | some li =>
    let L := (k - 1) - nl
    let R := (v - k) - nr
    let lt := active.filter fun (mask, _, remU) =>
      hasBit mask li && subsetMask4 (clearBit mask li) lm && remU ≤ L
    let rt := active.filter fun (mask, _, remU) =>
      hasBit mask li && subsetMask4 (clearBit mask li) rm && remU ≤ R
    let p1 : Q := lt.foldl (fun acc (_, cnt, r1) =>
      addQ acc (mkQ (cnt * choose L r1) (choose U r1))) ⟨0, 1⟩
    if p1.num = 0 then ⟨0, 1⟩
    else
      let p2 : Q := rt.foldl (fun acc (_, cnt, r2) =>
        addQ acc (mkQ (cnt * choose R r2) (choose U r2))) ⟨0, 1⟩
      if p2.num = 0 then ⟨0, 1⟩
      else
        let p3 := lt.foldl (fun acc1 (m1, c1, r1) =>
          rt.foldl (fun acc2 (m2, c2, r2) =>
            if r2 ≤ U - r1 then
              let pairs := if m1 = m2 then c1 * (c1 - 1) else c1 * c2
              if pairs = 0 then acc2
              else addQ acc2 (mkQ (pairs * choose L r1 * choose R r2)
                                  (choose U r1 * choose (U - r1) r2))
            else acc2) acc1) ⟨0, 1⟩
        minQ p1 (minQ p2 p3)
  | none =>
    let L := (k - 1) - nl
    let R := (v - k) - nr
    let lt := active.filter fun (mask, _, remU) =>
      remU > 0 && subsetMask4 mask lm && remU - 1 ≤ L
    let p1 : Q := lt.foldl (fun acc (_, cnt, r1) =>
      addQ acc (mkQ (cnt * r1 * choose L (r1 - 1)) (U * choose (U - 1) (r1 - 1)))) ⟨0, 1⟩
    if p1.num = 0 then ⟨0, 1⟩
    else
      let rt := active.filter fun (mask, _, remU) =>
        remU > 0 && subsetMask4 mask rm && remU - 1 ≤ R
      let p2 : Q := rt.foldl (fun acc (_, cnt, r2) =>
        addQ acc (mkQ (cnt * r2 * choose R (r2 - 1)) (U * choose (U - 1) (r2 - 1)))) ⟨0, 1⟩
      if p2.num = 0 then ⟨0, 1⟩
      else
        let p3 := lt.foldl (fun acc1 (m1, c1, r1) =>
          rt.foldl (fun acc2 (m2, c2, r2) =>
            if r2 - 1 ≤ U - r1 then
              let pairs := if m1 = m2 then c1 * (c1 - 1) else c1 * c2
              if pairs = 0 then acc2
              else addQ acc2 (mkQ (pairs * choose L (r1 - 1) * choose R (r2 - 1))
                                  (U * choose (U - 1) (r1 - 1) * choose (U - r1) (r2 - 1)))
            else acc2) acc1) ⟨0, 1⟩
        minQ p1 (minQ p2 p3)

def pluharBoundLt1 (n v : Nat) (pos : List Nat) (entries : List (Nat × Nat)) : Bool :=
  let s := pos.length
  let U := v - s
  let active := entries.filterMap fun (mask, cnt) =>
    if cnt = 0 then none
    else
      let sz := popcount4 mask
      if sz ≤ n then some (mask, cnt, n - sz) else none
  let rec sumPos (rem k : Nat) (acc : Q) : Q :=
    match rem with
    | 0 => acc
    | r + 1 => sumPos r (k + 1) (addQ acc (posCriticalBound v U pos active k))
  ltOneQ (sumPos v 1 ⟨0, 1⟩)

def centeredPos (v s : Nat) : List Nat :=
  let start := (v - s) / 2 + 1
  (List.range s).map (fun i => start + i)

def tripleFreeEntries (m : Nat) (degs : List Nat) : Option (List (Nat × Nat)) :=
  let s := degs.length
  let pairs : List (Nat × Nat) :=
    (List.range s).flatMap fun i =>
      (List.range s).filterMap fun j =>
        if i < j then some (2 ^ i + 2 ^ j, 1) else none
  let singlesOk := degs.all (fun d => s - 1 ≤ d)
  if !singlesOk then none
  else
    let singles : List (Nat × Nat) :=
      (List.range s).zipWith (fun i d => (2 ^ i, d - (s - 1))) degs
    let used := pairs.length + singles.foldl (fun a (_, c) => a + c) 0
    if used > m then none
    else some ((0, m - used) :: (singles ++ pairs))

def orderCenter (degs : List Nat) : List Nat :=
  match degs with
  | [a, b, c] =>
    let s1 := if a ≤ b then (a, b) else (b, a)
    let (x, y, z) :=
      if c ≤ s1.1 then (c, s1.1, s1.2)
      else if c ≤ s1.2 then (s1.1, c, s1.2)
      else (s1.1, s1.2, c)
    [y, x, z]
  | _ => degs

def proveTripleFree (n m v : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, degs =>
    let ord := orderCenter degs
    match tripleFreeEntries m ord with
    | none => false
    | some ent =>
      if pluharBoundLt1 n v (centeredPos v degs.length) ent then true
      else
        match degs with
        | [] => false
        | d1 :: _ =>
          let t := degs.length
          let ePair := m * choose n 2 - choose v 2
          let repSum := degs.foldl (fun a d => a + (d * (n - 1) - (v - 1))) 0
          let repBound := min repSum ePair
          let bad := repBound + (t * (t - 1) / 2) * (n - 2)
          if v ≤ t + bad then false
          else
            let sMin := (v - t) - bad
            let sumD := degs.foldl (· + ·) 0
            if m * n < sumD + (v - t) * d1 then true
            else
              let remEx := m * n - (sumD + (v - t) * d1)
              let dNextMax := d1 + remEx / sMin
              let cands := (List.range (dNextMax - d1 + 1)).map (fun k => d1 + k)
              cands.all fun dNext =>
                if sumD + dNext + (v - t - 1) * d1 > m * n then true
                else proveTripleFree n m v fuel (degs ++ [dNext])

def checkS3PermLt1 (n v l0 l1 l2 l3 l12 l13 l23 l123 : Nat) : Bool :=
  let pos3 := centeredPos v 3
  let perms : List (Nat × Nat × Nat) :=
    [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
  let getS (i : Nat) : Nat := if i = 0 then l1 else if i = 1 then l2 else l3
  let getP (i j : Nat) : Nat :=
    let a := min i j; let b := max i j
    if a = 0 && b = 1 then l12 else if a = 0 && b = 2 then l13 else l23
  perms.any fun (p0, p1, p2) =>
    let ent : List (Nat × Nat) :=
      [(0, l0), (1, getS p0), (2, getS p1), (4, getS p2),
       (3, getP p0 p1), (5, getP p0 p2), (6, getP p1 p2), (7, l123)]
    pluharBoundLt1 n v pos3 ent

def proveEoutAtD (n m v d1 D : Nat) : Bool :=
  if m * n < v * d1 then true
  else
    let excessAll := m * n - v * d1
    let w := v - excessAll / (D + 1 - d1)
    if w < 2 then false
    else
      let e1 := d1 * (n - 1) - (v - 1)
      let ePair := m * choose n 2 - choose v 2
      let maxEx12 := min e1 ePair / (w - 1)
      let d2List := (List.range (D - d1 + 1)).map (fun k => d1 + k)
      let ex12List := List.range (maxEx12 + 1)
      let pos2 := centeredPos v 2
      d2List.all fun d2 =>
        ex12List.all fun ex12 =>
          let L12 := 1 + ex12
          if d1 < L12 || d2 < L12 || m + L12 < d1 + d2 then true
          else
            let ent2 : List (Nat × Nat) :=
              [(0, m + L12 - d1 - d2), (1, d1 - L12), (2, d2 - L12), (3, L12)]
            if pluharBoundLt1 n v pos2 ent2 then true
            else if w < 3 then false
            else
              let e1Rem := d1 * (n - 1) - (v - 1) - ex12
              let e2Rem := d2 * (n - 1) - (v - 1) - ex12
              let eOut := min (e1Rem + e2Rem) (2 * (ePair - ex12))
              let maxEx3 := eOut / (w - 2)
              d2List.all fun d3 =>
                (List.range (maxEx3 + 1)).all fun ex13 =>
                  (List.range (maxEx3 - ex13 + 1)).all fun ex23 =>
                    let L13 := 1 + ex13
                    let L23 := 1 + ex23
                    let max123 := min L12 (min L13 L23)
                    (List.range (max123 + 1)).all fun L123 =>
                      let l12 := L12 - L123
                      let l13 := L13 - L123
                      let l23 := L23 - L123
                      let u1 := l12 + l13 + L123
                      let u2 := l12 + l23 + L123
                      let u3 := l13 + l23 + L123
                      if d1 < u1 || d2 < u2 || d3 < u3 then true
                      else
                        let l1 := d1 - u1
                        let l2 := d2 - u2
                        let l3 := d3 - u3
                        let used := l1 + l2 + l3 + l12 + l13 + l23 + L123
                        if m < used then true
                        else checkS3PermLt1 n v (m - used) l1 l2 l3 l12 l13 l23 L123

def proveCaseABAt (n m v d1 dStar : Nat) : Bool :=
  let excessAll := m * n - v * d1
  let e1 := d1 * (n - 1) - (v - 1)
  let ePair := m * choose n 2 - choose v 2
  let bMax := min e1 ePair
  let pos2 := centeredPos v 2
  let caseA := ((List.range (dStar - d1 + 1)).map (fun k => d1 + k)).all fun d2 =>
    proveTripleFree n m v 3 [d1, d2]
  let caseB := (List.range (bMax + 1)).all fun b =>
    let s1Sz := (v - 1) - b
    let need := s1Sz * (dStar + 1 - d1)
    if excessAll < need then true  -- impossible value of b!
    else if b = 0 then false
    else
      let remB := excessAll - need
      let wB := b - remB
      if wB < 1 then false
      else
        let maxL12 := 2 + (e1 - b) / wB
        ((List.range (maxL12 - 2 + 1)).map (fun k => 2 + k)).all fun L12 =>
          if d1 < L12 || m + L12 < 2 * d1 then true
          else
            let ent2 : List (Nat × Nat) :=
              [(0, m + L12 - 2 * d1), (1, d1 - L12), (2, d1 - L12), (3, L12)]
            pluharBoundLt1 n v pos2 ent2
  caseA && caseB

def checkM6ActiveD1 (v d1 : Nat) : Bool :=
  if v = 35 && d1 = 9 then proveCaseABAt 6 64 35 9 11
  else if v = 37 then proveEoutAtD 6 64 37 d1 10
  else proveTripleFree 6 64 v 4 [d1]

def checkM6ActiveV (v : Nat) : Bool :=
  let dMin := (v - 1 + 4) / 5
  let dMax := (64 * 6) / v
  ((List.range (dMax - dMin + 1)).map (fun k => dMin + k)).all fun d1 =>
    checkM6ActiveD1 v d1

def Statement : Prop :=
  ((List.range 16).map (fun k => 11 + k)).all (fun v => 64 < randomColoringLB 6 v) = true ∧
  ((List.range 16).map (fun k => 27 + k)).all checkM6ActiveV = true ∧
  (∀ v : Nat, 43 ≤ v → 64 < schoenheimLB 6 v)

end PropertyBLowerBoundM6Ge65
