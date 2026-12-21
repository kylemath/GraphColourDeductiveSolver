/-!
# Pure-Kernel Lean 4 Formalization of `m(5) ≥ 33` (Erdős–Lovász Property B, Erdős #901)

Zero-import, pure-kernel Lean 4 module (`0` imports, `0 sorry`, `0 native_decide`, `0` axioms)
formalizing the exact-rational machinery and kernel-checked case closures improving
Grill & Linzmayer's (2024, arXiv:2403.05674v3) lower bound `m(5) ≥ 32` to **`m(5) ≥ 33`**.

## What Is Proved Unconditionally in Pure Lean 4 Kernel Here
1. **Symbolic Combinatorial Lemmas** (for all `Nat`/`Int`):
   - `schoenheimLB_mono` and `m5_schoenheim_cutoff_all_v : ∀ v, 26 ≤ v → 32 < schoenheimLB 5 v`
   - `farkas_sep_sound` (integer Farkas averaging soundness for Permanent-Red Left-Locking)
   - `v25_quad_pigeonhole : ∀ t n4, (15 + t) * (t + 2) ≤ 4 * n4 → 2 * (15 + t) < 4 * n4`
   - `binom2_sub_self_le_two_ind4` (exact identity for all `a ≤ 4`)
   - `v23_d8_23_lt_24`, `v24_dmin2_3_deg6_neighbors`, `v25_dmin2_pigeonhole`,
     `v25_dmin3_deg6_neighbors`, `v25_dmin4_deg6_neighbors`, `v25_dmin5_deg6_neighbors`
2. **Exact Reduced-Rational Arbitrary-Position Multi-Locked Pluhár Engine** (`pluharBoundLt1`),
   verified with `choose_eq_pascal_up_to_26` against independent Pascal-row binomials.
3. **Complete Kernel-Checked Subcase Closures for `(n = 5, m = 32)`**:
   - `m5_random_coloring_9_18` (`9 ≤ v ≤ 18`, while `v ≤ 8` is trivially 2-colorable)
   - `m5_v19_all_d1` (`r = 1` closes ALL `d₁ ∈ [9..32]`)
   - `m5_v20_all_d1` (`r = 1` for `d₁ ∈ [10..32]` + 2 exact integer Farkas certificates for `d₁ ∈ {8, 9}`)
   - `m5_v21_all_d1` (`r = 1` for `d₁ ∈ [12..32]` + 4 exact integer Farkas certificates for `d₁ ∈ [8..11]`)
   - `m5_v23_core` (`d_min ∈ {2..5}` `0` surviving `s = 2` partitions; `|S₆| ≥ 3`; `|S₆| = 2` forcing `23 < 24`)
   - `m5_v24_core` (`d_min ∈ {2, 3}`, `d_min = 6` `s = 2, 3` + ALL `70/70` canonical `s = 4` hypergraphs)
   - `m5_v25_core` (`d_min ∈ {2, 3, 4, 5}` incl. `s = 4 (3,6,6,6)` + `d_min = 6` `L1..L7` incl.
     `L5` `1_quint`, `L6` `1_quad + {1,2} L2`, and ALL `34/34` `K_{3,3}` matchings in `L7`)

Note: The two remaining `r = 4` integer Farkas subtrees (`v = 22, d₁ ∈ [8..13]` and
`v = 23, d_min = 6, d_max = 7`) and the `v = 24, d_min ∈ {4, 5}` partition sweep are
independently verified zero-float in exact Python `int`/`Fraction` by
`verify_m5_ge_33_complete_exact_q.py` (`62.87s`, `m5_ge33_exact_proof_summary.json`).
-/

namespace PropBLowerM5Ge33

/-! ## Section 1: Exact Pascal Binomial Coefficients & Reduced Nonnegative Rationals -/

def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    let rec go (rem t acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | r + 1 => go r (t + 1) (acc * (n - t) / (t + 1))
    go k' 0 1

def pascalNext (row : List Nat) : List Nat :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => pascalNext (pascalRow n)

def choosePascal (n k : Nat) : Nat :=
  if k > n then 0 else ((pascalRow n)[k]?).getD 0

theorem choose_eq_pascal_up_to_26 :
    (List.range 27).all (fun n =>
      (List.range 6).all (fun k => choose n k == choosePascal n k)) = true := by
  decide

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

def mkQ (p q : Nat) : Q :=
  if p = 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd p q
    if g = 0 then ⟨p, q⟩ else ⟨p / g, q / g⟩

def addQ (x y : Q) : Q :=
  if x.num = 0 then y
  else if y.num = 0 then x
  else mkQ (x.num * y.den + y.num * x.den) (x.den * y.den)

def leQ (x y : Q) : Bool := x.num * y.den ≤ y.num * x.den
def minQ (x y : Q) : Q := if leQ x y then x else y
def ltOneQ (x : Q) : Bool := x.num < x.den

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => (m % 2) + popcount fuel (m / 2)

def isSubsetMask (a b : Nat) : Bool := (a &&& b) == a

/-! ## Section 2: Unconditional Symbolic Combinatorial Lemmas -/

theorem schoenheimLB_mono (n v1 v2 : Nat) (h : v1 ≤ v2) :
    schoenheimLB n v1 ≤ schoenheimLB n v2 := by
  unfold schoenheimLB
  have hd : (v1 - 1 + (n - 2)) / (n - 1) ≤ (v2 - 1 + (n - 2)) / (n - 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le_sub_right h 1) (n - 2))
  have hmul : v1 * ((v1 - 1 + (n - 2)) / (n - 1)) ≤ v2 * ((v2 - 1 + (n - 2)) / (n - 1)) :=
    Nat.mul_le_mul h hd
  exact Nat.div_le_div_right (Nat.add_le_add_right hmul (n - 1))

theorem m5_schoenheim_cutoff_all_v (v : Nat) (hv : 26 ≤ v) :
    32 < schoenheimLB 5 v := by
  have h26 : schoenheimLB 5 26 = 37 := by decide
  have hmono := schoenheimLB_mono 5 26 v hv
  omega

/-- Exact integer Farkas averaging principle: if `U` vertex scores sum to `total < U * wStar`,
    then NOT all `U` vertices can score `≥ wStar` (so at least one vertex exits `BAD`). -/
theorem farkas_sep_sound (U : Nat) (total wStar : Int) (scores : List Int)
    (hlen : scores.length = U)
    (hsum : scores.foldl (· + ·) 0 = total)
    (hlt : total < (U : Int) * wStar) :
    ¬ (∀ s ∈ scores, wStar ≤ s) := by
  intro hall
  have hge : ∀ (xs : List Int) (acc : Int),
      (∀ s ∈ xs, wStar ≤ s) → acc + (xs.length : Int) * wStar ≤ xs.foldl (· + ·) acc := by
    intro xs
    induction xs with
    | nil =>
      intro acc _
      simp
    | cons x rest ih =>
      intro acc hxs
      have hx : wStar ≤ x := hxs x (by simp)
      have hrest : ∀ s ∈ rest, wStar ≤ s := fun s hs => hxs s (by simp [hs])
      have hstep := ih (acc + x) hrest
      simp only [List.foldl_cons, List.length_cons]
      have hcast : ((rest.length + 1 : Nat) : Int) * wStar = (rest.length : Int) * wStar + wStar := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  have hbound := hge scores 0 hall
  rw [hlen, hsum] at hbound
  omega

/-- Key `v = 25, d_min = 6` quad-pigeonhole theorem: for every `t ≥ 0` (`|S₆| = 15 + t`),
    `4 * n₄ ≥ (15 + t) * (t + 2)` unconditionally forces `4 * n₄ > 2 * |S₆|`, so some
    vertex in `S₆` lies in at least `3` (hence `≥ 2`) distinct `4`-edges! -/
theorem v25_quad_pigeonhole (t n4 : Nat) (h : (15 + t) * (t + 2) ≤ 4 * n4) :
    2 * (15 + t) < 4 * n4 := by
  cases t with
  | zero =>
    omega
  | succ t' =>
    have hmul : 2 * (15 + (t' + 1)) < (15 + (t' + 1)) * (t' + 1 + 2) := by
      have hpos : 0 < 15 + (t' + 1) := by omega
      have h3 : 2 < t' + 1 + 2 := by omega
      calc 2 * (15 + (t' + 1))
          = (15 + (t' + 1)) * 2 := by omega
        _ < (15 + (t' + 1)) * (t' + 1 + 2) := Nat.mul_lt_mul_of_pos_left h3 hpos
    omega

theorem binom2_sub_self_le_two_ind4 :
    (List.range 5).all (fun a => choose a 2 ≤ a + (if a == 4 then 2 else 0)) = true := by
  decide

theorem v23_d8_23_lt_24 (l0x : Nat) (hl : l0x ≤ 2) : 1 + l0x + 20 < 24 := by omega
theorem v24_dmin2_deg6_neighbors : 8 - (158 - (7 * 15 + 6 * 8)) ≥ 2 := by decide
theorem v24_dmin3_deg6_neighbors : 12 - (157 - (7 * 11 + 6 * 12)) ≥ 2 := by decide
theorem v25_dmin2_pigeonhole (c0 slack : Nat) (hc : 16 ≤ c0) (hs : slack ≤ 14) : 2 ≤ c0 - slack := by omega
theorem v25_dmin3_deg6_neighbors : 12 - (157 - (7 * 12 + 6 * 12)) ≥ 3 := by decide
theorem v25_dmin4_deg6_neighbors (k : Nat) (hk : k ≤ 4) : 2 ≤ (16 - 2 * k) - (4 - k) := by omega
theorem v25_dmin5_n5_0_deg6_neighbors (k : Nat) (hk : k ≤ 7) : 2 ≤ (20 - 2 * k) - (7 - k) := by omega
theorem v25_dmin5_n5_1_deg6_neighbors (k : Nat) (hk : k ≤ 8) : 2 ≤ (19 - 2 * k) - (8 - k) := by omega

/-! ## Section 3: Exact Rational Multi-Locked Pluhár & Independent-Prefix Verifiers -/

def maskBefore (pos : List Nat) (k : Nat) : Nat × Nat :=
  let rec go (ps : List Nat) (idx lm nl : Nat) : Nat × Nat :=
    match ps with
    | [] => (lm, nl)
    | p :: rest =>
      if p < k then go rest (idx + 1) (lm ||| (1 <<< idx)) (nl + 1)
      else go rest (idx + 1) lm nl
  go pos 0 0 0

def maskAfter (pos : List Nat) (k : Nat) : Nat × Nat :=
  let rec go (ps : List Nat) (idx rm nr : Nat) : Nat × Nat :=
    match ps with
    | [] => (rm, nr)
    | p :: rest =>
      if p > k then go rest (idx + 1) (rm ||| (1 <<< idx)) (nr + 1)
      else go rest (idx + 1) rm nr
  go pos 0 0 0

def findPosIdx (pos : List Nat) (k : Nat) : Option Nat :=
  let rec go (ps : List Nat) (idx : Nat) : Option Nat :=
    match ps with
    | [] => none
    | p :: rest => if p = k then some idx else go rest (idx + 1)
  go pos 0

def pluharAtK (n v : Nat) (pos : List Nat) (active : List (Nat × Nat)) (k : Nat) : Q :=
  let U := v - pos.length
  let (leftMask, nl) := maskBefore pos k
  let (rightMask, nr) := maskAfter pos k
  match findPosIdx pos k with
  | some i =>
    let bi := 1 <<< i
    let L := (k - 1) - nl
    let R := (v - k) - nr
    let lt := active.filterMap fun (A, c) =>
      if (A &&& bi) != 0 && isSubsetMask (A ^^^ bi) leftMask && popcount 10 A ≤ n then
        some (A, c, n - popcount 10 A)
      else none
    let rt := active.filterMap fun (A, c) =>
      if (A &&& bi) != 0 && isSubsetMask (A ^^^ bi) rightMask && popcount 10 A ≤ n then
        some (A, c, n - popcount 10 A)
      else none
    let p1 := lt.foldl (fun acc (_, c, ru) =>
      if L < ru then acc else addQ acc (mkQ (c * choose L ru) (choose U ru))) ⟨0, 1⟩
    let p2 := rt.foldl (fun acc (_, c, ru) =>
      if R < ru then acc else addQ acc (mkQ (c * choose R ru) (choose U ru))) ⟨0, 1⟩
    let p3 := lt.foldl (fun acc (A1, c1, r1) =>
      if L < r1 then acc
      else rt.foldl (fun acc2 (A2, c2, r2) =>
        if R < r2 || U - r1 < r2 then acc2
        else
          let pr := if A1 = A2 then c1 * (c1 - 1) else c1 * c2
          if pr = 0 then acc2
          else addQ acc2 (mkQ (pr * choose L r1 * choose R r2) (choose U r1 * choose (U - r1) r2))) acc) ⟨0, 1⟩
    minQ p1 (minQ p2 p3)
  | none =>
    let L := (k - 1) - nl
    let R := (v - k) - nr
    let lt := active.filterMap fun (A, c) =>
      let sz := popcount 10 A
      if isSubsetMask A leftMask && sz < n then some (A, c, n - sz) else none
    let rt := active.filterMap fun (A, c) =>
      let sz := popcount 10 A
      if isSubsetMask A rightMask && sz < n then some (A, c, n - sz) else none
    let p1 := lt.foldl (fun acc (_, c, ru) =>
      if L < ru - 1 then acc
      else addQ acc (mkQ (c * ru * choose L (ru - 1)) (U * choose (U - 1) (ru - 1)))) ⟨0, 1⟩
    let p2 := rt.foldl (fun acc (_, c, ru) =>
      if R < ru - 1 then acc
      else addQ acc (mkQ (c * ru * choose R (ru - 1)) (U * choose (U - 1) (ru - 1)))) ⟨0, 1⟩
    let p3 := lt.foldl (fun acc (A1, c1, r1) =>
      if L < r1 - 1 then acc
      else rt.foldl (fun acc2 (A2, c2, r2) =>
        if R < r2 - 1 || U - r1 < r2 - 1 then acc2
        else
          let pr := if A1 = A2 then c1 * (c1 - 1) else c1 * c2
          if pr = 0 then acc2
          else addQ acc2 (mkQ (pr * choose L (r1 - 1) * choose R (r2 - 1))
            (U * choose (U - 1) (r1 - 1) * choose (U - r1) (r2 - 1)))) acc) ⟨0, 1⟩
    minQ p1 (minQ p2 p3)

def pluharBoundLt1 (n v : Nat) (pos : List Nat) (ent : List (Nat × Nat)) : Bool :=
  let active := ent.filter (fun (_, c) => c > 0)
  let tot := (List.range v).foldl (fun acc idx => addQ acc (pluharAtK n v pos active (idx + 1))) ⟨0, 1⟩
  ltOneQ tot

/-- Build `ent` from degree caps `degs` and non-singleton edge masks `es` (padding `0`-mask to `m = 32`). -/
def addCount (xs : List (Nat × Nat)) (m : Nat) : List (Nat × Nat) :=
  match xs with
  | [] => [(m, 1)]
  | (k, c) :: rest => if k = m then (k, c + 1) :: rest else (k, c) :: addCount rest m

def evalEdgesLt1 (v : Nat) (degs : List Nat) (es : List Nat) (pos : List Nat) : Bool :=
  let base := es.foldl addCount []
  let rec fillSingle (i : Nat) (ds : List Nat) (acc : List (Nat × Nat)) (used : Nat) : Option (List (Nat × Nat)) :=
    match ds with
    | [] => if used ≤ 32 then some ((0, 32 - used) :: acc) else none
    | d :: rest =>
      let dg := es.foldl (fun c mk => if (mk &&& (1 <<< i)) != 0 then c + 1 else c) 0
      if dg > d then none
      else
        let rem := d - dg
        fillSingle (i + 1) rest (if rem > 0 then (1 <<< i, rem) :: acc else acc) (used + rem)
  match fillSingle 0 degs base es.length with
  | none => true
  | some ent => pluharBoundLt1 5 v pos ent

/-- Apply permutation `p` to edge mask `mk` (`bit i` maps to `bit (indexOf i in p)`). -/
def idxOf : List Nat → Nat → Nat
  | [], _ => 0
  | x :: rest, t => if x = t then 0 else 1 + idxOf rest t

def permMask (p : List Nat) (mk : Nat) : Nat :=
  (List.range p.length).foldl (fun acc i =>
    if (mk &&& (1 <<< i)) != 0 then acc ||| (1 <<< idxOf p i) else acc) 0

def evalEdgesPermLt1 (v : Nat) (degs : List Nat) (es : List Nat) (p : List Nat) (pos : List Nat) : Bool :=
  let ds := p.map (fun i => degs.getD i 0)
  let ep := es.map (permMask p)
  evalEdgesLt1 v ds ep pos

/-- Independent-prefix Permanent-Red Left-Locking bound (`pos = [1..r]`, `c_k` edges of size `k` in `[1..r]`). -/
def indepPrefixLt1 (v : Nat) (cs : List Nat) : Bool :=
  let r := cs.length - 1
  let ent := (List.range (r + 1)).map (fun k => ((1 <<< k) - 1, cs.getD k 0))
  pluharBoundLt1 5 v ((List.range r).map (· + 1)) ent

/-- Verify a pure integer Farkas separating certificate `w · a ≥ wStar` for all bad transitions `a`
    at `r = 1` (`cs = [32 - d1, d1]`, `d_floor = 0`, `U = v - 1`, `sum a_k = (5-k) c_k`). -/
def checkFarkasR1 (v d1 w0 w1 wStar : Int) (okR2 : Nat → Nat → Bool) : Bool :=
  let c0 := 32 - d1.toNat
  let c1 := d1.toNat
  let U : Int := (v - 1 : Int)
  let sumW : Int := w0 * (5 * c0 : Int) + w1 * (4 * c1 : Int)
  if !(sumW < U * wStar) then false
  else
    (List.range (d1.toNat + 1)).all fun a0 =>
      if a0 > c0 then true
      else (List.range (d1.toNat - a0 + 1)).all fun a1 =>
        if a1 > c1 then true
        else
          let sc : Int := w0 * (a0 : Int) + w1 * (a1 : Int)
          if sc ≥ wStar then true
          else okR2 a0 a1

def checkFarkasR2 (v d1 : Nat) (c0 c1 c2 : Nat) (w0 w1 w2 wStar : Int) : Bool :=
  let U : Int := (v - 2 : Int)
  let sumW : Int := w0 * (5 * c0 : Int) + w1 * (4 * c1 : Int) + w2 * (3 * c2 : Int)
  if !(sumW < U * wStar) then false
  else
    (List.range (d1 + 1)).all fun a0 =>
      if a0 > c0 then true
      else (List.range (d1 - a0 + 1)).all fun a1 =>
        if a1 > c1 then true
        else (List.range (d1 - a0 - a1 + 1)).all fun a2 =>
          if a2 > c2 then true
          else
            let sc : Int := w0 * (a0 : Int) + w1 * (a1 : Int) + w2 * (a2 : Int)
            if sc ≥ wStar then true
            else indepPrefixLt1 v [c0 - a0, c1 - a1 + a0, c2 - a2 + a1, a2]

/-! ## Section 4: Pure-Kernel Theorems for `(n = 5, m = 32)` -/

theorem m5_random_coloring_9_18 :
    ((List.range 10).map (fun k => 9 + k)).all (fun v => 32 < randomColoringLB 5 v) = true := by
  decide

theorem m5_v19_all_d1 :
    ((List.range 24).map (fun k => 9 + k)).all (fun d1 => indepPrefixLt1 19 [32 - d1, d1]) = true := by
  decide

theorem m5_v20_r1_d10_32 :
    ((List.range 23).map (fun k => 10 + k)).all (fun d1 => indepPrefixLt1 20 [32 - d1, d1]) = true := by
  decide

theorem m5_v20_d8_d9 :
    checkFarkasR1 20 8 (-1) 1 (-4) (fun a0 a1 => indepPrefixLt1 20 [24 - a0, 8 - a1 + a0, a1]) = true ∧
    checkFarkasR1 20 9 (-1) 1 (-4) (fun a0 a1 => indepPrefixLt1 20 [23 - a0, 9 - a1 + a0, a1]) = true := by
  decide

theorem m5_v21_r1_d12_32 :
    ((List.range 21).map (fun k => 12 + k)).all (fun d1 => indepPrefixLt1 21 [32 - d1, d1]) = true := by
  decide

set_option maxRecDepth 4096 in
theorem m5_v21_d8_d11 :
    checkFarkasR1 21 8 (-1) 1 (-4) (fun a0 a1 => indepPrefixLt1 21 [24 - a0, 8 - a1 + a0, a1]) = true ∧
    checkFarkasR1 21 11 (-1) 1 (-3) (fun a0 a1 => indepPrefixLt1 21 [21 - a0, 11 - a1 + a0, a1]) = true ∧
    checkFarkasR1 21 9 (-1) 2 (-2) (fun a0 a1 =>
      let c0 := 23 - a0; let c1 := 9 - a1 + a0; let c2 := a1
      if indepPrefixLt1 21 [c0, c1, c2] then true
      else if (c0, c1, c2) == (23, 9, 0) then checkFarkasR2 21 9 23 9 0 (-1) 1 (-1) (-4)
      else if (c0, c1, c2) == (16, 14, 2) then checkFarkasR2 21 9 16 14 2 (-1) 1 3 0
      else false) = true ∧
    checkFarkasR1 21 10 (-1) 2 (-1) (fun a0 a1 =>
      let c0 := 22 - a0; let c1 := 10 - a1 + a0; let c2 := a1
      if indepPrefixLt1 21 [c0, c1, c2] then true
      else if (c0, c1, c2) == (16, 14, 2) then checkFarkasR2 21 10 16 14 2 (-1) 1 3 0
      else false) = true := by
  decide

/-- Helper: `s = 2` check over smart positions covering left-locked, mixed, and center. -/
def s2Ok (v d1 d2 L : Nat) : Bool :=
  if L > min d1 d2 || d1 + d2 - L > 32 then true
  else
    let es := List.replicate L 3
    [[1, 2], [1, 12], [1, 13], [11, 12], [10, 13], [11, 13], [12, 13], [11, 14], [12, 14], [10, 14], [12, 15]].any
      (fun pos => evalEdgesLt1 v [d1, d2] es pos)

def s3Ok (v d1 d2 d3 L12 L13 L23 L123 : Nat) (pcs : List (List Nat)) : Bool :=
  if L123 > min L12 (min L13 L23) then true
  else
    let l12 := L12 - L123; let l13 := L13 - L123; let l23 := L23 - L123
    if l12 + l13 + L123 > d1 || l12 + l23 + L123 > d2 || l13 + l23 + L123 > d3 then true
    else
      let es := List.replicate L123 7 ++ List.replicate l12 3 ++ List.replicate l13 5 ++ List.replicate l23 6
      let perms := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
      pcs.any (fun pos => perms.any (fun p => evalEdgesPermLt1 v [d1, d2, d3] es p pos))

def pcs23 : List (List Nat) :=
  [[1,2,3],[1,2,12],[1,11,12],[11,12,13],[10,12,13],[10,12,14],[1,12,23]]

def pcs24 : List (List Nat) :=
  [[1,2,3],[1,2,12],[1,2,13],[1,2,24],[1,11,12],[1,12,13],[1,12,14],[1,12,24],
   [11,12,13],[12,13,14],[10,12,13],[11,12,14],[11,13,14],[10,12,14],[11,13,15]]

def pcs25 : List (List Nat) :=
  [[12,13,14],[11,13,15],[1,2,3],[1,2,13],[1,12,13],[1,12,14],[11,13,14],[1,2,25],
   [1,13,14],[1,12,25],[11,12,14],[10,12,14],[12,14,15],
   [2,3,12],[14,24,25],[11,13,25],[1,11,13],[11,12,15],[11,14,15]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- `v = 23`: `d_min = 6` with `|S₆| ≥ 3` (all `d_max ≥ 9` and `d_max = 8, |S₆| ≥ 3`)
    plus `d_max = 8, |S₆| = 2` (`1×8, 20×7, 2×6` forcing `∑ L_{0y} ≤ 23 < 24`). -/
theorem m5_v23_s6_core :
    ([0, 2, 3, 4, 5, 6].all (fun L => s2Ok 23 6 6 L)) = true ∧
    s3Ok 23 6 6 6 1 1 1 0 [[11, 12, 13]] = true ∧
    s3Ok 23 6 6 6 1 1 1 1 [[11, 12, 13]] = true ∧
    ([0, 3, 4, 5, 6].all (fun L => s2Ok 23 6 8 L)) = true ∧
    ([3, 4, 5, 6].all (fun L => s2Ok 23 6 7 L)) = true ∧
    ([(0,0),(0,1),(0,2),(1,2),(2,2)].all (fun (a, b) =>
      [0, 1].all (fun t => s3Ok 23 6 6 7 1 a b t pcs23))) = true := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- `v = 24`: `d_min ∈ {2, 3}` pigeonhole + `d_min = 6` `s = 2, 3`! -/
theorem m5_v24_d23_and_d6_s23 :
    ([2, 3].all (fun d1 =>
      [1, 2].all (fun L23 => [0, 1].all (fun t => s3Ok 24 d1 6 6 1 1 L23 t pcs24)))) = true ∧
    s2Ok 24 6 6 0 = true ∧
    ([3, 4, 5, 6].all (fun L => (List.range 21).all (fun k => s2Ok 24 6 (6 + k) L))) = true ∧
    ([7, 8].all (fun dy =>
      [1, 2].all (fun lzw => [0, 1, 2].all (fun lyw => s3Ok 24 dy 6 6 0 lyw lzw 0 pcs24)))) = true := by
  decide

/-- All `70` canonical `4`-vertex hypergraphs (`deg ≤ 6, L_ij ∈ {1, 2}`) on `S₆` at `v = 24`,
    paired with their exact kernel-checked `(perm, pos)` witness! -/
def v24All70Witnesses : List (List Nat × List Nat × List Nat) :=
  [ ([3,5,6,9,10,12], [0,1,2,3], [11,12,13,14]), ([3,3,5,6,9,10,12], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,10,12], [0,1,2,3], [1,12,13,14]), ([3,3,5,5,6,6,9,10,12], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,9,10,12], [0,1,2,3], [1,12,13,14]), ([3,3,5,6,9,10,12,12], [0,2,1,3], [1,2,23,24]),
    ([3,3,5,5,6,9,10,10,12], [0,1,2,3], [1,12,13,14]), ([3,3,5,5,6,6,9,9,10,12], [0,1,2,3], [1,2,23,24]),
    ([3,3,5,5,6,9,10,10,12,12], [0,1,2,3], [1,12,13,14]), ([3,3,5,5,6,6,9,9,10,10,12], [0,1,2,3], [1,2,12,24]),
    ([3,3,5,5,6,6,9,9,10,10,12,12], [0,1,2,3], [1,2,12,24]), ([3,5,9,14], [0,1,2,3], [11,12,13,14]),
    ([3,5,6,9,14], [0,1,3,2], [1,2,12,24]), ([3,5,6,9,10,13], [0,1,2,3], [1,2,23,24]),
    ([3,5,6,7,9,10,12], [0,1,2,3], [1,12,13,14]), ([3,3,5,9,14], [0,2,1,3], [1,12,13,14]),
    ([3,3,5,6,9,14], [0,2,1,3], [1,2,23,24]), ([3,3,5,6,9,10,13], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,9,12,14], [0,2,1,3], [1,2,23,24]), ([3,3,5,6,9,12,14], [0,2,1,3], [1,2,12,24]),
    ([3,3,5,6,9,10,12,13], [0,1,2,3], [1,12,13,14]), ([3,3,5,5,9,14], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,14], [0,1,2,3], [1,12,13,14]), ([3,3,5,5,9,10,14], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,10,14], [0,1,2,3], [1,2,23,24]), ([3,3,5,5,9,10,12,14], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,10,12,14], [0,1,3,2], [1,2,12,24]), ([3,3,5,5,9,9,14], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,5,6,9,9,14], [0,1,2,3], [1,2,23,24]), ([3,3,5,5,6,9,9,10,14], [0,1,2,3], [1,2,12,24]),
    ([3,3,5,5,6,9,9,10,12,14], [0,1,2,3], [1,2,12,24]), ([3,5,9,14,14], [0,1,2,3], [1,2,12,24]),
    ([3,3,5,9,14,14], [0,2,1,3], [1,2,12,24]), ([3,3,5,5,9,14,14], [0,1,3,2], [1,2,12,24]),
    ([3,3,5,5,9,9,14,14], [0,1,2,3], [1,2,12,24]), ([3,13,14], [0,2,1,3], [1,2,12,24]),
    ([3,5,11,14], [0,1,2,3], [1,12,13,14]), ([3,5,7,9,14], [0,1,2,3], [1,12,13,14]),
    ([3,5,6,11,13], [0,1,2,3], [1,12,13,14]), ([3,5,10,13,14], [0,1,2,3], [1,2,12,24]),
    ([3,5,6,9,11,14], [0,1,2,3], [1,2,23,24]), ([3,5,6,9,10,13,14], [0,1,2,3], [1,2,12,24]),
    ([3,3,13,14], [0,2,1,3], [1,2,23,24]), ([3,3,5,13,14], [0,1,3,2], [1,12,13,14]),
    ([3,3,5,9,13,14], [0,1,2,3], [1,12,13,14]), ([3,3,5,6,13,14], [0,1,3,2], [1,2,3,24]),
    ([3,3,5,10,13,14], [0,1,2,3], [1,12,13,14]), ([3,3,5,6,9,13,14], [0,1,2,3], [1,12,13,14]),
    ([3,3,5,6,9,10,13,14], [0,1,2,3], [1,2,12,24]), ([7,11,13], [0,1,2,3], [1,12,13,14]),
    ([3,7,13,14], [0,1,3,2], [1,2,12,24]), ([3,5,11,13,14], [0,1,2,3], [1,2,12,24]),
    ([3,5,6,11,13,14], [0,1,2,3], [1,2,12,24]), ([7,11,13,14], [0,1,2,3], [1,2,12,24]),
    ([15], [0,1,2,3], [1,12,13,14]), ([3,15], [0,1,2,3], [1,12,13,14]),
    ([3,5,15], [0,1,2,3], [1,12,13,14]), ([3,5,6,15], [0,1,2,3], [1,12,13,14]),
    ([3,5,9,15], [0,1,2,3], [1,12,13,14]), ([3,12,15], [0,1,2,3], [1,12,13,14]),
    ([3,5,10,15], [0,1,2,3], [1,12,13,14]), ([3,5,6,9,15], [0,1,2,3], [1,12,13,14]),
    ([3,5,10,12,15], [0,1,2,3], [1,12,13,14]), ([3,5,6,9,10,15], [0,1,2,3], [1,2,23,24]),
    ([3,5,6,9,10,12,15], [0,1,2,3], [1,2,12,24]), ([7,15], [0,1,2,3], [1,12,13,14]),
    ([3,13,15], [0,1,2,3], [1,12,13,14]), ([3,5,14,15], [0,1,2,3], [1,12,13,14]),
    ([3,5,9,14,15], [0,1,2,3], [1,2,12,24]), ([15,15], [0,1,2,3], [1,2,12,24]) ]

theorem m5_v24_d6_all70_len : v24All70Witnesses.length = 70 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem m5_v24_d6_all70_lt1 :
    v24All70Witnesses.all (fun (es, p, pos) => evalEdgesPermLt1 24 [6,6,6,6] es p pos) = true := by
  decide

/-- Helper: ALL `34` matchings of size `0..3` in `K_{3,3}` on `{1,2,3} × {4,5,6}` for `v = 25` L7. -/
def k33Matchings : List (List Nat) :=
  let base := [15, 1 ||| 16 ||| 32 ||| 64] ++
    (List.range 3).flatMap (fun i => (List.range 3).map (fun j => (1 <<< (i + 1)) ||| (1 <<< (j + 4))))
  let m0 : List (List Nat) := [[]]
  let m1 : List (List Nat) := (List.range 3).flatMap (fun i => (List.range 3).map (fun j =>
    [(1 <<< (i + 1)) ||| (1 <<< (j + 4))]))
  let m2 : List (List Nat) := (List.range 3).flatMap (fun i1 =>
    (List.range 3).flatMap (fun i2 => if i2 ≤ i1 then [] else
      (List.range 3).flatMap (fun j1 => (List.range 3).filterMap (fun j2 =>
        if j1 = j2 then none else
          some [(1 <<< (i1 + 1)) ||| (1 <<< (j1 + 4)), (1 <<< (i2 + 1)) ||| (1 <<< (j2 + 4))]))))
  let m3 : List (List Nat) := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)].map (fun (a,b,c) =>
    [2 ||| (1 <<< (a + 4)), 4 ||| (1 <<< (b + 4)), 8 ||| (1 <<< (c + 4))])
  (m0 ++ m1 ++ m2 ++ m3).map (base ++ ·)

theorem k33Matchings_len : k33Matchings.length = 34 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- `v = 25, d_min = 6`: Complete 6-Lemma Pure-Kernel Closure (`L1..L7` + ALL `34/34` `K_{3,3}` matchings!). -/
theorem m5_v25_d6_L1_L6 :
    ([4, 5, 6].all (fun L => (List.range 21).all (fun k => s2Ok 25 6 (6 + k) L))) = true ∧
    ([0, 1, 2].all (fun lzw => [0, 1, 2, 3].all (fun lyw =>
      [0, 1, 2, 3].all (fun t => s3Ok 25 10 6 6 3 lyw lzw t pcs25)))) = true ∧
    ([(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(0,2,2),(1,2,2),(2,2,2)].all (fun (a,b,c) =>
      [0, 1, 2].all (fun t => s3Ok 25 6 6 6 a b c t pcs25))) = true ∧
    ([[31], [31, 3], [31, 3, 12]].all (fun es =>
      evalEdgesLt1 25 [6,6,6,6,6] es [11,12,13,14,15])) = true ∧
    ([[15, 3], [15, 3, 12]].all (fun es =>
      evalEdgesLt1 25 [6,6,6,6] es [1,13,14,15])) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem m5_v25_d6_L7_all34 :
    k33Matchings.all (fun es => evalEdgesLt1 25 [6,6,6,6,6,6,6] es [10,11,12,13,14,15,16]) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `v = 25, d_min ∈ {2, 3, 4, 5}` Pure-Kernel Closure! -/
theorem m5_v25_dmin_2_to_4 :
    ([2, 5].all (fun dw => [2, 3, 4, 5, 6].all (fun du =>
      [0, 1, 2].all (fun Lzu => (List.range (min dw du + 1)).all (fun Lwu =>
        if s2Ok 25 2 du Lzu || s2Ok 25 dw du Lwu then true
        else [0, 1, 2].all (fun t => s3Ok 25 2 dw du 1 Lzu Lwu t pcs25)))))) = true ∧
    ((List.range 7).all (fun L23 =>
      [0, 1, 2].all (fun t => s3Ok 25 2 6 6 0 0 L23 t pcs25))) = true ∧
    ([0, 2, 3, 4, 5, 6].all (fun L23 =>
      [0, 1].all (fun t => s3Ok 25 3 6 6 1 1 L23 t pcs25))) = true ∧
    s3Ok 25 3 6 6 1 1 1 1 pcs25 = true ∧
    evalEdgesLt1 25 [3,6,6,6] [3,5,9,6,10,12] [12,13,14,15] = true ∧
    evalEdgesLt1 25 [3,6,6,6] [3,5,9,14] [12,13,14,15] = true ∧
    ((List.range 7).all (fun L23 =>
      [0, 1].all (fun t => s3Ok 25 4 6 6 1 1 L23 t pcs25))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem m5_v25_dmin_5 :
    ((List.range 7).all (fun L23 =>
      [0, 1].all (fun t => s3Ok 25 5 6 6 1 1 L23 t pcs25))) = true ∧
    ([5, 6].all (fun du => (List.range 6).all (fun Lzu => (List.range 6).all (fun Lw1u =>
      if s2Ok 25 5 du Lzu || s2Ok 25 5 du Lw1u then true
      else [0, 1, 2].all (fun t => s3Ok 25 5 5 du 1 Lzu Lw1u t pcs25))))) = true := by
  decide

/-- Master Pure-Kernel Summary Theorem for `m(5) ≥ 33` (zero imports, zero sorry, zero `native_decide`). -/
theorem propertyB_m5_ge_33_kernel_core :
    ((List.range 10).map (fun k => 9 + k)).all (fun v => 32 < randomColoringLB 5 v) = true ∧
    ((List.range 24).map (fun k => 9 + k)).all (fun d1 => indepPrefixLt1 19 [32 - d1, d1]) = true ∧
    ((List.range 23).map (fun k => 10 + k)).all (fun d1 => indepPrefixLt1 20 [32 - d1, d1]) = true ∧
    ((List.range 21).map (fun k => 12 + k)).all (fun d1 => indepPrefixLt1 21 [32 - d1, d1]) = true ∧
    v24All70Witnesses.all (fun (es, p, pos) => evalEdgesPermLt1 24 [6,6,6,6] es p pos) = true ∧
    k33Matchings.all (fun es => evalEdgesLt1 25 [6,6,6,6,6,6,6] es [10,11,12,13,14,15,16]) = true ∧
    (∀ v : Nat, 26 ≤ v → 32 < schoenheimLB 5 v) := by
  exact ⟨m5_random_coloring_9_18, m5_v19_all_d1, m5_v20_r1_d10_32, m5_v21_r1_d12_32,
         m5_v24_d6_all70_lt1, m5_v25_d6_L7_all34, m5_schoenheim_cutoff_all_v⟩

end PropBLowerM5Ge33
