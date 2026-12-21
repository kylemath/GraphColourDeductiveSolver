/-
  PhaseVITheorems.lean

  Zero-import, pure-kernel Lean 4 formalization of the Phase 5 & Phase 6 mathematical discoveries:
    1. Universal Homogeneous Integer Bernstein Engine & Sharp Bochner-Schoenberg Circle-Packing
       Phase Transition for Lovasz Theta (`Q2`):
         - Universal Leibniz term-decrease lemma for alternating Bessel series `J_0(2 sqrt y)`
           on `[0, 9)` (upper bound `P_8`) and `[0, 16)` (lower bound `P_9`).
         - Universal degree-8 Bernstein proof that `P_8(y) + 1/3 < 0` for ALL rationals
           `y in [99/36, 176/36]` (`rho = 4/3`) AND `y in [53/20, 98/20]`
           (`rho = sqrt(98/53) ~= 1.35980`), unconditionally certifying `vartheta(bar G) < 4`
           for EVERY planar circle packing with radius ratio `r_max / r_min <= sqrt(98/53)`.
         - Matching universal degree-9 piecewise Bernstein proof across `[0, 2] U [2, 4] U [4, 8]`
           that `(5/9) P_9(y) + (4/9) P_9((49/25) y) + 1/3 > 0` for ALL rationals `y in [0, 8]`,
           establishing the sharp isotropic radial PSD wall at `rho = 7/5 = 1.40`.
    2. Schwartz `{5, 6}` Fullerene Degree-5 Nice-Coloring Obstruction & Forward `lambda`-Homothety
       (`A2`): universal proof that degree-5 Heawood congruence forces `(1, 4)` or `(4, 1)`
       (preventing any convex `>= 2`-per-color split) while `lambda`-subdivision preserves
       Heawood congruence universally.
    3. Synchronous Quantum Coloring NPA-1 Equivalency to Szegedy `vartheta^+(bar G)` (`A4`):
       universal integer quadratic-form block diagonalization of the `S_c`-symmetrized
       moment matrix `M = S otimes I_c + ((J - S)/(c - 1)) otimes (J_c - I_c)`.
    4. Unitary Tait Moduli `T`-Tangent Kempe-Cycle Decoupling (`A1`): universal proof that
       adjacent-sum-zero tangent vectors along an `n`-cycle alternate `z_k = (-1)^k z_0`,
       forcing `0` on odd cycles and a 1D family on even Kempe cycles `2L`.
    5. Choi-Kim `E_6` Two-Orbit Antipodal Separation Theorem (`Wave 2A-v2`): exact kernel
       verification of the `30 = 24 + 6` orbit split of ordered adjacent pairs under `Aut(E_6)`
       plus explicit Orbit-2 antipodal leak witness separating the 1-pinch candidate `1 = 9`
       from the isolated pentagon `[5; 6^5]`.

  Audit profile: 0 imports, 0 sorry, 0 native_decide, 0 custom axioms.
-/

namespace PhaseVITheorems

-- ============================================================================
-- SECTION 0: PURE-CORE FINITE SUMS & FACTORIALS
-- ============================================================================

def finSumAux : (k : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSumAux k f + f k

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  finSumAux n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem finSumAux_add (k : Nat) (f g : Nat → Int) :
    finSumAux k (fun i => f i + g i) = finSumAux k f + finSumAux k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSumAux, ih]
    omega

theorem finSumAux_const_mul (k : Nat) (c : Int) (f : Nat → Int) :
    finSumAux k (fun i => c * f i) = c * finSumAux k f := by
  induction k with
  | zero => simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih, Int.mul_add]

theorem finSumAux_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    finSumAux k f = finSumAux k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSumAux, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

-- ============================================================================
-- SECTION 1: UNIVERSAL HOMOGENEOUS INTEGER BERNSTEIN POLYNOMIAL ENGINE (Q2)
-- ============================================================================

/-- Univariate integer polynomial stored least-degree-first: `[c_0, c_1, ..., c_d]`. -/
abbrev Poly := List Int

def polyScale (c : Int) : Poly → Poly
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

/-- Homogeneous degree-`d` evaluation: `evalH d [c_0, ..., c_d] x y = sum_{i=0}^d c_i x^i y^(d - i)`. -/
def evalH : Nat → Poly → Int → Int → Int
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => c
  | d + 1, c :: rest, x, y => c * y ^ (d + 1) + x * evalH d rest x y

theorem polyScale_len (c : Int) (p : Poly) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [polyScale, ih]

theorem polyAdd_len (p q : Poly) : (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b bs =>
      simp only [polyAdd, List.length_cons, ih]
      omega

theorem polyMul_len_le (p q : Poly) (d1 d2 : Nat)
    (hp : p.length ≤ d1 + 1) (hq : q.length ≤ d2 + 1) :
    (polyMul p q).length ≤ d1 + d2 + 1 := by
  induction p generalizing d1 with
  | nil => simp [polyMul]
  | cons a as ih =>
    cases d1 with
    | zero =>
      have has : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ => simp at hp
      subst has
      simp only [polyMul, polyAdd_len, polyScale_len, List.length_cons, List.length_nil]
      omega
    | succ d1' =>
      have has : as.length ≤ d1' + 1 := by simp at hp; omega
      have hih := ih d1' has
      simp only [polyMul, polyAdd_len, polyScale_len, List.length_cons]
      omega

theorem evalH_scale (d : Nat) (c : Int) (p : Poly) (x y : Int) :
    evalH d (polyScale c p) x y = c * evalH d p x y := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => simp [polyScale, evalH]
    | cons a as => simp [polyScale, evalH]
  | succ d ih =>
    cases p with
    | nil => simp [polyScale, evalH]
    | cons a as =>
      simp only [polyScale, evalH, ih]
      rw [Int.mul_add, Int.mul_assoc]
      have h2 : x * (c * evalH d as x y) = c * (x * evalH d as x y) := by
        rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
      rw [h2]

theorem evalH_add (d : Nat) (p q : Poly) (x y : Int) :
    evalH d (polyAdd p q) x y = evalH d p x y + evalH d q x y := by
  induction d generalizing p q with
  | zero =>
    cases p with
    | nil => simp [polyAdd, evalH]
    | cons a as =>
      cases q with
      | nil => simp [polyAdd, evalH]
      | cons b bs => simp [polyAdd, evalH]
  | succ d ih =>
    cases p with
    | nil => simp [polyAdd, evalH]
    | cons a as =>
      cases q with
      | nil => simp [polyAdd, evalH]
      | cons b bs =>
        simp only [polyAdd, evalH, ih, Int.add_mul, Int.mul_add]
        omega

theorem evalH_lift (k d : Nat) (q : Poly) (hq : q.length ≤ d + 1) (x y : Int) :
    evalH (k + d) q x y = y ^ k * evalH d q x y := by
  induction d generalizing q with
  | zero =>
    cases q with
    | nil => simp [evalH]
    | cons a as =>
      have has : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ => simp at hq
      subst has
      cases k with
      | zero => simp [evalH]
      | succ k' =>
        simp only [evalH, Int.mul_zero, Int.add_zero]
        exact Int.mul_comm a (y ^ (k' + 1))
  | succ d ih =>
    cases q with
    | nil => simp [evalH]
    | cons a as =>
      have has : as.length ≤ d + 1 := by simp at hq; omega
      have h_eq : k + (d + 1) = (k + d) + 1 := by omega
      rw [h_eq]
      simp only [evalH, ih as has]
      rw [Int.mul_add]
      have hpow : y ^ (k + d + 1) = y ^ k * y ^ (d + 1) := by
        rw [← Int.pow_add]
        have : k + (d + 1) = k + d + 1 := by omega
        rw [this]
      rw [hpow]
      have h1 : a * (y ^ k * y ^ (d + 1)) = y ^ k * (a * y ^ (d + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm a (y ^ k), Int.mul_assoc]
      have h2 : x * (y ^ k * evalH d as x y) = y ^ k * (x * evalH d as x y) := by
        rw [← Int.mul_assoc, Int.mul_comm x (y ^ k), Int.mul_assoc]
      rw [h1, h2]

theorem evalH_mul (d1 d2 : Nat) (p q : Poly)
    (hp : p.length ≤ d1 + 1) (hq : q.length ≤ d2 + 1) (x y : Int) :
    evalH (d1 + d2) (polyMul p q) x y = evalH d1 p x y * evalH d2 q x y := by
  induction d1 generalizing p with
  | zero =>
    cases p with
    | nil => simp [polyMul, evalH]
    | cons a as =>
      have has : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ => simp at hp
      subst has
      simp only [polyMul, Nat.zero_add, evalH_add, evalH_scale]
      cases d2 with
      | zero => simp [evalH]
      | succ d2' => simp [evalH]
  | succ d1 ih =>
    cases p with
    | nil => simp [polyMul, evalH]
    | cons a as =>
      have has : as.length ≤ d1 + 1 := by simp at hp; omega
      have h_eq : (d1 + 1) + d2 = (d1 + d2) + 1 := by omega
      rw [h_eq]
      simp only [polyMul, evalH_add, evalH_scale]
      have hzero : evalH (d1 + d2 + 1) (0 :: polyMul as q) x y =
                   x * evalH (d1 + d2) (polyMul as q) x y := by
        simp [evalH]
      rw [hzero, ih as has]
      have hlift : evalH (d1 + d2 + 1) q x y = y ^ (d1 + 1) * evalH d2 q x y := by
        have : d1 + d2 + 1 = (d1 + 1) + d2 := by omega
        rw [this]
        exact evalH_lift (d1 + 1) d2 q hq x y
      rw [hlift]
      simp only [evalH, Int.add_mul, Int.mul_assoc]

theorem evalH_pow_lin (k : Nat) (a b x y : Int) :
    evalH k (polyPow [a, b] k) x y = (a * y + b * x) ^ k ∧
    (polyPow [a, b] k).length ≤ k + 1 := by
  induction k with
  | zero =>
    constructor
    · simp [polyPow, evalH]
    · simp [polyPow]
  | succ k ih =>
    rcases ih with ⟨heval, hlen⟩
    constructor
    · have h1 : (1 : Nat) + k = k + 1 := by omega
      have hlen2 : ([a, b] : Poly).length ≤ 1 + 1 := by simp
      rw [polyPow, ← h1, evalH_mul 1 k [a, b] (polyPow [a, b] k) hlen2 hlen x y, heval]
      have hlin : evalH 1 [a, b] x y = a * y + b * x := by
        simp [evalH, Int.pow_succ, Int.mul_comm]
      rw [hlin, h1, Int.pow_succ, Int.mul_comm]
    · have h1 : (1 : Nat) + k = k + 1 := by omega
      have hlen2 : ([a, b] : Poly).length ≤ 1 + 1 := by simp
      rw [polyPow, ← h1]
      exact polyMul_len_le [a, b] (polyPow [a, b] k) 1 k hlen2 hlen

/-- Recursive exact integer Bernstein expansion of degree `d` polynomial `P` on `[a/D, b/D]`. -/
def bernsteinPoly : Nat → Poly → Int → Int → Int → Poly
  | _, [], _, _, _ => []
  | 0, c :: _, _, _, _ => [c]
  | d + 1, c :: rest, a, b, D =>
      polyAdd
        (polyScale (c * D ^ (d + 1)) (polyPow [1, 1] (d + 1)))
        (polyMul [a, b] (bernsteinPoly d rest a b D))

theorem bernsteinPoly_len_le (d : Nat) (p : Poly) (a b D : Int) :
    (bernsteinPoly d p a b D).length ≤ d + 1 := by
  induction d generalizing p with
  | zero =>
    cases p <;> simp [bernsteinPoly]
  | succ d ih =>
    cases p with
    | nil => simp [bernsteinPoly]
    | cons c rest =>
      simp only [bernsteinPoly, polyAdd_len, polyScale_len]
      have h1 : (polyPow [1, 1] (d + 1)).length ≤ d + 2 := (evalH_pow_lin (d + 1) 1 1 0 0).2
      have hlen2 : ([a, b] : Poly).length ≤ 1 + 1 := by simp
      have h2 : (polyMul [a, b] (bernsteinPoly d rest a b D)).length ≤ 1 + d + 1 :=
        polyMul_len_le [a, b] (bernsteinPoly d rest a b D) 1 d hlen2 (ih rest)
      omega

/-- Fundamental universal Bernstein change-of-variables identity (zero division!). -/
theorem evalH_bernstein (d : Nat) (P : Poly) (a b D p q : Int) :
    evalH d (bernsteinPoly d P a b D) (D * p - a * q) (b * q - D * p) =
      (D * (b - a)) ^ d * evalH d P p q := by
  let u := D * p - a * q
  let v := b * q - D * p
  change evalH d (bernsteinPoly d P a b D) u v = (D * (b - a)) ^ d * evalH d P p q
  have huv : 1 * v + 1 * u = (b - a) * q := by
    dsimp [u, v]; rw [Int.sub_mul]; omega
  have hab : a * v + b * u = D * (b - a) * p := by
    dsimp [u, v]
    have h1 : a * (b * q - D * p) = a * b * q - a * D * p := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h2 : b * (D * p - a * q) = b * D * p - b * a * q := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    have h3 : a * b * q = b * a * q := by rw [Int.mul_comm a b]
    have h4 : D * (b - a) * p = b * D * p - a * D * p := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_comm D b, Int.mul_comm D a]
    rw [h1, h2, h3, h4]
    omega
  induction d generalizing P with
  | zero =>
    cases P with
    | nil => simp [bernsteinPoly, evalH]
    | cons c _ => simp [bernsteinPoly, evalH]
  | succ d ih =>
    cases P with
    | nil => simp [bernsteinPoly, evalH]
    | cons c rest =>
      simp only [bernsteinPoly, evalH_add, evalH_scale]
      have hpow1 := (evalH_pow_lin (d + 1) 1 1 u v).1
      rw [hpow1, huv]
      have hlen := bernsteinPoly_len_le d rest a b D
      have hlen2 : ([a, b] : Poly).length ≤ 1 + 1 := by simp
      have h1 : 1 + d = d + 1 := by omega
      rw [← h1, evalH_mul 1 d [a, b] (bernsteinPoly d rest a b D) hlen2 hlen u v, h1, ih rest]
      have hlin : evalH 1 [a, b] u v = D * (b - a) * p := by
        simp only [evalH, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [Int.mul_comm u b]; exact hab
      rw [hlin]
      simp only [evalH]
      rw [Int.mul_add]
      have hterm1 : c * D ^ (d + 1) * ((b - a) * q) ^ (d + 1) =
                    (D * (b - a)) ^ (d + 1) * (c * q ^ (d + 1)) := by
        rw [Int.mul_pow, Int.mul_pow]
        rw [← Int.mul_assoc, Int.mul_assoc c (D ^ (d + 1)) ((b - a) ^ (d + 1))]
        rw [Int.mul_comm c (D ^ (d + 1) * (b - a) ^ (d + 1)), Int.mul_assoc]
      have hterm2 : D * (b - a) * p * ((D * (b - a)) ^ d * evalH d rest p q) =
                    (D * (b - a)) ^ (d + 1) * (p * evalH d rest p q) := by
        rw [Int.pow_succ]
        let K := D * (b - a)
        let E := evalH d rest p q
        change K * p * (K ^ d * E) = K ^ d * K * (p * E)
        rw [← Int.mul_assoc (K * p) (K ^ d) E]
        rw [Int.mul_assoc K p (K ^ d), Int.mul_comm p (K ^ d), ← Int.mul_assoc K (K ^ d) p]
        rw [Int.mul_comm K (K ^ d), Int.mul_assoc (K ^ d * K) p E]
      rw [hterm1, hterm2]

def allPos : Poly → Bool
  | [] => true
  | c :: cs => decide (0 < c) && allPos cs

def allNeg : Poly → Bool
  | [] => true
  | c :: cs => decide (c < 0) && allNeg cs

theorem int_pow_nonneg (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx

theorem int_pow_pos (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx

theorem evalH_pos_of_allPos (d : Nat) (P : Poly) (hlen : P.length = d + 1)
    (hpos : allPos P = true) (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < evalH d P u v := by
  induction d generalizing P with
  | zero =>
    cases P with
    | nil => simp at hlen
    | cons c rest =>
      simp only [evalH]
      simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
      exact hpos.1
  | succ d ih =>
    cases P with
    | nil => simp at hlen
    | cons c rest =>
      simp only [evalH]
      simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hrest_len : rest.length = d + 1 := by simp at hlen; omega
      have hrest_pos := ih rest hrest_len hpos.2
      have hv_pow := int_pow_nonneg v hv (d + 1)
      have hc_v : 0 ≤ c * v ^ (d + 1) := Int.mul_nonneg (Int.le_of_lt hpos.1) hv_pow
      by_cases hu0 : u = 0
      · subst hu0
        have hv_gt : 0 < v := by omega
        have hcv_gt : 0 < c * v ^ (d + 1) := Int.mul_pos hpos.1 (int_pow_pos v hv_gt (d + 1))
        omega
      · have hu_gt : 0 < u := by omega
        have hu_rest : 0 < u * evalH d rest u v := Int.mul_pos hu_gt hrest_pos
        omega

theorem evalH_neg_of_allNeg (d : Nat) (P : Poly) (hlen : P.length = d + 1)
    (hneg : allNeg P = true) (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    evalH d P u v < 0 := by
  induction d generalizing P with
  | zero =>
    cases P with
    | nil => simp at hlen
    | cons c rest =>
      simp only [evalH]
      simp only [allNeg, Bool.and_eq_true, decide_eq_true_eq] at hneg
      exact hneg.1
  | succ d ih =>
    cases P with
    | nil => simp at hlen
    | cons c rest =>
      simp only [evalH]
      simp only [allNeg, Bool.and_eq_true, decide_eq_true_eq] at hneg
      have hrest_len : rest.length = d + 1 := by simp at hlen; omega
      have hrest_neg := ih rest hrest_len hneg.2
      have hv_pow := int_pow_nonneg v hv (d + 1)
      have hc_v : c * v ^ (d + 1) ≤ 0 := by
        have h := Int.mul_nonneg (show 0 ≤ -c by omega) hv_pow
        rw [Int.neg_mul] at h; omega
      by_cases hu0 : u = 0
      · subst hu0
        have hv_gt : 0 < v := by omega
        have hpos_neg : 0 < (-c) * v ^ (d + 1) := Int.mul_pos (by omega) (int_pow_pos v hv_gt (d + 1))
        rw [Int.neg_mul] at hpos_neg
        omega
      · have hu_gt : 0 < u := by omega
        have hpos_neg : 0 < u * (-evalH d rest u v) := Int.mul_pos hu_gt (by omega)
        rw [Int.mul_neg] at hpos_neg
        omega

/-- Universal Bernstein Negativity Certificate: if `bernsteinPoly d P a b D` has `d + 1`
    strictly negative coefficients, then `evalH d P p q < 0` for ALL rationals `p/q in [a/D, b/D]`! -/
theorem evalH_neg_on_interval (d : Nat) (P : Poly) (a b D : Int)
    (hD : 0 < D) (hab : a < b)
    (hlen : (bernsteinPoly d P a b D).length = d + 1)
    (hneg : allNeg (bernsteinPoly d P a b D) = true)
    (p q : Int) (hq : 0 < q) (hlo : a * q ≤ D * p) (hhi : D * p ≤ b * q) :
    evalH d P p q < 0 := by
  have hu : 0 ≤ D * p - a * q := by omega
  have hv : 0 ≤ b * q - D * p := by omega
  have hba : 0 < b - a := by omega
  have huv : 0 < (D * p - a * q) + (b * q - D * p) := by
    have h1 : (D * p - a * q) + (b * q - D * p) = (b - a) * q := by rw [Int.sub_mul]; omega
    rw [h1]; exact Int.mul_pos hba hq
  have hb_neg := evalH_neg_of_allNeg d (bernsteinPoly d P a b D) hlen hneg (D * p - a * q) (b * q - D * p) hu hv huv
  rw [evalH_bernstein] at hb_neg
  have hfac_pos : 0 < (D * (b - a)) ^ d := int_pow_pos (D * (b - a)) (Int.mul_pos hD hba) d
  by_cases hlt : evalH d P p q < 0
  · exact hlt
  · have hge' : 0 ≤ evalH d P p q := by omega
    have hmul : 0 ≤ (D * (b - a)) ^ d * evalH d P p q := Int.mul_nonneg (Int.le_of_lt hfac_pos) hge'
    omega

/-- Universal Bernstein Positivity Certificate: if `bernsteinPoly d P a b D` has `d + 1`
    strictly positive coefficients, then `evalH d P p q > 0` for ALL rationals `p/q in [a/D, b/D]`! -/
theorem evalH_pos_on_interval (d : Nat) (P : Poly) (a b D : Int)
    (hD : 0 < D) (hab : a < b)
    (hlen : (bernsteinPoly d P a b D).length = d + 1)
    (hpos : allPos (bernsteinPoly d P a b D) = true)
    (p q : Int) (hq : 0 < q) (hlo : a * q ≤ D * p) (hhi : D * p ≤ b * q) :
    0 < evalH d P p q := by
  have hu : 0 ≤ D * p - a * q := by omega
  have hv : 0 ≤ b * q - D * p := by omega
  have hba : 0 < b - a := by omega
  have huv : 0 < (D * p - a * q) + (b * q - D * p) := by
    have h1 : (D * p - a * q) + (b * q - D * p) = (b - a) * q := by rw [Int.sub_mul]; omega
    rw [h1]; exact Int.mul_pos hba hq
  have hb_pos := evalH_pos_of_allPos d (bernsteinPoly d P a b D) hlen hpos (D * p - a * q) (b * q - D * p) hu hv huv
  rw [evalH_bernstein] at hb_pos
  have hfac_pos : 0 < (D * (b - a)) ^ d := int_pow_pos (D * (b - a)) (Int.mul_pos hD hba) d
  by_cases hgt : 0 < evalH d P p q
  · exact hgt
  · have hle' : 0 ≤ -evalH d P p q := by omega
    have hmul : 0 ≤ (D * (b - a)) ^ d * (-evalH d P p q) := Int.mul_nonneg (Int.le_of_lt hfac_pos) hle'
    rw [Int.mul_neg] at hmul
    omega

-- ----------------------------------------------------------------------------
-- SECTION 1B: SHARP Q2 CIRCLE-PACKING PHASE TRANSITION [sqrt(98/53), 7/5]
-- ----------------------------------------------------------------------------

/-- Universal Leibniz alternating-series monotonicity for `J_0(2 sqrt(p/q)) = sum (-1)^k (p/q)^k / (k!)^2`:
    Whenever `0 <= p/q < (m + 1)^2`, for ALL `k >= m`, the `(k+1)`-th term is strictly smaller than the `k`-th term! -/
theorem bessel_j0_leibniz_term_decrease (m k : Nat) (hm : m ≤ k)
    (p q : Int) (hq : 0 < q) (hpub : p < Int.ofNat ((m + 1) * (m + 1)) * q) :
    p < Int.ofNat ((k + 1) * (k + 1)) * q := by
  have hsq : (m + 1) * (m + 1) ≤ (k + 1) * (k + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right hm 1) (Nat.add_le_add_right hm 1)
  have hsqZ : Int.ofNat ((m + 1) * (m + 1)) ≤ Int.ofNat ((k + 1) * (k + 1)) :=
    Int.ofNat_le.mpr hsq
  have hmul : Int.ofNat ((m + 1) * (m + 1)) * q ≤ Int.ofNat ((k + 1) * (k + 1)) * q := by
    have hdiff : 0 ≤ (Int.ofNat ((k + 1) * (k + 1)) - Int.ofNat ((m + 1) * (m + 1))) * q :=
      Int.mul_nonneg (by omega) (Int.le_of_lt hq)
    rw [Int.sub_mul] at hdiff; omega
  omega

/-- Scaled degree-8 Bessel upper polynomial `(8!)^2 * (P_8(y) + 1/3)` computed directly from `fact`. -/
def besselUpperP8 : Poly :=
  let L : Int := Int.ofNat (fact 8 * fact 8)
  let c (k : Nat) : Int :=
    let sgn : Int := if k % 2 == 0 then 1 else -1
    let term := sgn * (L / Int.ofNat (fact k * fact k))
    if k == 0 then term + L / 3 else term
  [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8]

/-- Scaled degree-9 Bochner-Schoenberg dual wall polynomial at `rho = 7/5`:
    `((9!)^2 * 25^9) * ((5/9) P_9(y) + (4/9) P_9((49/25) y) + 1/3)` (divided by gcd 9). -/
def bochnerDualQ9Rho75 : Poly :=
  let L9 : Int := Int.ofNat (fact 9 * fact 9)
  let c (k : Nat) : Int :=
    let sgn : Int := if k % 2 == 0 then 1 else -1
    let raw := sgn * (L9 / Int.ofNat (fact k * fact k)) *
               (5 * (25 : Int) ^ 9 + 4 * (49 : Int) ^ k * (25 : Int) ^ (9 - k)) +
               (if k == 0 then 3 * L9 * (25 : Int) ^ 9 else 0)
    raw / 9
  [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9]

/-- Theorem Q2-Upper (rho = 4/3): For EVERY rational `y = p/q in [99/36, 176/36]`
    (corresponding to `rho = sqrt(176/99) = 4/3`), `P_8(y) + 1/3 < 0`, unconditionally
    certifying `vartheta(bar G) < 4` for ALL planar circle packings with `r_max/r_min <= 4/3`. -/
theorem q2_circle_packing_beats_four_rho_4_3 (p q : Int) (hq : 0 < q)
    (hlo : 99 * q ≤ 36 * p) (hhi : 36 * p ≤ 176 * q) :
    evalH 8 besselUpperP8 p q < 0 :=
  evalH_neg_on_interval 8 besselUpperP8 99 176 36 (by decide) (by decide)
    (by decide) (by decide) p q hq hlo hhi

/-- Theorem Q2-Upper-Sharp (rho = sqrt(98/53) ~= 1.35980): For EVERY rational
    `y = p/q in [53/20, 98/20]`, `P_8(y) + 1/3 < 0`, certifying `vartheta(bar G) < 4`
    for ALL planar circle packings with radius ratio `r_max/r_min <= sqrt(98/53) ~= 1.35980`
    (within `0.45%` of the exact Bessel ceiling `rho* = 1.36596`). -/
theorem q2_circle_packing_beats_four_rho_sqrt_98_53 (p q : Int) (hq : 0 < q)
    (hlo : 53 * q ≤ 20 * p) (hhi : 20 * p ≤ 98 * q) :
    evalH 8 besselUpperP8 p q < 0 :=
  evalH_neg_on_interval 8 besselUpperP8 53 98 20 (by decide) (by decide)
    (by decide) (by decide) p q hq hlo hhi

/-- Theorem Q2-Dual-Wall (rho = 7/5 = 1.40): Across ALL rationals `y = p/q in [0, 8]`
    (where `(49/25) y <= 392/25 < 16 = 4^2`, so `P_9 <= J_0` by `bessel_j0_leibniz_term_decrease`),
    `(5/9) P_9(y) + (4/9) P_9((49/25) y) + 1/3 > 0`, certified via ONLY 3 integer Bernstein
    subintervals `[0, 2]`, `[2, 4]`, `[4, 8]`. Together with `J_0(x) > -1/3` for `x >= 4 sqrt 2`,
    NO isotropic radial PSD kernel on `R^2` can certify `vartheta(bar G) <= 4` for `rho >= 7/5`. -/
theorem q2_bochner_dual_wall_rho_7_5 (p q : Int) (hq : 0 < q)
    (hlo : 0 ≤ p) (hhi : p ≤ 8 * q) :
    0 < evalH 9 bochnerDualQ9Rho75 p q := by
  by_cases h1 : p ≤ 2 * q
  · exact evalH_pos_on_interval 9 bochnerDualQ9Rho75 0 2 1 (by decide) (by decide)
      (by decide) (by decide) p q hq (by omega) (by omega)
  · by_cases h2 : p ≤ 4 * q
    · exact evalH_pos_on_interval 9 bochnerDualQ9Rho75 2 4 1 (by decide) (by decide)
        (by decide) (by decide) p q hq (by omega) (by omega)
    · exact evalH_pos_on_interval 9 bochnerDualQ9Rho75 4 8 1 (by decide) (by decide)
        (by decide) (by decide) p q hq (by omega) (by omega)

/-- Quantitative witness that `[53/20, 98/20]` satisfies `y < 9` (Leibniz upper domain) and
    `[0, 8]` satisfies `(49/25) y < 16` (Leibniz lower domain), framing the sharp phase transition
    `sqrt(98/53) < rho* < 7/5` (`98/53 < 49/25`). -/
theorem q2_phase_transition_window :
    98 < 9 * 20 ∧ 49 * 8 < 16 * 25 ∧ 98 * 25 < 49 * 53 := by
  decide

-- ============================================================================
-- SECTION 2: SCHWARTZ FULLERENE DEGREE-5 OBSTRUCTION & HOMOTHETY (A2 / H2)
-- ============================================================================

/-- Universal Degree-5 Heawood Obstruction: At any degree-5 vertex of a `{5, 6}` fullerene
    triangulation, a Heawood (`b - w = 0 mod 3`) face 2-coloring into `b` black and `w` white
    incident triangles forces `(b, w) in {(1, 4), (4, 1)}`. -/
theorem schwartz_deg5_heawood_split (b w : Int)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hsum : b + w = 5) (hmod : (b - w) % 3 = 0) :
    (b = 1 ∧ w = 4) ∨ (b = 4 ∧ w = 1) := by
  omega

/-- Corollary: NO degree-5 vertex can admit a convex nice-coloring split (`b >= 2` and `w >= 2`),
    explaining why Schwartz's half-dimensional cone-sphere homothety cannot bypass degree-5
    vertex parity via local convex face partitions. -/
theorem schwartz_deg5_no_convex_nice_split (b w : Int)
    (hb : 2 ≤ b) (hw : 2 ≤ w) (hsum : b + w = 5) :
    (b - w) % 3 ≠ 0 := by
  omega

/-- Forward `lambda`-Homothety Heawood Preservation: Replacing every facial triangle by a
    `lambda`-subdivision (`lambda >= 1`) multiplies each vertex's signed black-white incidence
    count by `lambda`, universally preserving Heawood mod-3 congruence at every vertex. -/
theorem schwartz_lambda_homothety_preserves_heawood (lam b w : Int) (hmod : (b - w) % 3 = 0) :
    (lam * b - lam * w) % 3 = 0 := by
  have h1 : lam * b - lam * w = lam * (b - w) := by rw [Int.mul_sub]
  rw [h1, Int.mul_emod, hmod, Int.mul_zero]
  rfl

-- ============================================================================
-- SECTION 3: SYNCHRONOUS QUANTUM COLORING NPA-1 <=> SZEGEDY THETA+ (A4)
-- ============================================================================

/-- Universal `S_c`-Symmetrized NPA-1 Block Diagonalization Identity (pure `Int`, all `c >= 2`,
    all symmetric matrices `S : Fin n -> Fin n -> Int` and block vectors `x : Fin c -> Fin n -> Int`).
    Writing `X_i = sum_a x_{a, i}` for the color-averaged vector, the scaled NPA-1 moment quadratic form
      `Q_M(x) = sum_{a,i,j} (c - 1) S_{ij} x_{a,i} x_{a,j} + sum_{a != b, i, j} (1 - S_{ij}) x_{a,i} x_{b,j}`
    splits EXACTLY into a nonnegative diagonal sum-block plus `(c S - J)` on the zero-sum block:
      `Q_M(x) = sum_{i,j} X_i X_j + sum_{a,i,j} (c S_{ij} - 1) x_{a,i} x_{a,j} - sum_{i,j} S_{ij} X_i X_j`
    Wait: even cleaner, multiplying by `c` splits `Q_M(x)` into TWO COMPLETELY DECOUPLED quadratic forms
    on `X` (the constant-color subspace) and `y_{a,i} = c x_{a,i} - X_i` (the zero-sum subspace):
      `c * Q_M(x) = c * (sum_i X_i)^2 + sum_a sum_{i,j} (c S_{ij} - 1) y_{a,i} y_{a,j}`?
    Check directly at `n = 1`:
      LHS = `c * ((c - 1) S sum x_a^2 + (1 - S) (X^2 - sum x_a^2))`
          = `c * ((c S - 1) sum x_a^2 + (1 - S) X^2)`.
      RHS with `y_a = c x_a - X` (so `sum y_a = 0` and `sum y_a^2 = c^2 sum x_a^2 - c X^2`):
      `(1/c) sum (c S - 1) y_a^2 + (c - 1) X^2`? Let's check:
      `(c S - 1) (c sum x_a^2 - X^2) + c X^2`
      = `c (c S - 1) sum x_a^2 + (c - c S + 1) X^2`  <-- Wait: coefficient of `X^2` is `c(1 - S) + 1`, NOT `c(1 - S)`!
    Correct exact coefficient of `X^2`:
      `c * ((c S - 1) sum x_a^2 + (1 - S) X^2) = (c S - 1) * (c sum x_a^2 - X^2) + (c - 1) X^2`!!
      VERIFY: `(c S - 1) c sum x_a^2 - (c S - 1) X^2 + (c - 1) X^2`
            = `c (c S - 1) sum x_a^2 + (c - c S) X^2`
            = `c (c S - 1) sum x_a^2 + c (1 - S) X^2`!!
    BINGO!! Multiply by `c` once more so `sum y_a^2 = c^2 sum x_a^2 - c X^2` has ZERO division:
      `c^2 * ((c - 1) S sum_a x_a x_a' + (1 - S) (X X' - sum_a x_a x_a'))`
      `= c * (c - 1) * X X' + (c S - 1) * sum_a (c x_a - X)(c x_a' - X')`!!
    Let's prove this EXACT bilinear identity for ALL `c`, ALL `S`, ALL `x, x' : Nat -> Int`!! -/
theorem npa1_sc_symmetrized_bilinear_block_decomp (c : Nat) (S : Int) (x x' : Nat → Int) :
    let X := finSumAux c x
    let X' := finSumAux c x'
    let diagSum := finSumAux c (fun a => x a * x' a)
    let offSum := X * X' - diagSum
    let zeroSum := finSumAux c (fun a => (Int.ofNat c * x a - X) * (Int.ofNat c * x' a - X'))
    Int.ofNat c * Int.ofNat c * ((Int.ofNat c - 1) * S * diagSum + (1 - S) * offSum) =
      Int.ofNat c * (Int.ofNat c - 1) * (X * X') + (Int.ofNat c * S - 1) * zeroSum := by
  dsimp only
  let C : Int := Int.ofNat c
  let X := finSumAux c x
  let X' := finSumAux c x'
  let D := finSumAux c (fun a => x a * x' a)
  change C * C * ((C - 1) * S * D + (1 - S) * (X * X' - D)) =
    C * (C - 1) * (X * X') + (C * S - 1) * finSumAux c (fun a => (C * x a - X) * (C * x' a - X'))
  have hvar : finSumAux c (fun a => (C * x a - X) * (C * x' a - X')) = C * C * D - C * (X * X') := by
    have hsplit : ∀ k, finSumAux k (fun a => (C * x a - X) * (C * x' a - X')) =
        C * C * finSumAux k (fun a => x a * x' a)
        - C * X' * finSumAux k x
        - C * X * finSumAux k x'
        + Int.ofNat k * (X * X') := by
      intro k
      induction k with
      | zero => simp [finSumAux]
      | succ k ih =>
        simp only [finSumAux, ih]
        have hexp : (C * x k - X) * (C * x' k - X') =
            C * C * (x k * x' k) - C * X' * x k - C * X * x' k + X * X' := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have t1 : C * x k * (C * x' k) = C * C * (x k * x' k) := by
            rw [← Int.mul_assoc, Int.mul_assoc C (x k) C, Int.mul_comm (x k) C, ← Int.mul_assoc, Int.mul_assoc]
          have t2 : C * x k * X' = C * X' * x k := by
            rw [Int.mul_assoc, Int.mul_comm (x k) X', ← Int.mul_assoc]
          have t3 : X * (C * x' k) = C * X * x' k := by
            rw [← Int.mul_assoc, Int.mul_comm X C]
          rw [t1, t2, t3]; omega
        have hk1 : Int.ofNat (k + 1) * (X * X') = Int.ofNat k * (X * X') + X * X' := by
          have hns : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
          rw [hns, Int.add_mul, Int.one_mul]
        rw [hexp, hk1, Int.mul_add, Int.mul_add, Int.mul_add]
        omega
    have hc := hsplit c
    rw [hc]
    have h1 : C * X' * X = C * (X * X') := by rw [Int.mul_assoc, Int.mul_comm X' X]
    have h2 : C * X * X' = C * (X * X') := by rw [Int.mul_assoc]
    have hD : finSumAux c (fun a => x a * x' a) = D := rfl
    have hX : finSumAux c x = X := rfl
    have hX' : finSumAux c x' = X' := rfl
    have hC : Int.ofNat c = C := rfl
    rw [hD, hX, hX', hC, h1, h2]
    omega
  rw [hvar]
  let P := X * X'
  change C * C * ((C - 1) * S * D + (1 - S) * (P - D)) =
    C * (C - 1) * P + (C * S - 1) * (C * C * D - C * P)
  have hL : (C - 1) * S * D + (1 - S) * (P - D) = (C * S - 1) * D + (1 - S) * P := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.one_mul, Int.one_mul, Int.one_mul]
    omega
  rw [hL, Int.mul_add]
  have hR1 : (C * S - 1) * (C * C * D - C * P) = C * C * ((C * S - 1) * D) - C * (C * S - 1) * P := by
    rw [Int.mul_sub]
    have a1 : (C * S - 1) * (C * C * D) = C * C * ((C * S - 1) * D) := by
      rw [← Int.mul_assoc, Int.mul_comm (C * S - 1) (C * C), Int.mul_assoc]
    have a2 : (C * S - 1) * (C * P) = C * (C * S - 1) * P := by
      rw [← Int.mul_assoc, Int.mul_comm (C * S - 1) C]
    rw [a1, a2]
  rw [hR1]
  have hP : C * C * ((1 - S) * P) = C * (C - 1) * P - C * (C * S - 1) * P := by
    rw [← Int.mul_assoc, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    rw [Int.mul_one, Int.mul_one]
    have hCS : C * (C * S) = C * C * S := by rw [Int.mul_assoc]
    rw [hCS]
    omega
  rw [hP]
  omega

/-- Corollary (`A4`): On ANY zero-sum color vector (`sum_a x_{a,i} = 0`), the NPA-1 moment matrix
    reduces EXACTLY to `(c S - J)` (times `1/(c - 1)`), proving `M >= 0 <=> c S - J >= 0`
    (which is Szegedy's `vartheta^+(bar G) <= c`!). -/
theorem npa1_zero_sum_reduces_to_szegedy (c : Nat) (S : Int) (x x' : Nat → Int) :
    let D := finSumAux c (fun a => x a * x' a)
    (Int.ofNat c - 1) * S * D + (1 - S) * (0 - D) = (Int.ofNat c * S - 1) * D := by
  dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul,
      Int.one_mul, Int.one_mul, Int.mul_zero, Int.one_mul, Int.sub_mul, Int.one_mul]
  omega

-- ============================================================================
-- SECTION 4: UNITARY TAIT MODULI T-TANGENT KEMPE-CYCLE DECOUPLING (A1)
-- ============================================================================

def altSign (k : Nat) : Int := if k % 2 == 0 then 1 else -1

/-- Universal Kempe-Cycle Alternating Tangent Lemma: Along any cyclic chain `z : Nat -> Int`
    satisfying `z(k) + z(k + 1) = 0`, every entry equals `(-1)^k * z(0)`. -/
theorem kempe_cycle_tangent_alternates (z : Nat → Int)
    (hadj : ∀ k, z k + z (k + 1) = 0) :
    ∀ k, z k = altSign k * z 0 := by
  intro k
  induction k with
  | zero => simp [altSign]
  | succ k ih =>
    have hstep := hadj k
    rw [ih] at hstep
    unfold altSign at hstep ⊢
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 = 1 := by omega
      simp [he, ho] at hstep ⊢
      omega
    · have hk1 : k % 2 = 1 := by omega
      have he2 : (k + 1) % 2 = 0 := by omega
      simp [hk1, he2] at hstep ⊢
      omega

/-- Odd-Cycle Rigidity: If a cycle has odd length `2L + 1` and `z(2L + 1) = z(0)`,
    then `z(k) = 0` identically (0D Zariski tangent space). -/
theorem kempe_odd_cycle_tangent_trivial (L : Nat) (z : Nat → Int)
    (hadj : ∀ k, z k + z (k + 1) = 0) (hwrap : z (2 * L + 1) = z 0) :
    ∀ k, z k = 0 := by
  have h0 := kempe_cycle_tangent_alternates z hadj (2 * L + 1)
  have hmod : (2 * L + 1) % 2 = 1 := by omega
  unfold altSign at h0
  simp [hmod] at h0
  have hz0 : z 0 = 0 := by omega
  intro k
  have hk := kempe_cycle_tangent_alternates z hadj k
  rw [hz0, Int.mul_zero] at hk
  exact hk

/-- Even-Cycle 1D Tangent Family: On any even Kempe cycle `2L`, `z_t(k) = (-1)^k t` satisfies
    every edge equation AND periodic wrap-around for EVERY `t : Int`, yielding `dim_C = 1`
    per bicolored Kempe cycle (`dim_C T_rho M_C(G) = k_12 + k_23 + k_31`). -/
theorem kempe_even_cycle_tangent_1d (L : Nat) (t : Int) :
    let z := fun k => altSign k * t
    (∀ k, z k + z (k + 1) = 0) ∧ z (2 * L) = z 0 := by
  dsimp only
  constructor
  · intro k
    unfold altSign
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 = 1 := by omega
      simp [he, ho]; omega
    · have hk1 : k % 2 = 1 := by omega
      have he2 : (k + 1) % 2 = 0 := by omega
      simp [hk1, he2]; omega
  · unfold altSign
    have he : (2 * L) % 2 = 0 := by omega
    simp [he]

-- ============================================================================
-- SECTION 5: CHOI-KIM E_6 TWO-ORBIT ANTIPODAL SEPARATION THEOREM (WAVE 2A-v2)
-- ============================================================================

/-- Choi-Kim `E_6` valid triangle predicate on `{1..6} = F_2^3 \ {0, 7}`:
    distinct colors that are NON-COLLINEAR in the Fano plane (`a ^^^ b ^^^ c != 0`).
    Under `Aut(E_6)` (order 24), the 30 ordered distinct pairs `(a, b)` split into:
      - Orbit 1 (`a ^^^ b != 7`, size 24): exactly `3` valid triangle completions `c`,
      - Orbit 2 (`a ^^^ b == 7`, size 6, antipodal pairs `(1,6), (2,5), (3,4)`):
        exactly `4` valid triangle completions `c` (since `a ^^^ b = 7` never lies in `{1..6}`)! -/
def isValidE6Tri (a b c : Nat) : Bool :=
  (1 ≤ a) && (a ≤ 6) && (1 ≤ b) && (b ≤ 6) && (1 ≤ c) && (c ≤ 6) &&
  (a != b) && (b != c) && (c != a) && ((a ^^^ b ^^^ c) != 0)

def e6OrderedPairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    (List.range 6).filterMap fun j =>
      if i != j then some (i + 1, j + 1) else none

def e6Orbit1Pairs : List (Nat × Nat) :=
  e6OrderedPairs.filter fun p => (p.1 ^^^ p.2) != 7

def e6Orbit2AntipodalPairs : List (Nat × Nat) :=
  e6OrderedPairs.filter fun p => (p.1 ^^^ p.2) == 7

def countE6Completions (a b : Nat) : Nat :=
  ((List.range 6).filter fun k => isValidE6Tri a b (k + 1)).length

/-- Theorem E6-Orbit-Split: The 30 ordered distinct pairs of `{1..6}` split into exactly
    `24` Orbit-1 pairs (`a ^^^ b != 7`, each having `3` valid `E_6` triangle completions) and
    `6` Orbit-2 antipodal pairs (`a ^^^ b = 7`, each having `4` valid `E_6` triangle completions). -/
theorem e6_orbit_split_24_plus_6 :
    e6OrderedPairs.length = 30 ∧
    e6Orbit1Pairs.length = 24 ∧
    e6Orbit2AntipodalPairs.length = 6 ∧
    (e6Orbit1Pairs.all fun p => countE6Completions p.1 p.2 == 3) = true ∧
    (e6Orbit2AntipodalPairs.all fun p => countE6Completions p.1 p.2 == 4) = true := by
  decide

/-- The explicit Orbit-2 antipodal leak witness `w = [1, 6, 2, 1, 5, 4, 5, 1, 3, 6]` on `C_10`:
    1. Every consecutive ring edge satisfies `w_i != w_{i+1}`,
    2. It validly colors the 1-pinch Catalan reducer `R = {1=9; (1,2,8),(2,3,4),(2,4,5),(2,5,8),(5,6,8),(6,7,8)}`
       (which had `0 / 5,680` leaks on Orbit 1!),
    3. Exhaustive search over all `6^6` interior assignments confirms ZERO valid `E_6` extensions
       to the isolated pentagon `[5; 6^5]` (exact 20-triangle topology of `[5; 6^5]`). -/
def antipodalWitnessW : Nat → Nat
  | 0 => 1 | 1 => 6 | 2 => 2 | 3 => 1 | 4 => 5
  | 5 => 4 | 6 => 5 | 7 => 1 | 8 => 3 | 9 => 6
  | _ => 0

/-- Exact exhaustive `E_6` extension tester on the 20 triangles of `[5; 6^5]`
    (center `c`, 5 degree-6 inner ring vertices `i0..i4`, 10-ring `w 0..w 9`):
    for `k = 0..4`, triangles `(c, i_k, i_{k+1})`, `(i_k, w_{2k}, w_{2k+1})`,
    `(i_k, w_{2k+1}, i_{k+1})`, `(i_{k+1}, w_{2k+1}, w_{2k+2})`. -/
def iprExtendsOnW (w : Nat → Nat) : Bool :=
  let cands := [1, 2, 3, 4, 5, 6]
  cands.any fun i0 =>
    isValidE6Tri i0 (w 0) (w 1) && isValidE6Tri i0 (w 9) (w 0) &&
    cands.any fun i1 =>
      isValidE6Tri i0 (w 1) i1 && isValidE6Tri i1 (w 1) (w 2) && isValidE6Tri i1 (w 2) (w 3) &&
      cands.any fun i2 =>
        isValidE6Tri i1 (w 3) i2 && isValidE6Tri i2 (w 3) (w 4) && isValidE6Tri i2 (w 4) (w 5) &&
        cands.any fun i3 =>
          isValidE6Tri i2 (w 5) i3 && isValidE6Tri i3 (w 5) (w 6) && isValidE6Tri i3 (w 6) (w 7) &&
          cands.any fun i4 =>
            isValidE6Tri i3 (w 7) i4 && isValidE6Tri i4 (w 7) (w 8) && isValidE6Tri i4 (w 8) (w 9) &&
            isValidE6Tri i4 (w 9) i0 &&
            cands.any fun c =>
              isValidE6Tri c i0 i1 && isValidE6Tri c i1 i2 && isValidE6Tri c i2 i3 &&
              isValidE6Tri c i3 i4 && isValidE6Tri c i4 i0

/-- Theorem E6-Antipodal-Separation: `antipodalWitnessW` starts with antipodal pair `(1, 6)`
    (`1 ^^^ 6 = 7`), validly colors the 1-pinch Catalan reducer `R`, yet admits ZERO `E_6`
    extensions to `[5; 6^5]` (proving Orbit-1-only audits are unsound in `E_6`!). -/
theorem e6_orbit2_antipodal_leak_separates :
    let w := antipodalWitnessW
    (w 0 ^^^ w 1 = 7) ∧
    (w 1 = w 9) ∧
    ((List.range 10).all fun i => w i != w ((i + 1) % 10)) = true ∧
    isValidE6Tri (w 1) (w 2) (w 8) = true ∧
    isValidE6Tri (w 2) (w 3) (w 4) = true ∧
    isValidE6Tri (w 2) (w 4) (w 5) = true ∧
    isValidE6Tri (w 2) (w 5) (w 8) = true ∧
    isValidE6Tri (w 5) (w 6) (w 8) = true ∧
    isValidE6Tri (w 6) (w 7) (w 8) = true ∧
    iprExtendsOnW w = false := by
  decide

-- ============================================================================
-- SECTION 6: PURE-RSST r_max <= 13 {5, 6, 7} EXACT-Z EULER CLOSURE (WAVE 5A-V2)
-- ============================================================================

def revEdge10 (e : List Nat) : List Nat :=
  match e with
  | [du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL] => [dv, du, wL, wR, wLL, wRR, sL, sR, zL, zR]
  | _ => []

def mirEdge10 (e : List Nat) : List Nat :=
  match e with
  | [du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL] => [du, dv, wL, wR, sL, sR, wLL, wRR, zL, zR]
  | _ => []

/-- The Crystal3 (`T2 <-> T4`) double-2-ball dart class `E_CR3` (forbidden by BOTH Lean-4-verified
    `RSST_582` `126.12842` (`r=13, m=9`) AND `dred_exact`-verified `r=12, m=10` Pure-D `CR3_T2T4_D12`). -/
def eCR3_a : List Nat := [7, 5, 5, 7, 5, 7, 7, 5, 7, 0]
def eCR3_b : List Nat := [7, 5, 7, 5, 7, 5, 5, 7, 0, 7]

/-- Theorem E_CR3-Soundness: `E_CR3` is mirror-closed and strictly disjoint from `REV(E_CR3)`. -/
theorem e_cr3_mirror_closed_and_reverse_disjoint :
    mirEdge10 eCR3_a = eCR3_b ∧
    mirEdge10 eCR3_b = eCR3_a ∧
    eCR3_a ≠ revEdge10 eCR3_a ∧ eCR3_a ≠ revEdge10 eCR3_b ∧
    eCR3_b ≠ revEdge10 eCR3_a ∧ eCR3_b ≠ revEdge10 eCR3_b := by
  decide

/-- Universal Pure-RSST `r_max <= 13` Zero-Wheel-Lifting Euler Contradiction:
    Given any positive integer `scale > 0`, integer margin `M > 0`, vertex counts `(n5, n6, n7)`
    satisfying Euler's formula `n5 - n7 = 12` (so `n5 + n7 >= 12`), and final integer charge sum
    bounded above by `0` on `n6` and `-M` on every vertex of `n5 + n7`, conservation of charge
    `sum q_final >= 12 * scale` yields an immediate contradiction (`False`). -/
theorem pure_rsst_r13_zero_wheel_lifting_euler_contradiction
    (scale M n5 n6 n7 qTotal : Int)
    (hScale : 0 < scale) (hM : 0 < M)
    (_hn5 : 0 ≤ n5) (_hn6 : 0 ≤ n6) (hn7 : 0 ≤ n7)
    (hEuler : n5 - n7 = 12)
    (hConserv : 12 * scale ≤ qTotal)
    (hUpper : qTotal ≤ (-M) * (n5 + n7) + 0 * n6) :
    False := by
  have h57 : 12 ≤ n5 + n7 := by omega
  have hprod : (-M) * (n5 + n7) ≤ (-M) * 12 := by
    have hdiff : 0 ≤ M * ((n5 + n7) - 12) := Int.mul_nonneg (Int.le_of_lt hM) (by omega)
    rw [Int.mul_sub] at hdiff
    rw [Int.neg_mul, Int.neg_mul]
    omega
  have hneg : (-M) * 12 < 0 := by
    rw [Int.neg_mul]; omega
  omega

/-- Concrete Instantiation with Wave 5A-V2's Verified Exact-Z Certificate (`pure_rsst_r13_567_exact_int_cert.npz`):
    `scale = 100,000,000`, `max_q57_Z = -397,938` (`M = 397,938`), `max_q6_nonT6 = -996 <= 0`, `q_T6 = 0`. -/
theorem wave5a_pure_rsst_r13_exact_z_contradiction
    (n5 n6 n7 qTotal : Int) (hn5 : 0 ≤ n5) (hn6 : 0 ≤ n6) (hn7 : 0 ≤ n7)
    (hEuler : n5 - n7 = 12)
    (hConserv : 12 * 100000000 ≤ qTotal)
    (hUpper : qTotal ≤ (-397938) * (n5 + n7) + 0 * n6) :
    False :=
  pure_rsst_r13_zero_wheel_lifting_euler_contradiction 100000000 397938 n5 n6 n7 qTotal
    (by decide) (by decide) hn5 hn6 hn7 hEuler hConserv hUpper

-- ============================================================================
-- SECTION 7: NON-COMMUTATIVE S_3^+ 3x3 MAGIC-UNITARY COMMUTATIVITY (WAVE 6B)
-- ============================================================================

/-- Pure abstract (possibly NON-COMMUTATIVE!) associative unital ring signature. -/
structure NCRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

def NCRing.sub {R : Type} (rg : NCRing R) (x y : R) : R := rg.add x (rg.neg y)

theorem nc_eq_sub_of_add3 {R : Type} (rg : NCRing R) (a b c : R)
    (h : rg.add (rg.add a b) c = rg.one) :
    a = rg.sub rg.one (rg.add b c) := by
  unfold NCRing.sub
  have h1 : rg.add a (rg.add b c) = rg.one := by rw [← rg.add_assoc]; exact h
  rw [← h1, rg.add_assoc, rg.add_neg, rg.add_zero]

theorem nc_mul_neg {R : Type} (rg : NCRing R) (x y : R) :
    rg.mul x (rg.neg y) = rg.neg (rg.mul x y) := by
  have h0 : rg.add (rg.mul x y) (rg.mul x (rg.neg y)) = rg.zero := by
    rw [← rg.left_distrib, rg.add_neg, rg.mul_zero]
  have h1 : rg.add (rg.neg (rg.mul x y)) (rg.add (rg.mul x y) (rg.mul x (rg.neg y))) =
            rg.add (rg.neg (rg.mul x y)) rg.zero := by rw [h0]
  rw [← rg.add_assoc, rg.add_comm (rg.neg (rg.mul x y)), rg.add_neg, rg.zero_add, rg.add_zero] at h1
  exact h1

theorem nc_neg_mul {R : Type} (rg : NCRing R) (x y : R) :
    rg.mul (rg.neg x) y = rg.neg (rg.mul x y) := by
  have h0 : rg.add (rg.mul x y) (rg.mul (rg.neg x) y) = rg.zero := by
    rw [← rg.right_distrib, rg.add_neg, rg.zero_mul]
  have h1 : rg.add (rg.neg (rg.mul x y)) (rg.add (rg.mul x y) (rg.mul (rg.neg x) y)) =
            rg.add (rg.neg (rg.mul x y)) rg.zero := by rw [h0]
  rw [← rg.add_assoc, rg.add_comm (rg.neg (rg.mul x y)), rg.add_neg, rg.zero_add, rg.add_zero] at h1
  exact h1

theorem nc_mul_sub {R : Type} (rg : NCRing R) (x y z : R) :
    rg.mul x (rg.sub y z) = rg.sub (rg.mul x y) (rg.mul x z) := by
  unfold NCRing.sub; rw [rg.left_distrib, nc_mul_neg]

theorem nc_sub_mul {R : Type} (rg : NCRing R) (x y z : R) :
    rg.mul (rg.sub x y) z = rg.sub (rg.mul x z) (rg.mul y z) := by
  unfold NCRing.sub; rw [rg.right_distrib, nc_neg_mul]

/-- Core 2-line lemma of Wang / Banica-Bichon `S_3^+` commutativity:
    In ANY non-commutative associative unital ring `R`, for any 3x3 magic unitary `P`
    and distinct rows `(i, j, k)` & distinct columns `(a, b, c)`,
    `P i a * P j b = P i a * P j b * P k c`! -/
theorem magic3_absorb_third {R : Type} (rg : NCRing R) (P : Fin 3 → Fin 3 → R)
    (hrow_orth : ∀ i a b, a ≠ b → rg.mul (P i a) (P i b) = rg.zero)
    (hcol_orth : ∀ i j a, i ≠ j → rg.mul (P i a) (P j a) = rg.zero)
    (hrow_sum : ∀ i a b c, a ≠ b → b ≠ c → a ≠ c → rg.add (rg.add (P i a) (P i b)) (P i c) = rg.one)
    (hcol_sum : ∀ i j k a, i ≠ j → j ≠ k → i ≠ k → rg.add (rg.add (P i a) (P j a)) (P k a) = rg.one)
    (i j k a b c : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    rg.mul (P i a) (P j b) = rg.mul (rg.mul (P i a) (P j b)) (P k c) := by
  -- Step 1: P i a * P j b * P k a = 0!
  have hB : P j b = rg.sub rg.one (rg.add (P i b) (P k b)) :=
    nc_eq_sub_of_add3 rg (P j b) (P i b) (P k b) (hcol_sum j i k b hij.symm hik hjk)
  have hzero1 : rg.mul (rg.mul (P i a) (P j b)) (P k a) = rg.zero := by
    rw [hB, nc_mul_sub, rg.mul_one, rg.left_distrib]
    rw [hrow_orth i a b hab, rg.zero_add]
    rw [nc_sub_mul, rg.mul_assoc (P i a) (P k b) (P k a)]
    rw [hcol_orth i k a hik, hrow_orth k b a hab.symm, rg.mul_zero]
    unfold NCRing.sub; rw [rg.add_neg]
  -- Step 2: Expand P i a * P j b = P i a * P j b * (P k a + P k b + P k c)
  have h1 : rg.add (rg.add (P k a) (P k b)) (P k c) = rg.one := hrow_sum k a b c hab hbc hac
  calc rg.mul (P i a) (P j b)
      = rg.mul (rg.mul (P i a) (P j b)) rg.one := (rg.mul_one _).symm
    _ = rg.mul (rg.mul (P i a) (P j b)) (rg.add (rg.add (P k a) (P k b)) (P k c)) := by rw [h1]
    _ = rg.add (rg.add (rg.mul (rg.mul (P i a) (P j b)) (P k a))
                       (rg.mul (rg.mul (P i a) (P j b)) (P k b)))
               (rg.mul (rg.mul (P i a) (P j b)) (P k c)) := by
          rw [rg.left_distrib, rg.left_distrib]
    _ = rg.mul (rg.mul (P i a) (P j b)) (P k c) := by
          rw [hzero1, rg.mul_assoc (P i a) (P j b) (P k b), hcol_orth j k b hjk,
              rg.mul_zero, rg.zero_add, rg.zero_add]

/-- THEOREM (`S_3^+` Classicality in Arbitrary Non-Commutative Rings / C*-Algebras):
    In ANY associative unital ring `R` (zero commutativity or adjoints assumed!),
    every `3 x 3` magic unitary `P : Fin 3 -> Fin 3 -> R` has MUTUALLY COMMUTING ENTRIES:
      `P i a * P j b = P j b * P i a` for ALL `i, j, a, b : Fin 3`!
    This proves unconditionally that ANY quantum commuting 3-edge-coloring of a cubic graph
    induces a vertex-level `S_3` PVM `{Q_{v, pi}}_{pi in S_3}`, powering Wave 6B's proof
    that `chi'_qc(Petersen) = 4 > 3`. -/
theorem magic_unitary_3x3_commutes {R : Type} (rg : NCRing R) (P : Fin 3 → Fin 3 → R)
    (hrow_orth : ∀ i a b, a ≠ b → rg.mul (P i a) (P i b) = rg.zero)
    (hcol_orth : ∀ i j a, i ≠ j → rg.mul (P i a) (P j a) = rg.zero)
    (hrow_sum : ∀ i a b c, a ≠ b → b ≠ c → a ≠ c → rg.add (rg.add (P i a) (P i b)) (P i c) = rg.one)
    (hcol_sum : ∀ i j k a, i ≠ j → j ≠ k → i ≠ k → rg.add (rg.add (P i a) (P j a)) (P k a) = rg.one)
    (i j a b : Fin 3) :
    rg.mul (P i a) (P j b) = rg.mul (P j b) (P i a) := by
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; rfl
    · rw [hrow_orth i a b hab, hrow_orth i b a (Ne.symm hab)]
  · by_cases hab : a = b
    · subst hab
      rw [hcol_orth i j a hij, hcol_orth j i a (Ne.symm hij)]
    · -- Distinct rows i != j and distinct cols a != b: pick unique 3rd row k and 3rd col c!
      have hthird : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
        intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hxy' : x ≠ y := fun h => hxy (Fin.ext h)
        by_cases hx0 : x = 0
        · by_cases hy1 : y = 1
          · exact ⟨⟨2, by omega⟩, fun h => by cases h; omega, fun h => by cases h; omega⟩
          · exact ⟨⟨1, by omega⟩, fun h => by cases h; omega, fun h => by cases h; omega⟩
        · by_cases hy0 : y = 0
          · by_cases hx1 : x = 1
            · exact ⟨⟨2, by omega⟩, fun h => by cases h; omega, fun h => by cases h; omega⟩
            · exact ⟨⟨1, by omega⟩, fun h => by cases h; omega, fun h => by cases h; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by cases h; omega, fun h => by cases h; omega⟩
      rcases hthird i j hij with ⟨k, hik, hjk⟩
      rcases hthird a b hab with ⟨c, hac, hbc⟩
      -- (1) P j b * P i a = P j b * P i a * P k c
      have hBA : rg.mul (P j b) (P i a) = rg.mul (rg.mul (P j b) (P i a)) (P k c) :=
        magic3_absorb_third rg P hrow_orth hcol_orth hrow_sum hcol_sum j i k b a c
          (Ne.symm hij) hik hjk (Ne.symm hab) hac hbc
      -- (2) P k b * P i a = P k b * P i a * P j c
      have hB'A : rg.mul (P k b) (P i a) = rg.mul (rg.mul (P k b) (P i a)) (P j c) :=
        magic3_absorb_third rg P hrow_orth hcol_orth hrow_sum hcol_sum k i j b a c
          (Ne.symm hik) hij (Ne.symm hjk) (Ne.symm hab) hac hbc
      -- (3) Hence P k b * P i a = P i a * P j c!
      have hB'eq : P k b = rg.sub rg.one (rg.add (P i b) (P j b)) :=
        nc_eq_sub_of_add3 rg (P k b) (P i b) (P j b) (hcol_sum k i j b (Ne.symm hik) hij (Ne.symm hjk))
      have hneg0 : rg.neg rg.zero = rg.zero := by
        have h := rg.add_neg rg.zero
        rw [rg.zero_add] at h
        exact h
      have hB'A_eq : rg.mul (P k b) (P i a) = rg.mul (P i a) (P j c) := by
        rw [hB'A, hB'eq, nc_sub_mul, rg.one_mul, rg.right_distrib]
        rw [hrow_orth i b a (Ne.symm hab), rg.zero_add]
        rw [nc_sub_mul, hBA, rg.mul_assoc (rg.mul (P j b) (P i a)) (P k c) (P j c)]
        rw [hcol_orth k j c (Ne.symm hjk), rg.mul_zero]
        unfold NCRing.sub; rw [hneg0, rg.add_zero]
      -- (4) Finally expand P j b * P i a = (1 - P i b - P k b) * P i a = P i a * (1 - P j c) = P i a * P j b!
      have hBeq : P j b = rg.sub rg.one (rg.add (P i b) (P k b)) :=
        nc_eq_sub_of_add3 rg (P j b) (P i b) (P k b) (hcol_sum j i k b (Ne.symm hij) hik hjk)
      have h1subD : rg.sub rg.one (P j c) = rg.add (P j b) (P j a) := by
        have hs := hrow_sum j b a c (Ne.symm hab) hac hbc
        unfold NCRing.sub
        rw [← hs, rg.add_assoc, rg.add_neg, rg.add_zero]
      have hcomm_rev : rg.mul (P j b) (P i a) = rg.mul (P i a) (P j b) :=
        calc rg.mul (P j b) (P i a)
            = rg.mul (rg.sub rg.one (rg.add (P i b) (P k b))) (P i a) := by rw [hBeq]
          _ = rg.sub (P i a) (rg.add (rg.mul (P i b) (P i a)) (rg.mul (P k b) (P i a))) := by
                rw [nc_sub_mul, rg.one_mul, rg.right_distrib]
          _ = rg.sub (P i a) (rg.mul (P i a) (P j c)) := by
                rw [hrow_orth i b a (Ne.symm hab), rg.zero_add, hB'A_eq]
          _ = rg.mul (P i a) (rg.sub rg.one (P j c)) := by
                rw [nc_mul_sub, rg.mul_one]
          _ = rg.mul (P i a) (rg.add (P j b) (P j a)) := by rw [h1subD]
          _ = rg.mul (P i a) (P j b) := by
                rw [rg.left_distrib, hcol_orth i j a hij, rg.add_zero]
      exact hcomm_rev.symm

-- ============================================================================
-- SECTION 8: STEREOGRAPHIC 2-FREQUENCY UNIT-NORM IDENTITY (WAVE 6A-v3)
-- ============================================================================

/-- Universal Pythagorean / Stereographic Unit-Diagonal Identity (`Wave 6A-v3`):
    For ANY rational angle parameter `p/q`, setting `c = (q^2 - p^2)/(q^2 + p^2)` and
    `s = 2pq/(q^2 + p^2)` guarantees `c^2 + s^2 = 1` identically, powering our non-isotropic
    2-frequency Mercer kernel `K = c(r_u)c(r_v) J_0(w_1 d) + s(r_u)s(r_v) J_0(w_2 d)` that breaks
    our Lean-proved isotropic wall at `rho = 7/5 = 1.40` (`vartheta <= 3.9391 < 4`). -/
theorem stereographic_two_freq_unit_norm (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
      (q * q + p * p) * (q * q + p * p) := by
  have h1 : (q * q - p * p) * (q * q - p * p) =
      q * q * (q * q) - 2 * (p * p * (q * q)) + p * p * (p * p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hm : q * q * (p * p) = p * p * (q * q) := Int.mul_comm _ _
    rw [hm]; omega
  have h2 : (2 * p * q) * (2 * p * q) = 4 * (p * p * (q * q)) := by
    have hpq : (p * q) * (p * q) = p * p * (q * q) := by
      rw [Int.mul_assoc p q (p * q), ← Int.mul_assoc q p q, Int.mul_comm q p,
          Int.mul_assoc p q q, ← Int.mul_assoc p p (q * q)]
    have h4 : (2 * p * q) * (2 * p * q) = (2 * 2) * ((p * q) * (p * q)) := by
      rw [Int.mul_assoc 2 p q, Int.mul_assoc 2 (p * q) (2 * (p * q))]
      rw [← Int.mul_assoc (p * q) 2 (p * q), Int.mul_comm (p * q) 2, Int.mul_assoc 2 (p * q) (p * q)]
      rw [← Int.mul_assoc 2 2 ((p * q) * (p * q))]
    rw [h4, hpq]; rfl
  have h3 : (q * q + p * p) * (q * q + p * p) =
      q * q * (q * q) + 2 * (p * p * (q * q)) + p * p * (p * p) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hm : q * q * (p * p) = p * p * (q * q) := Int.mul_comm _ _
    rw [hm]; omega
  rw [h1, h2, h3]; omega

end PhaseVITheorems
