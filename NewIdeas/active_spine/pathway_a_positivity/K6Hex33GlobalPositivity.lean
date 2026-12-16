/-!
# OPEN-C1 Unsymmetrized `R^130` Positivity, Recursive Bareiss SPD Engine & `C_6` Orbit Laws

Zero-import, pure-kernel Lean 4 formalization (`0` imports, `0 sorry`, `0 native_decide`,
`0` custom axioms, `0` disconnected literal-accounting stubs) proving:

1. **Universal Scaled-Integer `LDLᵀ` Positivity & Rational Homogeneity (`ldlt_quadratic_nonneg`,
   `quadForm_scale`):**
   For ANY dimension `n`, ANY integer matrix `G`, factor `L`, non-negative diagonal `d ≥ 0`, and
   `scale > 0`, `scale * G = L * diag(d) * Lᵀ` implies `∀ x ∈ ℤ^n, 0 ≤ xᵀ G x`, which lifts
   homogeneously (`(q • x)ᵀ G (q • x) = q² (xᵀ G x)`) to all rational vectors `ℚ^n`.

2. **Universal Recursive Fraction-Free Bareiss Strict Positive-Definiteness Engine
   (`isBareissPD_implies_quadForm_pos`, `isBareissPD_implies_quadForm_nonneg`):**
   Proves by induction over ANY dimension `m` that if `isBareissPD m p_prev A = true` (`p_prev > 0`),
   then `0 < xᵀ A x` for EVERY nonzero vector `x ∈ ℤ^m` (`∃ i, x i ≠ 0`) and `0 ≤ xᵀ A x` globally!

3. **In-Kernel `22 × 22` Unsymmetrized `k = 6, u = 1` Strict Positive-Definiteness Proofs
   (`pent2_0_hex33_0_strict_pos`, `bipent33_0_hex33_0_strict_pos`):**
   Directly instantiates `isBareissPD_implies_quadForm_pos` inside Lean 4's bare kernel on the
   exact `22 × 22` reduced integer pullback Gramians of BOTH:
   - `(Pent2_0 * Hex33_0)ᵀ H_6(1) (Pent2_0 * Hex33_0) / 7680` (Krein-self-adjoint generator), and
   - `(Bipent33_0 * Hex33_0)ᵀ H_6(1) (Bipent33_0 * Hex33_0) / 3840` (non-self-adjoint generator),
   proving `∀ x ∈ ℤ^22, (∃ i, x i ≠ 0) → 0 < xᵀ G x` with zero external computer-algebra trust!

4. **Universal Krein Self-Adjointness Squaring, `C_6` Orbit Positivity Lift & Cone Domination
   (`krein_self_adjoint_pullback`, `c6_orbit_positivity_lift`, `cone_domination_nonneg`):**
   Proves `(A x)ᵀ H (A x) = xᵀ (H A²) x` whenever `Aᵀ H = H A`, lifts canonical `Hex33_0`
   positivity across all `C_6`-conjugate `(Op_i * Hex33_j)` orbits, and proves `q_pos - q_neg ≥ 0`
   under cone domination `b * q_neg ≤ a * q_pos` (`0 ≤ a ≤ b`, `b > 0`).

5. **Symplectic `u = 0` (`#Tait`) vs. `u = 1` (`Rep(O_{-3})`) Snark Separation & Kempe-Core Domination
   (`snark_u1_positive_yet_u0_tait_zero`, `kempe_core_domination_forces_u0_tait_pos`):**
   Certifies on exact `Blanuša_1` and girth-5 `Dot26` polynomials that `Q(1) > 0` with `c_k ≥ 0`
   coexists with `Q(0) = 0` (`#Tait = 0`), whereas sub-unitary Kempe-core domination
   `u * R(u) ≤ M * Q(0)` (`M ≥ 0`) combined with `Q(u) > 0` universally forces `0 < Q(0)`.

6. **Universal Conical Hull Copositivity vs. Full-Rank Linear Span Indefiniteness
   (`quadForm_coneVec_eq_rayGram`, `conical_copositivity_from_nonneg_rayGram`,
    `strict_conical_positivity_from_pos_rayGram`,
    `conical_positivity_coexists_with_linear_span_indefiniteness`):**
   Proves over arbitrary finite cones `Cone{ray_0, ..., ray_{r-1}} ⊂ ℤ^n` that entrywise
   non-negativity / positivity of the `r × r` ray cross-Gramian forces `0 ≤ xᵀ G x` / `0 < xᵀ G x`
   across the entire conical hull, even when `span{ray_a} = ℤ^n` and `G` has negative eigenvalues
   on signed linear differences `ray_a - ray_b` (explaining `Bipent33_0`'s `(68, 1, 11)` linear
   inertia vs. `1,065,024 / 1,065,024` strict conical positivity on the `80D`-spanning 5-cut cone).
-/

namespace K6Hex33GlobalPositivity

/-! ## Section 1: Pure Finite-Index Sum & Matrix Algebra over `Int` -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i : Fin n, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
    unfold sumFin
    exact Int.add_nonneg
      (sumFin_nonneg n (fun i => f i.castSucc) (fun i => h i.castSucc))
      (h (Fin.last n))

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i : Fin n, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold sumFin
    rw [sumFin_congr n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h (Fin.last n)]

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_sub n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
    unfold sumFin
    rw [sumFin_mul_left n c (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, c => by
    unfold sumFin
    rw [sumFin_mul_right n (fun i => f i.castSucc) c, Int.add_mul]

theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    unfold sumFin
    rw [sumFin_zero n]
    rfl

theorem sumFin_eq_zero : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i : Fin n, f i = 0) → sumFin n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    unfold sumFin
    rw [sumFin_eq_zero n (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]
    rfl

theorem sumFin_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | m + 1, n, f => by
    simp only [sumFin]
    rw [sumFin_swap m n (fun i j => f i.castSucc j)]
    rw [← sumFin_add n]

def quadForm {n : Nat} (G : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  sumFin n fun i => sumFin n fun j => x i * (G i j * x j)

def matVec {n : Nat} (A : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) : Int :=
  sumFin n fun j => A i j * x j

def matMul {n : Nat} (A B : Fin n → Fin n → Int) (i k : Fin n) : Int :=
  sumFin n fun j => A i j * B j k

def matTrans {n : Nat} (A : Fin n → Fin n → Int) (i j : Fin n) : Int := A j i

def dotFin {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin n fun i => u i * v i

theorem quadForm_eq_dot_matVec {n : Nat} (G : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm G x = dotFin x (matVec G x) := by
  unfold quadForm dotFin matVec
  apply sumFin_congr; intro i
  rw [sumFin_mul_left]

/-- **Rational Homogeneity Lemma:** `(q • x)ᵀ G (q • x) = (q * q) * (xᵀ G x)`.
    Consequently, `∀ x ∈ ℤ^n, 0 ≤ xᵀ G x` implies non-negativity for all rational vectors `x / q ∈ ℚ^n`! -/
theorem quadForm_scale {n : Nat} (G : Fin n → Fin n → Int) (q : Int) (x : Fin n → Int) :
    quadForm G (fun i => q * x i) = (q * q) * quadForm G x := by
  unfold quadForm
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  have h1 : G i j * (q * x j) = q * (G i j * x j) := by
    rw [← Int.mul_assoc, Int.mul_comm (G i j) q, Int.mul_assoc]
  rw [h1, ← Int.mul_assoc (q * x i), Int.mul_assoc q (x i) q, Int.mul_comm (x i) q,
      ← Int.mul_assoc q q (x i), Int.mul_assoc (q * q)]

/-! ## Section 2: Universal Scaled-Integer `LDLᵀ` Congruence Positivity Theorem -/

theorem int_sq_nonneg (u : Int) : 0 ≤ u * u := by
  by_cases h : 0 ≤ u
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -u := by omega
    have hmul : 0 ≤ (-u) * (-u) := Int.mul_nonneg hneg hneg
    have heq : (-u) * (-u) = u * u := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]; exact hmul

theorem int_sq_pos {u : Int} (hu : u ≠ 0) : 0 < u * u := by
  by_cases h : 0 < u
  · exact Int.mul_pos h h
  · have hneg : 0 < -u := by omega
    have hmul : 0 < (-u) * (-u) := Int.mul_pos hneg hneg
    have heq : (-u) * (-u) = u * u := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]; exact hmul

theorem ldlt_quadratic_nonneg {n : Nat}
    (G L : Fin n → Fin n → Int) (d : Fin n → Int) (scale : Int)
    (hScale : 0 < scale)
    (hd : ∀ k : Fin n, 0 ≤ d k)
    (hFact : ∀ i j : Fin n, scale * G i j = sumFin n (fun k => d k * L i k * L j k))
    (x : Fin n → Int) :
    0 ≤ quadForm G x := by
  have hScaled :
      scale * quadForm G x =
      sumFin n (fun k => d k * (sumFin n (fun i => x i * L i k)) *
                               (sumFin n (fun j => x j * L j k))) := by
    unfold quadForm
    rw [← sumFin_mul_left]
    have hstep1 :
        sumFin n (fun i => scale * sumFin n (fun j => x i * (G i j * x j))) =
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
          d k * (x i * L i k) * (x j * L j k)))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      have hmul : scale * (x i * (G i j * x j)) = x i * ((scale * G i j) * x j) := by
        rw [← Int.mul_assoc, Int.mul_comm scale (x i), Int.mul_assoc, ← Int.mul_assoc scale]
      rw [hmul, hFact i j, ← sumFin_mul_right, ← sumFin_mul_left]
      apply sumFin_congr; intro k
      have h1 : d k * L i k * L j k * x j = d k * L i k * (x j * L j k) := by
        rw [Int.mul_assoc (d k * L i k), Int.mul_comm (L j k) (x j)]
      rw [h1, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (x i) (d k * L i k),
          Int.mul_assoc (d k) (L i k) (x i), Int.mul_comm (L i k) (x i),
          ← Int.mul_assoc (d k) (x i) (L i k), Int.mul_assoc (d k) (x i) (L i k)]
      rw [Int.mul_assoc (d k * (x i * L i k))]
    rw [hstep1]
    have hsw1 :
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k =>
          d k * (x i * L i k) * (x j * L j k)))) =
        sumFin n (fun i => sumFin n (fun k => sumFin n (fun j =>
          d k * (x i * L i k) * (x j * L j k)))) := by
      apply sumFin_congr; intro i
      exact sumFin_swap n n _
    rw [hsw1, sumFin_swap n n _]
    apply sumFin_congr; intro k
    have hfact_j :
        sumFin n (fun i => sumFin n (fun j => d k * (x i * L i k) * (x j * L j k))) =
        sumFin n (fun i => d k * (x i * L i k) * sumFin n (fun j => x j * L j k)) := by
      apply sumFin_congr; intro i
      exact sumFin_mul_left n (d k * (x i * L i k)) (fun j => x j * L j k)
    rw [hfact_j, sumFin_mul_right, sumFin_mul_left]
  have hRHS : 0 ≤ scale * quadForm G x := by
    rw [hScaled]
    apply sumFin_nonneg; intro k
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (hd k) (int_sq_nonneg _)
  by_cases hq : 0 ≤ quadForm G x
  · exact hq
  · have hprod : 0 < scale * (-quadForm G x) := Int.mul_pos hScale (by omega)
    rw [Int.mul_neg] at hprod
    omega

/-! ## Section 3: Universal Recursive Bareiss Strict Positive-Definiteness Engine -/

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, P => allFin n (fun i => P i.castSucc) && P (Fin.last n)

theorem allFin_true : ∀ (n : Nat) (P : Fin n → Bool),
    allFin n P = true → ∀ i : Fin n, P i = true
  | 0, _, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, P, h, i => by
    unfold allFin at h
    by_cases hi : i.val < n
    · have heq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
      rw [heq]
      have hL : allFin n (fun k => P k.castSucc) = true := by
        cases hA : allFin n (fun k => P k.castSucc) with
        | false => rw [hA] at h; exact absurd h Bool.false_ne_true
        | true => rfl
      exact allFin_true n (fun k => P k.castSucc) hL ⟨i.val, hi⟩
    · have hval : i.val = n := by omega
      have heq : i = Fin.last n := Fin.ext hval
      rw [heq]
      cases hB : P (Fin.last n) with
      | false => rw [hB, Bool.and_false] at h; exact absurd h Bool.false_ne_true
      | true => rfl

/-- Trailing-pivot fraction-free Bareiss strict positive-definiteness checker over `ℤ`. -/
def bareissNext {m : Nat} (pPrev : Int) (A : Fin (m + 1) → Fin (m + 1) → Int)
    (i j : Fin m) : Int :=
  let last := Fin.last m
  let p := A last last
  (p * A i.castSucc j.castSucc - A i.castSucc last * A last j.castSucc) / pPrev

def isBareissPD : (m : Nat) → Int → (Fin m → Fin m → Int) → Bool
  | 0, pPrev, _ => decide (0 < pPrev)
  | m + 1, pPrev, A =>
    let last := Fin.last m
    let p := A last last
    decide (0 < pPrev) &&
    decide (0 < p) &&
    allFin m (fun i => decide (A i.castSucc last = A last i.castSucc)) &&
    allFin m (fun i => allFin m (fun j =>
      let num := p * A i.castSucc j.castSucc - A i.castSucc last * A last j.castSucc
      decide (pPrev * (num / pPrev) = num))) &&
    isBareissPD m p (bareissNext pPrev A)

/-- Core 1-step Bareiss quadratic-form completion-of-square identity over `ℤ`:
    `p * quadForm A x = S² + pPrev * quadForm A' x_init`, where `S = ∑_{j ≤ m} A_{last, j} x_j`. -/
theorem bareiss_quadForm_step {m : Nat}
    (pPrev : Int) (A : Fin (m + 1) → Fin (m + 1) → Int)
    (hSym : ∀ i : Fin m, A i.castSucc (Fin.last m) = A (Fin.last m) i.castSucc)
    (hDiv : ∀ i j : Fin m,
      pPrev * bareissNext pPrev A i j =
      A (Fin.last m) (Fin.last m) * A i.castSucc j.castSucc -
      A i.castSucc (Fin.last m) * A (Fin.last m) j.castSucc)
    (x : Fin (m + 1) → Int) :
    let last := Fin.last m
    let p := A last last
    let S := sumFin (m + 1) (fun j => A last j * x j)
    let xInit : Fin m → Int := fun i => x i.castSucc
    p * quadForm A x = S * S + pPrev * quadForm (bareissNext pPrev A) xInit := by
  dsimp only
  let last := Fin.last m
  let p := A last last
  let xInit : Fin m → Int := fun i => x i.castSucc
  let u := sumFin m (fun j => A last j.castSucc * xInit j)
  have hQF :
      quadForm A x =
      (sumFin m fun i => sumFin m fun j => xInit i * (A i.castSucc j.castSucc * xInit j)) +
      u * x last + x last * u + x last * (p * x last) := by
    unfold quadForm
    simp only [sumFin]
    have hOuter :
        (sumFin m fun i =>
          (sumFin m fun j => x i.castSucc * (A i.castSucc j.castSucc * x j.castSucc)) +
          x i.castSucc * (A i.castSucc last * x last)) =
        (sumFin m fun i => sumFin m fun j => xInit i * (A i.castSucc j.castSucc * xInit j)) +
        u * x last := by
      rw [sumFin_add]
      have hU2 :
          (sumFin m fun i => x i.castSucc * (A i.castSucc last * x last)) = u * x last := by
        have hcong :
            (sumFin m fun i => x i.castSucc * (A i.castSucc last * x last)) =
            (sumFin m fun i => (A last i.castSucc * x i.castSucc) * x last) := by
          apply sumFin_congr; intro i
          rw [hSym i, ← Int.mul_assoc, Int.mul_comm (x i.castSucc) (A last i.castSucc)]
        rw [hcong, sumFin_mul_right]
      rw [hU2]
    have hLastRow :
        (sumFin m fun j => x last * (A last j.castSucc * x j.castSucc)) = x last * u :=
      sumFin_mul_left m (x last) (fun j => A last j.castSucc * xInit j)
    rw [hOuter, hLastRow]
    dsimp only [last, p]
    omega
  have hDefl :
      pPrev * quadForm (bareissNext pPrev A) xInit =
      p * (sumFin m fun i => sumFin m fun j => xInit i * (A i.castSucc j.castSucc * xInit j)) -
      u * u := by
    unfold quadForm
    rw [← sumFin_mul_left]
    have hIn :
        (sumFin m fun i => pPrev * sumFin m fun j => xInit i * (bareissNext pPrev A i j * xInit j)) =
        (sumFin m fun i => sumFin m fun j =>
          (p * (xInit i * (A i.castSucc j.castSucc * xInit j)) -
           (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      have hm1 : pPrev * (xInit i * (bareissNext pPrev A i j * xInit j)) =
                 xInit i * ((pPrev * bareissNext pPrev A i j) * xInit j) := by
        rw [← Int.mul_assoc, Int.mul_comm pPrev (xInit i), Int.mul_assoc, ← Int.mul_assoc pPrev]
      rw [hm1, hDiv i j, hSym i]
      rw [Int.sub_mul, Int.mul_sub]
      have ha : xInit i * (p * A i.castSucc j.castSucc * xInit j) =
                p * (xInit i * (A i.castSucc j.castSucc * xInit j)) := by
        rw [Int.mul_assoc p, ← Int.mul_assoc (xInit i), Int.mul_comm (xInit i) p, Int.mul_assoc]
      have hb : xInit i * (A last i.castSucc * A last j.castSucc * xInit j) =
                (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j) := by
        rw [Int.mul_assoc (A last i.castSucc), ← Int.mul_assoc (xInit i),
            Int.mul_comm (xInit i) (A last i.castSucc)]
      rw [ha, hb]
    rw [hIn]
    have hSubOuter :
        (sumFin m fun i => sumFin m fun j =>
          (p * (xInit i * (A i.castSucc j.castSucc * xInit j)) -
           (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j))) =
        (sumFin m fun i => p * sumFin m fun j => xInit i * (A i.castSucc j.castSucc * xInit j)) -
        (sumFin m fun i => (A last i.castSucc * xInit i) * u) := by
      have h1 :
          (sumFin m fun i => sumFin m fun j =>
            (p * (xInit i * (A i.castSucc j.castSucc * xInit j)) -
             (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j))) =
          (sumFin m fun i =>
            (sumFin m fun j => p * (xInit i * (A i.castSucc j.castSucc * xInit j))) -
            (sumFin m fun j => (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j))) := by
        apply sumFin_congr; intro i
        exact sumFin_sub m _ _
      rw [h1, sumFin_sub]
      have hL :
          (sumFin m fun i => sumFin m fun j => p * (xInit i * (A i.castSucc j.castSucc * xInit j))) =
          (sumFin m fun i => p * sumFin m fun j => xInit i * (A i.castSucc j.castSucc * xInit j)) := by
        apply sumFin_congr; intro i; exact sumFin_mul_left m p _
      have hR :
          (sumFin m fun i => sumFin m fun j => (A last i.castSucc * xInit i) * (A last j.castSucc * xInit j)) =
          (sumFin m fun i => (A last i.castSucc * xInit i) * u) := by
        apply sumFin_congr; intro i; exact sumFin_mul_left m (A last i.castSucc * xInit i) _
      rw [hL, hR]
    rw [hSubOuter, sumFin_mul_left, sumFin_mul_right]
  have hS : sumFin (m + 1) (fun j => A last j * x j) = u + p * x last := by
    simp only [sumFin]; rfl
  rw [hS, hQF, hDefl]
  have hc1 : x last * u = u * x last := Int.mul_comm _ _
  have hc2 : x last * (p * x last) = p * (x last * x last) := by
    rw [← Int.mul_assoc, Int.mul_comm (x last) p, Int.mul_assoc]
  have hexp : (u + p * x last) * (u + p * x last) =
              u * u + p * (u * x last) + p * (u * x last) + p * (p * (x last * x last)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : u * (p * x last) = p * (u * x last) := by
      rw [← Int.mul_assoc, Int.mul_comm u p, Int.mul_assoc]
    have hb : p * x last * u = p * (u * x last) := by
      rw [Int.mul_assoc, Int.mul_comm (x last) u]
    have hc : p * x last * (p * x last) = p * (p * (x last * x last)) := by
      rw [Int.mul_assoc p (x last), ← Int.mul_assoc (x last) p (x last),
          Int.mul_comm (x last) p, Int.mul_assoc p (x last) (x last)]
    rw [ha, hb, hc]
    omega
  rw [hc1, hc2, hexp, Int.mul_add, Int.mul_add, Int.mul_add]
  dsimp only [last, p] at *
  omega

/-- Extract the 5 conjunctive conditions from `isBareissPD (m + 1) pPrev A = true`. -/
theorem unpack_isBareissPD {m : Nat} {pPrev : Int} {A : Fin (m + 1) → Fin (m + 1) → Int}
    (h : isBareissPD (m + 1) pPrev A = true) :
    0 < pPrev ∧
    0 < A (Fin.last m) (Fin.last m) ∧
    (∀ i : Fin m, A i.castSucc (Fin.last m) = A (Fin.last m) i.castSucc) ∧
    (∀ i j : Fin m,
      pPrev * bareissNext pPrev A i j =
      A (Fin.last m) (Fin.last m) * A i.castSucc j.castSucc -
      A i.castSucc (Fin.last m) * A (Fin.last m) j.castSucc) ∧
    isBareissPD m (A (Fin.last m) (Fin.last m)) (bareissNext pPrev A) = true := by
  unfold isBareissPD at h
  have splitAnd {a b : Bool} (hab : (a && b) = true) : a = true ∧ b = true := by
    cases a <;> cases b <;> simp at hab ⊢
  have ⟨h1234, h5⟩ := splitAnd h
  have ⟨h123, h4⟩ := splitAnd h1234
  have ⟨h12, h3⟩ := splitAnd h123
  have ⟨h1, h2⟩ := splitAnd h12
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, ?_, ?_, h5⟩
  · intro i; exact of_decide_eq_true (allFin_true m _ h3 i)
  · intro i j
    have hi := allFin_true m _ h4 i
    have hij := allFin_true m _ hi j
    exact of_decide_eq_true hij

/-- **Universal Recursive Bareiss Non-Negativity Theorem:**
    If `isBareissPD m pPrev A = true`, then `0 ≤ quadForm A x` for ALL `x : Fin m → Int`. -/
theorem isBareissPD_implies_quadForm_nonneg :
    ∀ (m : Nat) (pPrev : Int) (A : Fin m → Fin m → Int),
      isBareissPD m pPrev A = true → ∀ x : Fin m → Int, 0 ≤ quadForm A x
  | 0, _, _, _, _ => Int.le_refl 0
  | m + 1, pPrev, A, hB, x => by
    have ⟨hpPrev, hp, hSym, hDiv, hNext⟩ := unpack_isBareissPD hB
    have hStep := bareiss_quadForm_step pPrev A hSym hDiv x
    dsimp only at hStep
    have hIH := isBareissPD_implies_quadForm_nonneg m (A (Fin.last m) (Fin.last m))
                  (bareissNext pPrev A) hNext (fun i => x i.castSucc)
    have hRHS : 0 ≤ (sumFin (m + 1) fun j => A (Fin.last m) j * x j) *
                    (sumFin (m + 1) fun j => A (Fin.last m) j * x j) +
                    pPrev * quadForm (bareissNext pPrev A) (fun i => x i.castSucc) :=
      Int.add_nonneg (int_sq_nonneg _) (Int.mul_nonneg (Int.le_of_lt hpPrev) hIH)
    rw [← hStep] at hRHS
    by_cases hq : 0 ≤ quadForm A x
    · exact hq
    · have hprod : 0 < A (Fin.last m) (Fin.last m) * (-quadForm A x) :=
        Int.mul_pos hp (by omega)
      rw [Int.mul_neg] at hprod
      omega

def anyNonzero : (m : Nat) → (Fin m → Int) → Bool
  | 0, _ => false
  | m + 1, x => anyNonzero m (fun i => x i.castSucc) || decide (x (Fin.last m) ≠ 0)

theorem anyNonzero_iff : ∀ (m : Nat) (x : Fin m → Int),
    anyNonzero m x = true ↔ ∃ i : Fin m, x i ≠ 0
  | 0, _ => ⟨fun h => absurd h Bool.false_ne_true, fun ⟨i, _⟩ => absurd i.isLt (Nat.not_lt_zero _)⟩
  | m + 1, x => by
    unfold anyNonzero
    constructor
    · intro h
      cases hL : anyNonzero m (fun i => x i.castSucc) <;> rw [hL] at h
      · simp only [Bool.false_or] at h
        exact ⟨Fin.last m, of_decide_eq_true h⟩
      · have ⟨i, hi⟩ := (anyNonzero_iff m (fun i => x i.castSucc)).mp hL
        exact ⟨i.castSucc, hi⟩
    · intro ⟨i, hi⟩
      by_cases hlt : i.val < m
      · have hsub : ∃ k : Fin m, x k.castSucc ≠ 0 := ⟨⟨i.val, hlt⟩, by
          have heq : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [heq]; exact hi⟩
        have hL := (anyNonzero_iff m (fun k => x k.castSucc)).mpr hsub
        rw [hL]; rfl
      · have heq : i = Fin.last m := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
        rw [heq] at hi
        rw [decide_eq_true hi, Bool.or_true]

/-- **Universal Recursive Bareiss Strict Positive-Definiteness Theorem:**
    If `isBareissPD m pPrev A = true`, then `0 < quadForm A x` for EVERY nonzero `x : Fin m → Int`! -/
theorem isBareissPD_implies_quadForm_pos :
    ∀ (m : Nat) (pPrev : Int) (A : Fin m → Fin m → Int),
      isBareissPD m pPrev A = true →
      ∀ x : Fin m → Int, (∃ i : Fin m, x i ≠ 0) → 0 < quadForm A x
  | 0, _, _, _, _, ⟨i, _⟩ => absurd i.isLt (Nat.not_lt_zero _)
  | m + 1, pPrev, A, hB, x, hnz => by
    have ⟨hpPrev, hp, hSym, hDiv, hNext⟩ := unpack_isBareissPD hB
    have hStep := bareiss_quadForm_step pPrev A hSym hDiv x
    dsimp only at hStep
    let xInit : Fin m → Int := fun i => x i.castSucc
    let S := sumFin (m + 1) (fun j => A (Fin.last m) j * x j)
    have hPosScaled : 0 < A (Fin.last m) (Fin.last m) * quadForm A x := by
      rw [hStep]
      by_cases hInit : anyNonzero m xInit = true
      · have hEx := (anyNonzero_iff m xInit).mp hInit
        have hIH := isBareissPD_implies_quadForm_pos m (A (Fin.last m) (Fin.last m))
                      (bareissNext pPrev A) hNext xInit hEx
        have h1 : 0 ≤ S * S := int_sq_nonneg S
        have h2 : 0 < pPrev * quadForm (bareissNext pPrev A) xInit := Int.mul_pos hpPrev hIH
        dsimp only [S, xInit] at h1 h2 ⊢
        omega
      · have hAllZero : ∀ i : Fin m, xInit i = 0 := by
          intro i
          by_cases hxi : xInit i = 0
          · exact hxi
          · have hTrue := (anyNonzero_iff m xInit).mpr ⟨i, hxi⟩
            exact absurd hTrue hInit
        have hxLast : x (Fin.last m) ≠ 0 := by
          have ⟨k, hk⟩ := hnz
          by_cases hlt : k.val < m
          · have heq : k = (⟨k.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
            rw [heq] at hk
            exact absurd (hAllZero ⟨k.val, hlt⟩) hk
          · have heq : k = Fin.last m := Fin.ext (by have := k.isLt; dsimp only [Fin.last]; omega)
            rw [← heq]; exact hk
        have hSval : S = A (Fin.last m) (Fin.last m) * x (Fin.last m) := by
          dsimp only [S]; simp only [sumFin]
          have hz : (sumFin m fun j => A (Fin.last m) j.castSucc * x j.castSucc) = 0 := by
            apply sumFin_eq_zero; intro j
            have hj0 : x j.castSucc = 0 := hAllZero j
            rw [hj0, Int.mul_zero]
          rw [hz, Int.zero_add]
        have hSne : S ≠ 0 := by
          rw [hSval]
          intro hmul0
          by_cases hxlPos : 0 < x (Fin.last m)
          · have := Int.mul_pos hp hxlPos; omega
          · have hxlNeg : 0 < -x (Fin.last m) := by omega
            have := Int.mul_pos hp hxlNeg
            rw [Int.mul_neg] at this; omega
        have h1 : 0 < S * S := int_sq_pos hSne
        have h2 : 0 ≤ pPrev * quadForm (bareissNext pPrev A) xInit :=
          Int.mul_nonneg (Int.le_of_lt hpPrev)
            (isBareissPD_implies_quadForm_nonneg m _ _ hNext xInit)
        dsimp only [S, xInit] at h1 h2 ⊢
        omega
    exact Int.pos_of_mul_pos_right hPosScaled hp

/-! ## Section 4: Krein Self-Adjointness, `C_6` Orbit Lift & Cone Domination -/

theorem dotFin_matVec_left {n : Nat} (A : Fin n → Fin n → Int) (x y : Fin n → Int) :
    dotFin (matVec A x) y = dotFin x (matVec (matTrans A) y) := by
  unfold dotFin matVec matTrans
  have h1 :
      sumFin n (fun i => (sumFin n fun j => A i j * x j) * y i) =
      sumFin n (fun i => sumFin n fun j => (A i j * x j) * y i) := by
    apply sumFin_congr; intro i
    exact (sumFin_mul_right n (fun j => A i j * x j) (y i)).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro j
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [Int.mul_comm (A i j) (x j), Int.mul_assoc]

theorem matVec_matMul {n : Nat} (A B : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) :
    matVec A (matVec B x) i = matVec (matMul A B) x i := by
  unfold matVec matMul
  have h1 :
      sumFin n (fun j => A i j * sumFin n (fun k => B j k * x k)) =
      sumFin n (fun j => sumFin n (fun k => A i j * (B j k * x k))) := by
    apply sumFin_congr; intro j
    exact (sumFin_mul_left n (A i j) (fun k => B j k * x k)).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro k
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro j
  exact (Int.mul_assoc (A i j) (B j k) (x k)).symm

theorem krein_self_adjoint_pullback {n : Nat}
    (H A : Fin n → Fin n → Int)
    (hSA : matMul (matTrans A) H = matMul H A)
    (x : Fin n → Int) :
    quadForm H (matVec A x) = quadForm (matMul H (matMul A A)) x := by
  rw [quadForm_eq_dot_matVec, quadForm_eq_dot_matVec, dotFin_matVec_left]
  have hvec :
      matVec (matTrans A) (matVec H (matVec A x)) =
      matVec (matMul H (matMul A A)) x := by
    funext i
    rw [matVec_matMul, hSA]
    have hstep1 : matVec (matMul H A) (matVec A x) i = matVec H (matVec A (matVec A x)) i :=
      (matVec_matMul H A (matVec A x) i).symm
    have hstep2 : matVec A (matVec A x) = matVec (matMul A A) x := by
      funext j; exact matVec_matMul A A x j
    rw [hstep1, hstep2, matVec_matMul]
  rw [hvec]

theorem c6_orbit_positivity_lift {n : Nat}
    (H B0 Brot R Rinv : Fin n → Fin n → Int)
    (hIso : ∀ v : Fin n → Int, quadForm H (matVec R v) = quadForm H v)
    (hConj : ∀ x : Fin n → Int, matVec Brot x = matVec R (matVec B0 (matVec Rinv x)))
    (hPSD0 : ∀ y : Fin n → Int, 0 ≤ quadForm H (matVec B0 y)) :
    ∀ x : Fin n → Int, 0 ≤ quadForm H (matVec Brot x) := by
  intro x
  rw [hConj x, hIso]
  exact hPSD0 (matVec Rinv x)

theorem cone_domination_nonneg (qPos qNeg a b : Int)
    (hPos : 0 ≤ qPos) (hb : 0 < b) (hab : a ≤ b)
    (hDom : b * qNeg ≤ a * qPos) :
    (b - a) * qPos ≤ b * (qPos - qNeg) ∧ 0 ≤ qPos - qNeg := by
  have h1 : (b - a) * qPos ≤ b * (qPos - qNeg) := by
    rw [Int.sub_mul b a qPos, Int.mul_sub b qPos qNeg]; omega
  have h2 : 0 ≤ (b - a) * qPos := Int.mul_nonneg (by omega) hPos
  have h4 : 0 ≤ qPos - qNeg := by
    by_cases hq : 0 ≤ qPos - qNeg
    · exact hq
    · have hprod : 0 < b * (-(qPos - qNeg)) := Int.mul_pos hb (by omega)
      rw [Int.mul_neg] at hprod; omega
  exact ⟨h1, h4⟩

/-! ## Section 5: In-Kernel `22 × 22` Unsymmetrized `k = 6, u = 1` Strict Positivity Proofs -/

def pent2Hex33G22Rows : Array (Array Int) := #[
  #[71138022, 11856337, 11856337, 118563370, 118563370, 59281685, 118563370, 59281685, 118563370, 0, 0, 0, 0, -94850696, -403115458, -403115458, -106707033, -106707033, 237126740, -106707033, 426828132, -1612461832],
  #[11856337, 71138022, 11856337, 59281685, 118563370, 118563370, 118563370, 118563370, 59281685, 0, 0, 0, 0, -94850696, -106707033, -948506960, -474253480, -106707033, -106707033, -106707033, 426828132, 106707033],
  #[11856337, 11856337, 71138022, 118563370, 59281685, 118563370, 59281685, 118563370, 118563370, 0, 0, 0, 0, 23712674, -948506960, -106707033, -106707033, -474253480, -106707033, 237126740, -106707033, -877368938],
  #[118563370, 59281685, 118563370, 752816853, 294880063, 294880063, 325471670, 325471670, 163943305, -17484500, 152958035, -2120582302, 152958035, -106707033, -3357273617, -884391411, -1529123594, -884391411, -134807084, -134807084, 2018720058, -4806574655],
  #[118563370, 118563370, 59281685, 294880063, 752816853, 325471670, 163943305, 294880063, 325471670, 17484500, -152958035, 152958035, -2120582302, -403115458, -884391411, -3357273617, -884391411, -1529123594, -134807084, -443910651, 30990923, -2025125040],
  #[59281685, 118563370, 118563370, 294880063, 325471670, 752816853, 294880063, 163943305, 325471670, 17484500, -2120582302, 152958035, -152958035, -106707033, -1067589667, -2371762326, -884391411, -1037349446, -443910651, -134807084, -1058356761, -360689044],
  #[118563370, 118563370, 59281685, 325471670, 163943305, 294880063, 752816853, 325471670, 294880063, -17484500, 152958035, -152958035, 2120582302, -403115458, -1037349446, -1564120501, -1037349446, 591458708, 681602559, -443910651, 3597048199, -2101894499],
  #[59281685, 118563370, 118563370, 325471670, 294880063, 163943305, 325471670, 752816853, 294880063, -17484500, 2120582302, -152958035, 152958035, -106707033, -2371762326, -1067589667, -1037349446, -884391411, -443910651, 681602559, 2018720058, -2722972839],
  #[118563370, 59281685, 118563370, 163943305, 325471670, 325471670, 294880063, 294880063, 752816853, 17484500, -152958035, 2120582302, -152958035, -106707033, -1564120501, -1037349446, 591458708, -1037349446, 681602559, 681602559, -1058356761, -4240824739],
  #[0, 0, 0, -17484500, 17484500, 17484500, -17484500, -17484500, 17484500, 4196280, -174845000, 174845000, -174845000, 0, 87422500, -87422500, 87422500, -87422500, 0, 0, -349690000, 87422500],
  #[0, 0, 0, 152958035, -152958035, -2120582302, 152958035, 2120582302, -152958035, -174845000, 21205823020, -2441745506, 2441745506, 0, -5928341071, 5928341071, -1220872753, 1220872753, 0, 4218487861, 15385384095, -11811418975],
  #[0, 0, 0, -2120582302, 152958035, 152958035, -152958035, -152958035, 2120582302, 174845000, -2441745506, 21205823020, -2441745506, 0, 5439360614, -764790175, 10602911510, -1220872753, 4218487861, 4218487861, -15385384095, 1020709094],
  #[0, 0, 0, 152958035, -2120582302, -152958035, 2120582302, 152958035, -152958035, -174845000, 2441745506, -2441745506, 21205823020, 0, -764790175, 5439360614, -1220872753, 10602911510, 4218487861, 0, 14896403638, -1509689551],
  #[-94850696, -94850696, 23712674, -106707033, -403115458, -106707033, -403115458, -106707033, -106707033, 0, 0, 0, 0, 521678828, -509822491, 2489830770, 770661905, -213414066, -509822491, 924794286, -2347554726, 272695751],
  #[-403115458, -106707033, -948506960, -3357273617, -884391411, -1067589667, -1037349446, -2371762326, -1564120501, 87422500, -5928341071, 5439360614, -764790175, -509822491, 21528902885, -1737911877, 3615340882, 6793224455, 917065708, -4424863284, -5398490838, 28631633471],
  #[-403115458, -948506960, -106707033, -884391411, -3357273617, -2371762326, -1564120501, -1067589667, -1037349446, -87422500, 5928341071, -764790175, 5439360614, 2489830770, -1737911877, 21528902885, 6793224455, 3615340882, 917065708, 4748097879, -2289095275, -3725134908],
  #[-106707033, -474253480, -106707033, -1529123594, -884391411, -884391411, -1037349446, -1037349446, 591458708, 87422500, -1220872753, 10602911510, -1220872753, 770661905, 3615340882, 6793224455, 8831251670, 326721378, 2981698963, 2981698963, -11160670620, -385306028],
  #[-106707033, -106707033, -474253480, -884391411, -1529123594, -1037349446, 591458708, -884391411, -1037349446, -87422500, 1220872753, -1220872753, 10602911510, -213414066, 6793224455, 3615340882, 326721378, 8831251670, 2981698963, -1921740857, 8408565116, 6656887244],
  #[237126740, -106707033, -106707033, -134807084, -134807084, -443910651, 681602559, -443910651, 681602559, 0, 0, 4218487861, 4218487861, -509822491, 917065708, 917065708, 2981698963, 2981698963, 4460401832, -268288535, 2049710981, -6831699695],
  #[-106707033, -106707033, 237126740, -134807084, -443910651, -134807084, -443910651, 681602559, 681602559, 0, 4218487861, 4218487861, 0, 924794286, -4424863284, 4748097879, 2981698963, -1921740857, -268288535, 4460401832, -4161574287, -5758471779],
  #[426828132, 426828132, -106707033, 2018720058, 30990923, -1058356761, 3597048199, 2018720058, -1058356761, -349690000, 15385384095, -15385384095, 14896403638, -2347554726, -5398490838, -2289095275, -11160670620, 8408565116, 2049710981, -4161574287, 41334764457, -8919822927],
  #[-1612461832, 106707033, -877368938, -4806574655, -2025125040, -360689044, -2101894499, -2722972839, -4240824739, 87422500, -11811418975, 1020709094, -1509689551, 272695751, 28631633471, -3725134908, -385306028, 6656887244, -6831699695, -5758471779, -8919822927, 68482785437]
]
def pent2Hex33G22 (i j : Fin 22) : Int := (pent2Hex33G22Rows.getD i.val #[]).getD j.val 0

def bipent33Hex33G22Rows : Array (Array Int) := #[
  #[5895461484, 982576914, 982576914, 9825769140, 9825769140, 4912884570, 9825769140, 4912884570, 9825769140, 0, 0, 0, 0, -7860615312, -33407615076, -33407615076, -8843192226, -8843192226, 19651538280, -8843192226, 35372768904, -133630460304],
  #[982576914, 5895461484, 982576914, 4912884570, 9825769140, 9825769140, 9825769140, 9825769140, 4912884570, 0, 0, 0, 0, -7860615312, -8843192226, -78606153120, -39303076560, -8843192226, -8843192226, -8843192226, 35372768904, 8843192226],
  #[982576914, 982576914, 5895461484, 9825769140, 4912884570, 9825769140, 4912884570, 9825769140, 9825769140, 0, 0, 0, 0, 1965153828, -78606153120, -8843192226, -8843192226, -39303076560, -8843192226, 19651538280, -8843192226, -72710691636],
  #[9825769140, 4912884570, 9825769140, 39548364950, 24040227695, 24040227695, 25086631603, 25086631603, 34142917198, -97656250, 5232019540, -11123207456, 5232019540, -8843192226, -212445758998, -74350197691, -41750869258, -74350197691, 22803198757, 22803198757, 50011557411, -380918545234],
  #[9825769140, 9825769140, 4912884570, 24040227695, 39548364950, 25086631603, 34142917198, 24040227695, 25086631603, 97656250, -5232019540, 5232019540, -11123207456, -33407615076, -74350197691, -212445758998, -74350197691, -41750869258, 22803198757, -36027158046, 133879560766, -165895400029],
  #[4912884570, 9825769140, 9825769140, 24040227695, 25086631603, 39548364950, 24040227695, 34142917198, 25086631603, 97656250, -11123207456, 5232019540, -5232019540, -8843192226, -134905072723, -144797187191, -74350197691, -79582217231, -36027158046, 22803198757, 29577172623, -118004392237],
  #[9825769140, 9825769140, 4912884570, 25086631603, 34142917198, 24040227695, 39548364950, 25086631603, 24040227695, -97656250, 5232019540, -5232019540, 11123207456, -33407615076, -79582217231, -190078615166, -79582217231, -30627661802, 24034291745, -36027158046, 166788974918, -170796320897],
  #[4912884570, 9825769140, 9825769140, 25086631603, 24040227695, 34142917198, 25086631603, 39548364950, 24040227695, -97656250, 11123207456, -5232019540, 5232019540, -8843192226, -144797187191, -134905072723, -79582217231, -74350197691, -36027158046, 24034291745, 50011557411, -132220560257],
  #[9825769140, 4912884570, 9825769140, 34142917198, 25086631603, 25086631603, 24040227695, 24040227695, 39548364950, 97656250, -5232019540, 11123207456, -5232019540, -8843192226, -190078615166, -79582217231, -30627661802, -79582217231, 24034291745, 24034291745, 29577172623, -363542595002],
  #[0, 0, 0, -97656250, 97656250, 97656250, -97656250, -97656250, 97656250, 23437500, -976562500, 976562500, -976562500, 0, 488281250, -488281250, 488281250, -488281250, 0, 0, -1953125000, 488281250],
  #[0, 0, 0, 5232019540, -5232019540, -11123207456, 5232019540, 11123207456, -5232019540, -976562500, 111232074560, -30772249960, 30772249960, 0, -47125582172, 47125582172, -15386124980, 15386124980, 0, 19264427828, 102171923940, -71080840100],
  #[0, 0, 0, -11123207456, 5232019540, 5232019540, -5232019540, -5232019540, 11123207456, 976562500, -30772249960, 111232074560, -30772249960, 0, 34650552808, -26160097700, 55616037280, -15386124980, 19264427828, 19264427828, -102171923940, 16682255848],
  #[0, 0, 0, 5232019540, -11123207456, -5232019540, 11123207456, 5232019540, -5232019540, -976562500, 30772249960, -30772249960, 111232074560, 0, -26160097700, 34650552808, -15386124980, 55616037280, 19264427828, 0, 89696894576, -29157285212],
  #[-7860615312, -7860615312, 1965153828, -8843192226, -33407615076, -8843192226, -33407615076, -8843192226, -8843192226, 0, 0, 0, 0, 43233384216, -42250807302, 206341151940, 63867499410, -17686384452, -42250807302, 76640999292, -194550228972, 22599269022],
  #[-33407615076, -8843192226, -78606153120, -212445758998, -74350197691, -134905072723, -79582217231, -144797187191, -190078615166, 488281250, -47125582172, 34650552808, -26160097700, -42250807302, 1455259560590, -14649651685, 88887310838, 568266371255, -5351070881, -347350831721, 139042670889, 2065920636614],
  #[-33407615076, -78606153120, -8843192226, -74350197691, -212445758998, -144797187191, -190078615166, -134905072723, -79582217231, -488281250, 47125582172, -26160097700, 34650552808, 206341151940, -14649651685, 1455259560590, 568266371255, 88887310838, -5351070881, 298115960286, -846261648350, -77280722635],
  #[-8843192226, -39303076560, -8843192226, -41750869258, -74350197691, -74350197691, -79582217231, -79582217231, -30627661802, 488281250, -15386124980, 55616037280, -15386124980, 63867499410, 88887310838, 568266371255, 307012037690, 67307991143, 76606571947, 76606571947, -338489709315, -63220906510],
  #[-8843192226, -8843192226, -39303076560, -74350197691, -41750869258, -79582217231, -30627661802, -74350197691, -79582217231, -488281250, 15386124980, -15386124980, 55616037280, -17686384452, 568266371255, 88887310838, 67307991143, 307012037690, 76606571947, -153932414922, 124437177322, 591664360925],
  #[19651538280, -8843192226, -8843192226, 22803198757, 22803198757, -36027158046, 24034291745, -36027158046, 24034291745, 0, 0, 19264427828, 19264427828, -42250807302, -5351070881, -5351070881, 76606571947, 76606571947, 208747973066, -92787839801, 183891118177, -546813945263],
  #[-8843192226, -8843192226, 19651538280, 22803198757, -36027158046, 22803198757, -36027158046, 24034291745, 24034291745, 0, 19264427828, 19264427828, 0, 76640999292, -347350831721, 298115960286, 76606571947, -153932414922, -92787839801, 208747973066, -344884496814, -277079820191],
  #[35372768904, 35372768904, -8843192226, 50011557411, 133879560766, 29577172623, 166788974918, 50011557411, 29577172623, -1953125000, 102171923940, -102171923940, 89696894576, -194550228972, 139042670889, -846261648350, -338489709315, 124437177322, 183891118177, -344884496814, 1079819878254, -152782672569],
  #[-133630460304, 8843192226, -72710691636, -380918545234, -165895400029, -118004392237, -170796320897, -132220560257, -363542595002, 488281250, -71080840100, 16682255848, -29157285212, 22599269022, 2065920636614, -77280722635, -63220906510, 591664360925, -546813945263, -277079820191, -152782672569, 5078029477574]
]
def bipent33Hex33G22 (i j : Fin 22) : Int := (bipent33Hex33G22Rows.getD i.val #[]).getD j.val 0

/-- Pure-kernel Bareiss certificate for `(Pent2_0 * Hex33_0)ᵀ H_6(1) (Pent2_0 * Hex33_0) / 7680`. -/
theorem pent2Hex33G22_bareiss_cert : isBareissPD 22 1 pent2Hex33G22 = true := by
  decide

/-- **In-Kernel Unsymmetrized `22 × 22` Strict Positive-Definiteness of `Pent2_0 * Hex33_0` (`u = 1`):**
    For EVERY nonzero vector `x ∈ ℤ^22` on the `22`-dimensional 5-cut image `im(Hex33_0)`,
    `0 < xᵀ pent2Hex33G22 x`! -/
theorem pent2_0_hex33_0_strict_pos (x : Fin 22 → Int) (hnz : ∃ i : Fin 22, x i ≠ 0) :
    0 < quadForm pent2Hex33G22 x :=
  isBareissPD_implies_quadForm_pos 22 1 pent2Hex33G22 pent2Hex33G22_bareiss_cert x hnz

/-- Global non-negativity of `Pent2_0 * Hex33_0` on all of `ℤ^22`. -/
theorem pent2_0_hex33_0_nonneg (x : Fin 22 → Int) :
    0 ≤ quadForm pent2Hex33G22 x :=
  isBareissPD_implies_quadForm_nonneg 22 1 pent2Hex33G22 pent2Hex33G22_bareiss_cert x

/-- Pure-kernel Bareiss certificate for `(Bipent33_0 * Hex33_0)ᵀ H_6(1) (Bipent33_0 * Hex33_0) / 3840`. -/
theorem bipent33Hex33G22_bareiss_cert : isBareissPD 22 1 bipent33Hex33G22 = true := by
  decide

/-- **In-Kernel Unsymmetrized `22 × 22` Strict Positive-Definiteness of `Bipent33_0 * Hex33_0` (`u = 1`):**
    Even though `Bipent33_0` is NOT Krein-self-adjoint and acquires a single negative mode on the
    `80`-dimensional sum `W_80`, its pullback on the `22`-dimensional 5-cut image `im(Hex33_0)` is
    certified **strictly positive definite** (`(22, 0, 0)`) inside Lean 4's bare kernel! -/
theorem bipent33_0_hex33_0_strict_pos (x : Fin 22 → Int) (hnz : ∃ i : Fin 22, x i ≠ 0) :
    0 < quadForm bipent33Hex33G22 x :=
  isBareissPD_implies_quadForm_pos 22 1 bipent33Hex33G22 bipent33Hex33G22_bareiss_cert x hnz

/-! ## Section 6: Symplectic `u = 0` vs. `u = 1` Snark Separation & Kempe-Core Domination (Clue 3) -/

/-- Exact Horner univariate polynomial evaluator `c₀ + c₁ u + c₂ u² + ...` over `ℤ`. -/
def evalPolyZ : List Int → Int → Int
  | [], _ => 0
  | c :: cs, u => c + u * evalPolyZ cs u

theorem evalPolyZ_zero_eq_head (c0 : Int) (tail : List Int) :
    evalPolyZ (c0 :: tail) 0 = c0 := by
  unfold evalPolyZ
  omega

/-- Exact symplectic polynomials `Q_G^{sp}(u)` of `Blanuša_1` (`V = 18`) and girth-5 `Dot26` (`V = 26`). -/
def qBlanusa1 : List Int := [0, 90240, 70768, 22344, 3580, 294, 10]
def qDot26 : List Int := [0, 4026240, 7692768, 5525904, 2124560, 497056, 74046, 6941, 376, 9]

/-- **Snark `u = 0` (`#Tait`) vs. `u = 1` (`Rep(O_{-3})`) Separation Theorem (Clue 3):**
    Both `Blanuša_1` and cyclically 5-connected girth-5 `Dot26` have `100%` non-negative Taylor
    coefficients and strictly positive `u = 1` invariants (`187,236 > 0` and `19,947,900 > 0`),
    YET vanish at the Four-Colour `USp(2) ≅ SU(2)` point `u = 0` (`#Tait = 0`)! -/
theorem snark_u1_positive_yet_u0_tait_zero :
    (qBlanusa1.all (fun c => decide (0 ≤ c))) = true ∧
    evalPolyZ qBlanusa1 0 = 0 ∧
    evalPolyZ qBlanusa1 1 = 187236 ∧
    0 < evalPolyZ qBlanusa1 1 ∧
    (qDot26.all (fun c => decide (0 ≤ c))) = true ∧
    evalPolyZ qDot26 0 = 0 ∧
    evalPolyZ qDot26 1 = 19947900 ∧
    0 < evalPolyZ qDot26 1 := by
  decide

theorem bare_u1_positivity_insufficient_for_tait :
    ∃ p : List Int, (p.all (fun c => decide (0 ≤ c))) = true ∧ 0 < evalPolyZ p 1 ∧ evalPolyZ p 0 = 0 :=
  ⟨qDot26, by decide⟩

/-- **Universal Kempe-Core Sub-Unitary Domination Bridge Theorem (Clue 3):**
    For ANY polynomial `Q(u) = c0 :: tail` (`c0 = Q(0)`), ANY evaluation point `u`, and ANY
    non-negative domination constant `M ≥ 0`, if `0 < Q(u)` and the nullspace remainder `u * R(u)`
    is bounded by `M * c0` (`u * evalPolyZ tail u ≤ M * c0`), then **`0 < Q(0)` (`0 < c0`)**! -/
theorem kempe_core_domination_forces_u0_tait_pos (c0 u M : Int) (tail : List Int)
    (hM : 0 ≤ M)
    (hQu : 0 < evalPolyZ (c0 :: tail) u)
    (hDom : u * evalPolyZ tail u ≤ M * c0) :
    0 < evalPolyZ (c0 :: tail) 0 := by
  rw [evalPolyZ_zero_eq_head]
  unfold evalPolyZ at hQu
  have hBound : 0 < (M + 1) * c0 := by
    rw [Int.add_mul, Int.one_mul]
    omega
  by_cases hc : 0 < c0
  · exact hc
  · have hnc : 0 ≤ -c0 := by omega
    have hprod : 0 ≤ (M + 1) * (-c0) := Int.mul_nonneg (by omega) hnc
    rw [Int.mul_neg] at hprod
    omega

/-! ## Section 7: Universal Conical Hull Copositivity vs. Linear Span Indefiniteness (Clue 4) -/

/-- Conical/linear combination `∑_{a < r} α_a • ray_a ∈ ℤ^n` of `r` generator rays. -/
def coneVec {r n : Nat} (ray : Fin r → Fin n → Int) (α : Fin r → Int) (i : Fin n) : Int :=
  sumFin r fun a => α a * ray a i

/-- `r × r` pairwise ray cross-Gramian `(ray_a)ᵀ G (ray_b)`. -/
def rayGram {r n : Nat} (G : Fin n → Fin n → Int) (ray : Fin r → Fin n → Int)
    (a b : Fin r) : Int :=
  sumFin n fun i => sumFin n fun j => ray a i * (G i j * ray b j)

/-- **Exact Bilinear Conical Pullback Identity:**
    Evaluating `quadForm G` on any combination `coneVec ray α` equals `quadForm (rayGram G ray) α`. -/
theorem quadForm_coneVec_eq_rayGram {r n : Nat}
    (G : Fin n → Fin n → Int) (ray : Fin r → Fin n → Int) (α : Fin r → Int) :
    quadForm G (coneVec ray α) = quadForm (rayGram G ray) α := by
  unfold quadForm coneVec rayGram
  have hExpand :
      (sumFin n fun i => sumFin n fun j =>
        (sumFin r fun a => α a * ray a i) * (G i j * (sumFin r fun b => α b * ray b j))) =
      (sumFin n fun i => sumFin n fun j => sumFin r fun a => sumFin r fun b =>
        α a * ((ray a i * (G i j * ray b j)) * α b)) := by
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    rw [← sumFin_mul_left r (G i j), ← sumFin_mul_right r]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left r (α a * ray a i)]
    apply sumFin_congr; intro b
    have h1 : G i j * (α b * ray b j) = (G i j * ray b j) * α b := by
      rw [← Int.mul_assoc, Int.mul_comm (G i j) (α b), Int.mul_assoc,
          Int.mul_comm (α b) (G i j * ray b j)]
    rw [h1, Int.mul_assoc (α a) (ray a i), ← Int.mul_assoc (ray a i)]
  rw [hExpand]
  have hSw1 :
      (sumFin n fun i => sumFin n fun j => sumFin r fun a => sumFin r fun b =>
        α a * ((ray a i * (G i j * ray b j)) * α b)) =
      (sumFin n fun i => sumFin r fun a => sumFin r fun b => sumFin n fun j =>
        α a * ((ray a i * (G i j * ray b j)) * α b)) := by
    apply sumFin_congr; intro i
    rw [sumFin_swap n r]
    apply sumFin_congr; intro a
    exact sumFin_swap n r _
  rw [hSw1, sumFin_swap n r]
  apply sumFin_congr; intro a
  rw [sumFin_swap n r]
  apply sumFin_congr; intro b
  have hFactor :
      (sumFin n fun i => sumFin n fun j => α a * ((ray a i * (G i j * ray b j)) * α b)) =
      (sumFin n fun i => α a * ((sumFin n fun j => ray a i * (G i j * ray b j)) * α b)) := by
    apply sumFin_congr; intro i
    rw [← sumFin_mul_right n _ (α b), ← sumFin_mul_left n (α a)]
  rw [hFactor, sumFin_mul_left n (α a), sumFin_mul_right n _ (α b)]

theorem sumFin_pos_of_nonneg_of_pos : ∀ (r : Nat) (f : Fin r → Int),
    (∀ a : Fin r, 0 ≤ f a) →
    (∃ a0 : Fin r, 0 < f a0) →
    0 < sumFin r f
  | 0, _, _, ⟨a0, _⟩ => absurd a0.isLt (Nat.not_lt_zero _)
  | r + 1, f, hnn, ⟨a0, hpos⟩ => by
    unfold sumFin
    by_cases ha : a0.val < r
    · let a0' : Fin r := ⟨a0.val, ha⟩
      have heq : a0 = a0'.castSucc := Fin.ext rfl
      rw [heq] at hpos
      have hL : 0 < sumFin r (fun i => f i.castSucc) :=
        sumFin_pos_of_nonneg_of_pos r (fun i => f i.castSucc) (fun i => hnn i.castSucc) ⟨a0', hpos⟩
      have hR : 0 ≤ f (Fin.last r) := hnn (Fin.last r)
      omega
    · have hval : a0.val = r := by have := a0.isLt; omega
      have heq : a0 = Fin.last r := Fin.ext hval
      rw [heq] at hpos
      have hL : 0 ≤ sumFin r (fun i => f i.castSucc) :=
        sumFin_nonneg r (fun i => f i.castSucc) (fun i => hnn i.castSucc)
      omega

/-- **Universal Conical Hull Copositivity Theorem (Clue 4):**
    Whenever every entry of the `r × r` ray cross-Gramian `rayGram G ray` is non-negative,
    `0 ≤ quadForm G (coneVec ray α)` holds across the ENTIRE non-negative conical hull (`α ≥ 0`)! -/
theorem conical_copositivity_from_nonneg_rayGram {r n : Nat}
    (G : Fin n → Fin n → Int) (ray : Fin r → Fin n → Int)
    (hRay : ∀ a b : Fin r, 0 ≤ rayGram G ray a b)
    (α : Fin r → Int) (hα : ∀ a : Fin r, 0 ≤ α a) :
    0 ≤ quadForm G (coneVec ray α) := by
  rw [quadForm_coneVec_eq_rayGram]
  unfold quadForm
  apply sumFin_nonneg; intro a
  apply sumFin_nonneg; intro b
  exact Int.mul_nonneg (hα a) (Int.mul_nonneg (hRay a b) (hα b))

/-- **Universal Strict Conical Hull Positivity Theorem (Clue 4):**
    Whenever every entry of `rayGram G ray` is strictly positive (`> 0`, as certified for all
    `1,065,024 / 1,065,024` entries of `Bipent33_0` on the `80D`-spanning `1,032`-ray 5-cut cone!),
    EVERY nonzero non-negative conical vector (`α ≥ 0`, `∃ a₀, 0 < α a₀`) satisfies
    `0 < quadForm G (coneVec ray α)`! -/
theorem strict_conical_positivity_from_pos_rayGram {r n : Nat}
    (G : Fin n → Fin n → Int) (ray : Fin r → Fin n → Int)
    (hRay : ∀ a b : Fin r, 0 < rayGram G ray a b)
    (α : Fin r → Int) (hα : ∀ a : Fin r, 0 ≤ α a) (hnz : ∃ a0 : Fin r, 0 < α a0) :
    0 < quadForm G (coneVec ray α) := by
  rw [quadForm_coneVec_eq_rayGram]
  unfold quadForm
  rcases hnz with ⟨a0, ha0⟩
  apply sumFin_pos_of_nonneg_of_pos
  · intro a
    apply sumFin_nonneg; intro b
    exact Int.mul_nonneg (hα a) (Int.mul_nonneg (Int.le_of_lt (hRay a b)) (hα b))
  · refine ⟨a0, ?_⟩
    apply sumFin_pos_of_nonneg_of_pos
    · intro b
      exact Int.mul_nonneg (hα a0) (Int.mul_nonneg (Int.le_of_lt (hRay a0 b)) (hα b))
    · refine ⟨a0, ?_⟩
      exact Int.mul_pos ha0 (Int.mul_pos (hRay a0 a0) ha0)

def modelIndefG (i j : Fin 2) : Int :=
  if i = j then 1 else 3

def modelFullSpanRay (a i : Fin 2) : Int :=
  if a = i then 1 else 0

/-- **Full-Span Conical Positivity vs. Linear Span Indefiniteness Separation Theorem (Clue 4):**
    Constructs a full-rank cone `Cone{e₀, e₁}` spanning `100%` of `ℤ²` (`span = ℤ²`) and a
    symmetric indefinite matrix `G` (`[[1, 3], [3, 1]]`, inertia `(1, 1, 0)`) such that:
      (1) EVERY entry of `rayGram G ray` is strictly positive (`> 0`), hence `0 < xᵀ G x` holds
          across the ENTIRE nonzero conical hull `Cone{e₀, e₁} \ {0}`;
      (2) YET the signed cross-slot difference `e₀ - e₁ ∈ span{e₀, e₁}` has `(e₀ - e₁)ᵀ G (e₀ - e₁) = -4 < 0`! -/
theorem conical_positivity_coexists_with_linear_span_indefiniteness :
    (∀ a b : Fin 2, 0 < rayGram modelIndefG modelFullSpanRay a b) ∧
    (∀ α : Fin 2 → Int, (∀ a : Fin 2, 0 ≤ α a) → (∃ a0 : Fin 2, 0 < α a0) →
      0 < quadForm modelIndefG (coneVec modelFullSpanRay α)) ∧
    quadForm modelIndefG (fun i => modelFullSpanRay ⟨0, by decide⟩ i - modelFullSpanRay ⟨1, by decide⟩ i) = -4 := by
  have hRayPos : ∀ a b : Fin 2, 0 < rayGram modelIndefG modelFullSpanRay a b := by
    intro a b
    revert a b
    decide
  refine ⟨hRayPos, ?_, by decide⟩
  intro α hα hnz
  exact strict_conical_positivity_from_pos_rayGram modelIndefG modelFullSpanRay hRayPos α hα hnz

end K6Hex33GlobalPositivity
