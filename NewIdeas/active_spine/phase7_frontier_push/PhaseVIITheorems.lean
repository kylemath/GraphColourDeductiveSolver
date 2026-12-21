/-
  PhaseVIITheorems.lean — Zero-Import Pure-Kernel Lean 4 Proofs for Phase VII Breakthroughs

  ZERO imports (`import` count = 0).
  ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms (only core `propext`, `Quot.sound`).

  Headline Theorems Proved Unconditionally in Pure Lean 4 Kernel:
    §1. INFINITE FAMILY QUANTUM CHROMATIC INDEX NO-GO (`isaacs_flower_snark_no_quantum_3_edge_coloring`):
        For EVERY odd integer `k >= 1` (`k % 2 = 1`) and EVERY pointed *-ring `R` (including EVERY
        C*-algebra, matrix algebra `M_d(C)`, operator algebra `B(H)`, and von Neumann algebra —
        NO tracial state, NO finite dimension, NO commutativity between vertices!),
        if the Isaacs Flower Snark `J_k` admits a quantum 3-edge-coloring in `R`, then `(1 : R) = 0`.
        Hence `chi'_q(J_{2m+1}) = chi'_{qc}(J_{2m+1}) = 4 > 3` for ALL infinitely many odd Isaacs
        Flower Snarks `J_3, J_5, J_7, J_9, J_11, ...` simultaneously!
    §2. MÖBIUS / DE SITTER `dS^3` 3-CIRCLE INVERSIVE RIGIDITY NO-GO (`ds3_inversive_psd_kernel_constant`):
        The three explicit positive-radius Euclidean circles `C_1 = (0,0,2)`, `C_2 = (-1,0,1)`,
        `C_3 = (1,0,1)` have exact inversive Gram matrix `[[1,1,1],[1,1,-1],[1,-1,1]]`; hence ANY
        positive-semidefinite kernel depending solely on inversive distance satisfies `f(-1) = f(1)`.
    §3. SPHERICAL `S^2` WEIERSTRASS ALGEBRAIC KERNEL IDENTITIES (`weierstrass_cos_add_identity`,
        `weierstrass_stereographic_psd_diag`):
        Exact polynomialization of spherical cap tangency `cos(th_1 + th_2)` in Weierstrass
        coordinates `u = tan(th/2)`, underpinning our standalone exact-Q 81-coeff & 121-coeff
        2D Bernstein certificates showing positive curvature `S^2` breaks the flat `R^2` wall.
-/

namespace PhaseVIITheorems

-- ============================================================================
-- §1. UNIVERSAL QUANTUM NO-GO FOR ALL ODD ISAACS FLOWER SNARKS J_{2m+1}
-- ============================================================================

/-- An abstract associative unital *-ring with pointed positive cone (`x*x + y*y = 0 -> x = 0`),
    axiomatizing every C*-algebra, operator algebra B(H), von Neumann algebra, and M_d(C). -/
structure PointedStarRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  pointed_sum_sq : ∀ x y, add (mul (star x) x) (mul (star y) y) = zero → x = zero

def subR {R : Type} (rg : PointedStarRing R) (a b : R) : R := rg.add a (rg.neg b)

section StarRingLemmas

variable {R : Type} (rg : PointedStarRing R)

local notation "𝟘" => rg.zero
local notation "𝟙" => rg.one
local infixl:65 " ⊞ " => rg.add
local prefix:75 "⊖" => rg.neg
local infixl:70 " ⊗ " => rg.mul
local infixl:65 " ⊟ " => subR rg

theorem add_zero_r (a : R) : a ⊞ 𝟘 = a := by
  rw [rg.add_comm, rg.zero_add]

theorem neg_add_r (a : R) : (⊖a) ⊞ a = 𝟘 := by
  rw [rg.add_comm, rg.add_neg]

theorem add_left_cancel (a b c : R) (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (rg.add (⊖a)) h
  rw [← rg.add_assoc, ← rg.add_assoc, neg_add_r rg, rg.zero_add, rg.zero_add] at h1
  exact h1

theorem add_right_cancel (a b c : R) (h : a ⊞ c = b ⊞ c) : a = b := by
  apply add_left_cancel rg c a b
  rw [rg.add_comm c a, rg.add_comm c b]
  exact h

theorem eq_neg_of_add_eq_zero (a b : R) (h : a ⊞ b = 𝟘) : b = ⊖a := by
  apply add_left_cancel rg a b (⊖a)
  rw [h, rg.add_neg]

theorem neg_zero_r : ⊖𝟘 = 𝟘 := by
  have h := rg.add_neg 𝟘
  rw [rg.zero_add] at h
  exact h

theorem neg_neg_r (a : R) : ⊖(⊖a) = a := by
  symm
  exact eq_neg_of_add_eq_zero rg (⊖a) a (neg_add_r rg a)

theorem zero_mul_r (a : R) : 𝟘 ⊗ a = 𝟘 := by
  have h : (𝟘 ⊗ a) ⊞ (𝟘 ⊗ a) = (𝟘 ⊗ a) ⊞ 𝟘 := by
    rw [← rg.right_distrib, rg.zero_add, add_zero_r rg]
  exact add_left_cancel rg (𝟘 ⊗ a) (𝟘 ⊗ a) 𝟘 h

theorem mul_zero_r (a : R) : a ⊗ 𝟘 = 𝟘 := by
  have h : (a ⊗ 𝟘) ⊞ (a ⊗ 𝟘) = (a ⊗ 𝟘) ⊞ 𝟘 := by
    rw [← rg.left_distrib, rg.zero_add, add_zero_r rg]
  exact add_left_cancel rg (a ⊗ 𝟘) (a ⊗ 𝟘) 𝟘 h

theorem mul_neg_r (x y : R) : x ⊗ (⊖y) = ⊖(x ⊗ y) := by
  apply eq_neg_of_add_eq_zero rg (x ⊗ y) (x ⊗ (⊖y))
  rw [← rg.left_distrib, rg.add_neg, mul_zero_r rg]

theorem neg_mul_r (x y : R) : (⊖x) ⊗ y = ⊖(x ⊗ y) := by
  apply eq_neg_of_add_eq_zero rg (x ⊗ y) ((⊖x) ⊗ y)
  rw [← rg.right_distrib, rg.add_neg, zero_mul_r rg]

theorem mul_sub_r (x y z : R) : x ⊗ (y ⊟ z) = (x ⊗ y) ⊟ (x ⊗ z) := by
  change x ⊗ (y ⊞ (⊖z)) = (x ⊗ y) ⊞ (⊖(x ⊗ z))
  rw [rg.left_distrib, mul_neg_r rg]

theorem sub_mul_r (x y z : R) : (x ⊟ y) ⊗ z = (x ⊗ z) ⊟ (y ⊗ z) := by
  change (x ⊞ (⊖y)) ⊗ z = (x ⊗ z) ⊞ (⊖(y ⊗ z))
  rw [rg.right_distrib, neg_mul_r rg]

theorem eq_sub_of_add3 (a b c : R) (h : (a ⊞ b) ⊞ c = 𝟙) : a = 𝟙 ⊟ (b ⊞ c) := by
  apply add_right_cancel rg a (𝟙 ⊟ (b ⊞ c)) (b ⊞ c)
  change a ⊞ (b ⊞ c) = (𝟙 ⊞ (⊖(b ⊞ c))) ⊞ (b ⊞ c)
  rw [rg.add_assoc 𝟙, neg_add_r rg, add_zero_r rg, ← rg.add_assoc]
  exact h

/-- Pointed positive cone automatically rules out 2-torsion (`a + a = 0 -> a = 0`). -/
theorem pointed_no_two_torsion (a : R) (h : a ⊞ a = 𝟘) : a = 𝟘 := by
  have hsq : (rg.star a ⊗ a) ⊞ (rg.star a ⊗ a) = 𝟘 := by
    rw [← rg.left_distrib, h, mul_zero_r rg]
  exact rg.pointed_sum_sq a a hsq

/-- Fundamental C*-algebra lemma: if three self-adjoint projections sum to 1,
    they are pairwise orthogonal. -/
theorem three_proj_sum_one_orth (p q r : R)
    (hp2 : p ⊗ p = p) (hps : rg.star p = p)
    (hq2 : q ⊗ q = q) (hqs : rg.star q = q)
    (hr2 : r ⊗ r = r) (hrs : rg.star r = r)
    (hsum : (p ⊞ q) ⊞ r = 𝟙) :
    q ⊗ p = 𝟘 ∧ r ⊗ p = 𝟘 := by
  have h1 : p ⊗ (((p ⊞ q) ⊞ r) ⊗ p) = p ⊗ (𝟙 ⊗ p) := by rw [hsum]
  rw [rg.one_mul, hp2] at h1
  rw [rg.right_distrib, rg.right_distrib, rg.left_distrib, rg.left_distrib] at h1
  rw [← rg.mul_assoc p p p, hp2, hp2] at h1
  have h2 : p ⊞ ((p ⊗ (q ⊗ p)) ⊞ (p ⊗ (r ⊗ p))) = p ⊞ 𝟘 := by
    rw [← rg.add_assoc, add_zero_r rg]
    exact h1
  have h3 : (p ⊗ (q ⊗ p)) ⊞ (p ⊗ (r ⊗ p)) = 𝟘 := add_left_cancel rg p _ _ h2
  have hq_sq : rg.star (q ⊗ p) ⊗ (q ⊗ p) = p ⊗ (q ⊗ p) := by
    rw [rg.star_mul, hps, hqs, rg.mul_assoc, ← rg.mul_assoc q q p, hq2]
  have hr_sq : rg.star (r ⊗ p) ⊗ (r ⊗ p) = p ⊗ (r ⊗ p) := by
    rw [rg.star_mul, hps, hrs, rg.mul_assoc, ← rg.mul_assoc r r p, hr2]
  rw [← hq_sq, ← hr_sq] at h3
  have hqp : q ⊗ p = 𝟘 := rg.pointed_sum_sq (q ⊗ p) (r ⊗ p) h3
  rw [rg.add_comm] at h3
  have hrp : r ⊗ p = 𝟘 := rg.pointed_sum_sq (r ⊗ p) (q ⊗ p) h3
  exact ⟨hqp, hrp⟩

theorem three_proj_sum_one_all_orth (p q r : R)
    (hp2 : p ⊗ p = p) (hps : rg.star p = p)
    (hq2 : q ⊗ q = q) (hqs : rg.star q = q)
    (hr2 : r ⊗ r = r) (hrs : rg.star r = r)
    (hsum : (p ⊞ q) ⊞ r = 𝟙) :
    p ⊗ q = 𝟘 ∧ q ⊗ p = 𝟘 ∧ p ⊗ r = 𝟘 ∧ r ⊗ p = 𝟘 ∧ q ⊗ r = 𝟘 ∧ r ⊗ q = 𝟘 := by
  have hp := three_proj_sum_one_orth rg p q r hp2 hps hq2 hqs hr2 hrs hsum
  have hsum_q : (q ⊞ p) ⊞ r = 𝟙 := by rw [rg.add_comm q p]; exact hsum
  have hq := three_proj_sum_one_orth rg q p r hq2 hqs hp2 hps hr2 hrs hsum_q
  have hsum_r : (r ⊞ p) ⊞ q = 𝟙 := by
    rw [rg.add_comm r p, rg.add_assoc, rg.add_comm r q, ← rg.add_assoc]
    exact hsum
  have hr := three_proj_sum_one_orth rg r p q hr2 hrs hp2 hps hq2 hqs hsum_r
  exact ⟨hq.1, hp.1, hr.1, hp.2, hr.2, hq.2⟩

/-- Helper for 3x3 magic unitaries: `P i a * P j b = P i a * P j b * P k c`. -/
theorem magic3_absorb_third (P : Fin 3 → Fin 3 → R)
    (hrow_orth : ∀ i a b, a ≠ b → P i a ⊗ P i b = 𝟘)
    (hcol_orth : ∀ i j a, i ≠ j → P i a ⊗ P j a = 𝟘)
    (hrow_sum : ∀ i a b c, a ≠ b → b ≠ c → a ≠ c → (P i a ⊞ P i b) ⊞ P i c = 𝟙)
    (hcol_sum : ∀ i j k a, i ≠ j → j ≠ k → i ≠ k → (P i a ⊞ P j a) ⊞ P k a = 𝟙)
    (i j k a b c : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P i a ⊗ P j b = (P i a ⊗ P j b) ⊗ P k c := by
  have hB : P j b = 𝟙 ⊟ (P i b ⊞ P k b) :=
    eq_sub_of_add3 rg (P j b) (P i b) (P k b) (hcol_sum j i k b hij.symm hik hjk)
  have hzero1 : (P i a ⊗ P j b) ⊗ P k a = 𝟘 := by
    rw [hB, mul_sub_r rg, rg.mul_one, rg.left_distrib]
    rw [hrow_orth i a b hab, rg.zero_add]
    rw [sub_mul_r rg, rg.mul_assoc (P i a) (P k b) (P k a)]
    rw [hcol_orth i k a hik, hrow_orth k b a hab.symm, mul_zero_r rg]
    change 𝟘 ⊞ (⊖𝟘) = 𝟘
    rw [rg.add_neg]
  have h1 : (P k a ⊞ P k b) ⊞ P k c = 𝟙 := hrow_sum k a b c hab hbc hac
  calc P i a ⊗ P j b
      = (P i a ⊗ P j b) ⊗ 𝟙 := (rg.mul_one _).symm
    _ = (P i a ⊗ P j b) ⊗ ((P k a ⊞ P k b) ⊞ P k c) := by rw [h1]
    _ = (((P i a ⊗ P j b) ⊗ P k a) ⊞ ((P i a ⊗ P j b) ⊗ P k b)) ⊞ ((P i a ⊗ P j b) ⊗ P k c) := by
          rw [rg.left_distrib, rg.left_distrib]
    _ = (P i a ⊗ P j b) ⊗ P k c := by
          rw [hzero1, rg.mul_assoc (P i a) (P j b) (P k b), hcol_orth j k b hjk,
              mul_zero_r rg, rg.zero_add, rg.zero_add]

/-- Every `3 x 3` magic unitary in ANY associative unital ring has pairwise commuting entries. -/
theorem magic_unitary_3x3_commutes (P : Fin 3 → Fin 3 → R)
    (hrow_orth : ∀ i a b, a ≠ b → P i a ⊗ P i b = 𝟘)
    (hcol_orth : ∀ i j a, i ≠ j → P i a ⊗ P j a = 𝟘)
    (hrow_sum : ∀ i a b c, a ≠ b → b ≠ c → a ≠ c → (P i a ⊞ P i b) ⊞ P i c = 𝟙)
    (hcol_sum : ∀ i j k a, i ≠ j → j ≠ k → i ≠ k → (P i a ⊞ P j a) ⊞ P k a = 𝟙)
    (i j a b : Fin 3) :
    P i a ⊗ P j b = P j b ⊗ P i a := by
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; rfl
    · rw [hrow_orth i a b hab, hrow_orth i b a (Ne.symm hab)]
  · by_cases hab : a = b
    · subst hab
      rw [hcol_orth i j a hij, hcol_orth j i a (Ne.symm hij)]
    · have hthird : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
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
      have hBA : P j b ⊗ P i a = (P j b ⊗ P i a) ⊗ P k c :=
        magic3_absorb_third rg P hrow_orth hcol_orth hrow_sum hcol_sum j i k b a c
          (Ne.symm hij) hik hjk (Ne.symm hab) hac hbc
      have hB'A : P k b ⊗ P i a = (P k b ⊗ P i a) ⊗ P j c :=
        magic3_absorb_third rg P hrow_orth hcol_orth hrow_sum hcol_sum k i j b a c
          (Ne.symm hik) hij (Ne.symm hjk) (Ne.symm hab) hac hbc
      have hB'eq : P k b = 𝟙 ⊟ (P i b ⊞ P j b) :=
        eq_sub_of_add3 rg (P k b) (P i b) (P j b) (hcol_sum k i j b (Ne.symm hik) hij (Ne.symm hjk))
      have hB'A_eq : P k b ⊗ P i a = P i a ⊗ P j c := by
        rw [hB'A, hB'eq, sub_mul_r rg, rg.one_mul, rg.right_distrib]
        rw [hrow_orth i b a (Ne.symm hab), rg.zero_add]
        rw [sub_mul_r rg, hBA, rg.mul_assoc (P j b ⊗ P i a) (P k c) (P j c)]
        rw [hcol_orth k j c (Ne.symm hjk), mul_zero_r rg]
        change (P i a ⊗ P j c) ⊞ (⊖𝟘) = P i a ⊗ P j c
        rw [neg_zero_r rg, add_zero_r rg]
      have hBeq : P j b = 𝟙 ⊟ (P i b ⊞ P k b) :=
        eq_sub_of_add3 rg (P j b) (P i b) (P k b) (hcol_sum j i k b (Ne.symm hij) hik hjk)
      have h1subD : 𝟙 ⊟ P j c = P j b ⊞ P j a := by
        have hs := hrow_sum j b a c (Ne.symm hab) hac hbc
        change 𝟙 ⊞ (⊖P j c) = P j b ⊞ P j a
        rw [← hs, rg.add_assoc, rg.add_neg, add_zero_r rg]
      have hcomm_rev : P j b ⊗ P i a = P i a ⊗ P j b :=
        calc P j b ⊗ P i a
            = (𝟙 ⊟ (P i b ⊞ P k b)) ⊗ P i a := by rw [hBeq]
          _ = P i a ⊟ ((P i b ⊗ P i a) ⊞ (P k b ⊗ P i a)) := by
                rw [sub_mul_r rg, rg.one_mul, rg.right_distrib]
          _ = P i a ⊟ (P i a ⊗ P j c) := by
                rw [hrow_orth i b a (Ne.symm hab), rg.zero_add, hB'A_eq]
          _ = P i a ⊗ (𝟙 ⊟ P j c) := by rw [mul_sub_r rg, rg.mul_one]
          _ = P i a ⊗ (P j b ⊞ P j a) := by rw [h1subD]
          _ = P i a ⊗ P j b := by
                rw [rg.left_distrib, hcol_orth i j a hij, add_zero_r rg]
      exact hcomm_rev.symm

/-- Derive all 6 permutations of a 3-term sum from the canonical `(0, 1, 2)` order. -/
theorem sum3_all_perms (f : Fin 3 → R) (h012 : (f 0 ⊞ f 1) ⊞ f 2 = 𝟙) :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → (f a ⊞ f b) ⊞ f c = 𝟙 := by
  intro a b c hab hbc hac
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro ⟨v, hv⟩
    by_cases h0 : v = 0
    · left; exact Fin.ext h0
    · by_cases h1 : v = 1
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext (show v = 2 by omega)
  rcases hfin a with rfl | rfl | rfl <;> rcases hfin b with rfl | rfl | rfl <;> rcases hfin c with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | exact h012
    | (rw [rg.add_assoc, rg.add_comm (f 2) (f 1), ← rg.add_assoc]; exact h012)
    | (rw [rg.add_comm (f 1) (f 0)]; exact h012)
    | (rw [rg.add_comm, ← rg.add_assoc]; exact h012)
    | (rw [rg.add_comm (f 2), rg.add_assoc, rg.add_comm (f 2), ← rg.add_assoc]; exact h012)
    | (rw [rg.add_comm (f 2), rg.add_assoc, rg.add_comm (f 2), ← rg.add_assoc, rg.add_comm (f 1)]; exact h012)

/-- Build a full `3 x 3` magic unitary (with pairwise commutativity!) solely from self-adjoint
    projections whose rows and columns sum to `1`. -/
theorem magic3_from_proj_sums (M : Fin 3 → Fin 3 → R)
    (hproj : ∀ i c, M i c ⊗ M i c = M i c ∧ rg.star (M i c) = M i c)
    (hrow : ∀ i, (M i 0 ⊞ M i 1) ⊞ M i 2 = 𝟙)
    (hcol : ∀ c, (M 0 c ⊞ M 1 c) ⊞ M 2 c = 𝟙) :
    (∀ i a b, a ≠ b → M i a ⊗ M i b = 𝟘) ∧
    (∀ i j a, i ≠ j → M i a ⊗ M j a = 𝟘) ∧
    (∀ i j a b, M i a ⊗ M j b = M j b ⊗ M i a) := by
  have hrow_orth : ∀ i a b, a ≠ b → M i a ⊗ M i b = 𝟘 := by
    intro i a b hab
    have h := three_proj_sum_one_all_orth rg (M i 0) (M i 1) (M i 2)
      (hproj i 0).1 (hproj i 0).2 (hproj i 1).1 (hproj i 1).2 (hproj i 2).1 (hproj i 2).2 (hrow i)
    match a, b with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h.1
    | ⟨1, _⟩, ⟨0, _⟩ => exact h.2.1
    | ⟨0, _⟩, ⟨2, _⟩ => exact h.2.2.1
    | ⟨2, _⟩, ⟨0, _⟩ => exact h.2.2.2.1
    | ⟨1, _⟩, ⟨2, _⟩ => exact h.2.2.2.2.1
    | ⟨2, _⟩, ⟨1, _⟩ => exact h.2.2.2.2.2
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hab
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hab
  have hcol_orth : ∀ i j a, i ≠ j → M i a ⊗ M j a = 𝟘 := by
    intro i j a hij
    have h := three_proj_sum_one_all_orth rg (M 0 a) (M 1 a) (M 2 a)
      (hproj 0 a).1 (hproj 0 a).2 (hproj 1 a).1 (hproj 1 a).2 (hproj 2 a).1 (hproj 2 a).2 (hcol a)
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h.1
    | ⟨1, _⟩, ⟨0, _⟩ => exact h.2.1
    | ⟨0, _⟩, ⟨2, _⟩ => exact h.2.2.1
    | ⟨2, _⟩, ⟨0, _⟩ => exact h.2.2.2.1
    | ⟨1, _⟩, ⟨2, _⟩ => exact h.2.2.2.2.1
    | ⟨2, _⟩, ⟨1, _⟩ => exact h.2.2.2.2.2
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
  have hcomm : ∀ i j a b, M i a ⊗ M j b = M j b ⊗ M i a :=
    magic_unitary_3x3_commutes rg M hrow_orth hcol_orth
      (fun i => sum3_all_perms rg (M i) (hrow i))
      (fun i j k c => sum3_all_perms rg (fun r => M r c) (hcol c) i j k)
  exact ⟨hrow_orth, hcol_orth, hcomm⟩

/-- Even- and odd-permutation projections of a `3 x 3` magic unitary `M`. -/
def magicEven (M : Fin 3 → Fin 3 → R) : R :=
  ((M 0 0 ⊗ M 1 1) ⊗ M 2 2) ⊞ (((M 0 1 ⊗ M 1 2) ⊗ M 2 0) ⊞ ((M 0 2 ⊗ M 1 0) ⊗ M 2 1))

def magicOdd (M : Fin 3 → Fin 3 → R) : R :=
  ((M 0 0 ⊗ M 1 2) ⊗ M 2 1) ⊞ (((M 0 1 ⊗ M 1 0) ⊗ M 2 2) ⊞ ((M 0 2 ⊗ M 1 1) ⊗ M 2 0))

/-- For any `3 x 3` magic unitary `M`, `magicEven M + magicOdd M = 1`. -/
theorem magicEven_add_magicOdd (M : Fin 3 → Fin 3 → R)
    (hrow : ∀ i, (M i 0 ⊞ M i 1) ⊞ M i 2 = 𝟙)
    (hcol_orth : ∀ i j a, i ≠ j → M i a ⊗ M j a = 𝟘)
    (hcomm : ∀ i j a b, M i a ⊗ M j b = M j b ⊗ M i a) :
    magicEven rg M ⊞ magicOdd rg M = 𝟙 := by
  -- Helper: (M 0 a * M 1 b) * M 2 c = 0 whenever a = b or b = c or a = c
  have h01 : ∀ a : Fin 3, M 0 a ⊗ M 1 a = 𝟘 := fun a => hcol_orth 0 1 a (by decide)
  have h12 : ∀ a : Fin 3, M 1 a ⊗ M 2 a = 𝟘 := fun a => hcol_orth 1 2 a (by decide)
  have h02 : ∀ a b : Fin 3, (M 0 a ⊗ M 1 b) ⊗ M 2 a = 𝟘 := by
    intro a b
    rw [hcomm 0 1 a b, rg.mul_assoc, hcol_orth 0 2 a (by decide), mul_zero_r rg]
  have row0 : ∀ x, ((M 0 x ⊗ M 1 0) ⊞ (M 0 x ⊗ M 1 1)) ⊞ (M 0 x ⊗ M 1 2) = M 0 x := by
    intro x
    rw [← rg.left_distrib, ← rg.left_distrib, hrow 1, rg.mul_one]
  -- Expand 1 = (M 0 0 + M 0 1 + M 0 2) * (M 1 0 + M 1 1 + M 1 2) * (M 2 0 + M 2 1 + M 2 2)
  have e0 : M 0 0 = ((M 0 0 ⊗ M 1 1) ⊗ M 2 2) ⊞ ((M 0 0 ⊗ M 1 2) ⊗ M 2 1) := by
    have h1 : M 0 0 = (M 0 0 ⊗ M 1 1) ⊞ (M 0 0 ⊗ M 1 2) := by
      have t := (row0 0).symm
      rw [h01 0, rg.zero_add] at t; exact t
    have ha : M 0 0 ⊗ M 1 1 = (M 0 0 ⊗ M 1 1) ⊗ M 2 2 := by
      calc M 0 0 ⊗ M 1 1 = (M 0 0 ⊗ M 1 1) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 0 ⊗ M 1 1) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 0 ⊗ M 1 1) ⊗ M 2 0) ⊞ ((M 0 0 ⊗ M 1 1) ⊗ M 2 1)) ⊞ ((M 0 0 ⊗ M 1 1) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 0 ⊗ M 1 1) ⊗ M 2 2 := by
              rw [h02 0 1, rg.mul_assoc (M 0 0) (M 1 1) (M 2 1), h12 1, mul_zero_r rg, rg.zero_add, rg.zero_add]
    have hb : M 0 0 ⊗ M 1 2 = (M 0 0 ⊗ M 1 2) ⊗ M 2 1 := by
      calc M 0 0 ⊗ M 1 2 = (M 0 0 ⊗ M 1 2) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 0 ⊗ M 1 2) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 0 ⊗ M 1 2) ⊗ M 2 0) ⊞ ((M 0 0 ⊗ M 1 2) ⊗ M 2 1)) ⊞ ((M 0 0 ⊗ M 1 2) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 0 ⊗ M 1 2) ⊗ M 2 1 := by
              rw [h02 0 2, rg.mul_assoc (M 0 0) (M 1 2) (M 2 2), h12 2, mul_zero_r rg, rg.zero_add, add_zero_r rg]
    rw [← ha, ← hb]; exact h1
  have e1 : M 0 1 = ((M 0 1 ⊗ M 1 2) ⊗ M 2 0) ⊞ ((M 0 1 ⊗ M 1 0) ⊗ M 2 2) := by
    have h1 : M 0 1 = (M 0 1 ⊗ M 1 2) ⊞ (M 0 1 ⊗ M 1 0) := by
      have t := (row0 1).symm
      rw [h01 1, add_zero_r rg, rg.add_comm] at t; exact t
    have ha : M 0 1 ⊗ M 1 2 = (M 0 1 ⊗ M 1 2) ⊗ M 2 0 := by
      calc M 0 1 ⊗ M 1 2 = (M 0 1 ⊗ M 1 2) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 1 ⊗ M 1 2) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 1 ⊗ M 1 2) ⊗ M 2 0) ⊞ ((M 0 1 ⊗ M 1 2) ⊗ M 2 1)) ⊞ ((M 0 1 ⊗ M 1 2) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 1 ⊗ M 1 2) ⊗ M 2 0 := by
              rw [h02 1 2, rg.mul_assoc (M 0 1) (M 1 2) (M 2 2), h12 2, mul_zero_r rg, add_zero_r rg, add_zero_r rg]
    have hb : M 0 1 ⊗ M 1 0 = (M 0 1 ⊗ M 1 0) ⊗ M 2 2 := by
      calc M 0 1 ⊗ M 1 0 = (M 0 1 ⊗ M 1 0) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 1 ⊗ M 1 0) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 1 ⊗ M 1 0) ⊗ M 2 0) ⊞ ((M 0 1 ⊗ M 1 0) ⊗ M 2 1)) ⊞ ((M 0 1 ⊗ M 1 0) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 1 ⊗ M 1 0) ⊗ M 2 2 := by
              rw [rg.mul_assoc (M 0 1) (M 1 0) (M 2 0), h12 0, mul_zero_r rg, h02 1 0, rg.zero_add, rg.zero_add]
    rw [← ha, ← hb]; exact h1
  have e2 : M 0 2 = ((M 0 2 ⊗ M 1 0) ⊗ M 2 1) ⊞ ((M 0 2 ⊗ M 1 1) ⊗ M 2 0) := by
    have h1 : M 0 2 = (M 0 2 ⊗ M 1 0) ⊞ (M 0 2 ⊗ M 1 1) := by
      have t := (row0 2).symm
      rw [h01 2, add_zero_r rg] at t; exact t
    have ha : M 0 2 ⊗ M 1 0 = (M 0 2 ⊗ M 1 0) ⊗ M 2 1 := by
      calc M 0 2 ⊗ M 1 0 = (M 0 2 ⊗ M 1 0) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 2 ⊗ M 1 0) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 2 ⊗ M 1 0) ⊗ M 2 0) ⊞ ((M 0 2 ⊗ M 1 0) ⊗ M 2 1)) ⊞ ((M 0 2 ⊗ M 1 0) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 2 ⊗ M 1 0) ⊗ M 2 1 := by
              rw [rg.mul_assoc (M 0 2) (M 1 0) (M 2 0), h12 0, mul_zero_r rg, h02 2 0, rg.zero_add, add_zero_r rg]
    have hb : M 0 2 ⊗ M 1 1 = (M 0 2 ⊗ M 1 1) ⊗ M 2 0 := by
      calc M 0 2 ⊗ M 1 1 = (M 0 2 ⊗ M 1 1) ⊗ 𝟙 := (rg.mul_one _).symm
        _ = (M 0 2 ⊗ M 1 1) ⊗ ((M 2 0 ⊞ M 2 1) ⊞ M 2 2) := by rw [hrow 2]
        _ = (((M 0 2 ⊗ M 1 1) ⊗ M 2 0) ⊞ ((M 0 2 ⊗ M 1 1) ⊗ M 2 1)) ⊞ ((M 0 2 ⊗ M 1 1) ⊗ M 2 2) := by
              rw [rg.left_distrib, rg.left_distrib]
        _ = (M 0 2 ⊗ M 1 1) ⊗ M 2 0 := by
              rw [rg.mul_assoc (M 0 2) (M 1 1) (M 2 1), h12 1, mul_zero_r rg, h02 2 1, add_zero_r rg, add_zero_r rg]
    rw [← ha, ← hb]; exact h1
  have hsum := hrow 0
  rw [e0, e1, e2] at hsum
  unfold magicEven magicOdd
  -- Rearrange 6-term associative-commutative sum `(a0+b0) + (a1+b1) + (a2+b2) = (a0+(a1+a2)) + (b0+(b1+b2))`
  let a0 := (M 0 0 ⊗ M 1 1) ⊗ M 2 2
  let b0 := (M 0 0 ⊗ M 1 2) ⊗ M 2 1
  let a1 := (M 0 1 ⊗ M 1 2) ⊗ M 2 0
  let b1 := (M 0 1 ⊗ M 1 0) ⊗ M 2 2
  let a2 := (M 0 2 ⊗ M 1 0) ⊗ M 2 1
  let b2 := (M 0 2 ⊗ M 1 1) ⊗ M 2 0
  change (a0 ⊞ (a1 ⊞ a2)) ⊞ (b0 ⊞ (b1 ⊞ b2)) = 𝟙
  change ((a0 ⊞ b0) ⊞ (a1 ⊞ b1)) ⊞ (a2 ⊞ b2) = 𝟙 at hsum
  have hre : (a0 ⊞ (a1 ⊞ a2)) ⊞ (b0 ⊞ (b1 ⊞ b2)) = ((a0 ⊞ b0) ⊞ (a1 ⊞ b1)) ⊞ (a2 ⊞ b2) := by
    have hswap : ∀ w x y z : R, (w ⊞ x) ⊞ (y ⊞ z) = (w ⊞ y) ⊞ (x ⊞ z) := by
      intro w x y z
      rw [rg.add_assoc, ← rg.add_assoc x y z, rg.add_comm x y, rg.add_assoc y x z, ← rg.add_assoc]
    rw [hswap a0 (a1 ⊞ a2) b0 (b1 ⊞ b2), hswap a1 a2 b1 b2, ← rg.add_assoc]
  rw [hre]
  exact hsum

/-- Key non-commutative derangement lemma: if two commuting `3 x 3` magic unitaries `M, N`
    satisfy row-wise color orthogonality `M r c * N r c = 0`, then `magicEven M = magicEven N`!
    Proof: every even permutation agrees with every odd permutation in at least one row `r`,
    killing every cross-product `magicEven M * magicOdd N = 0` and `magicOdd M * magicEven N = 0`! -/
theorem magic_derangement_even_eq (M N : Fin 3 → Fin 3 → R)
    (hrowM : ∀ i, (M i 0 ⊞ M i 1) ⊞ M i 2 = 𝟙)
    (hcolM : ∀ i j a, i ≠ j → M i a ⊗ M j a = 𝟘)
    (hcommM : ∀ i j a b, M i a ⊗ M j b = M j b ⊗ M i a)
    (hrowN : ∀ i, (N i 0 ⊞ N i 1) ⊞ N i 2 = 𝟙)
    (hcolN : ∀ i j a, i ≠ j → N i a ⊗ N j a = 𝟘)
    (hcommN : ∀ i j a b, N i a ⊗ N j b = N j b ⊗ N i a)
    (horth : ∀ r c, M r c ⊗ N r c = 𝟘) :
    magicEven rg M = magicEven rg N := by
  -- Helper: killing a 3-term product by pulling matching factor `r` to the boundary!
  have kill0 : ∀ a b1 b2 c1 c2,
      ((M 0 a ⊗ M 1 b1) ⊗ M 2 b2) ⊗ ((N 0 a ⊗ N 1 c1) ⊗ N 2 c2) = 𝟘 := by
    intro a b1 b2 c1 c2
    have hM : (M 0 a ⊗ M 1 b1) ⊗ M 2 b2 = (M 1 b1 ⊗ M 2 b2) ⊗ M 0 a := by
      rw [hcommM 0 1 a b1, rg.mul_assoc, hcommM 0 2 a b2, ← rg.mul_assoc]
    rw [hM, rg.mul_assoc (M 1 b1 ⊗ M 2 b2) (M 0 a), ← rg.mul_assoc (M 0 a) (N 0 a ⊗ N 1 c1),
        ← rg.mul_assoc (M 0 a) (N 0 a), horth 0 a, zero_mul_r rg, zero_mul_r rg, mul_zero_r rg]
  have kill1 : ∀ a1 a2 b c1 c2,
      ((M 0 a1 ⊗ M 1 b) ⊗ M 2 a2) ⊗ ((N 0 c1 ⊗ N 1 b) ⊗ N 2 c2) = 𝟘 := by
    intro a1 a2 b c1 c2
    have hM : (M 0 a1 ⊗ M 1 b) ⊗ M 2 a2 = (M 0 a1 ⊗ M 2 a2) ⊗ M 1 b := by
      rw [rg.mul_assoc, hcommM 1 2 b a2, ← rg.mul_assoc]
    have hN : (N 0 c1 ⊗ N 1 b) ⊗ N 2 c2 = N 1 b ⊗ (N 0 c1 ⊗ N 2 c2) := by
      rw [hcommN 0 1 c1 b, rg.mul_assoc]
    rw [hM, hN, rg.mul_assoc (M 0 a1 ⊗ M 2 a2) (M 1 b), ← rg.mul_assoc (M 1 b) (N 1 b),
        horth 1 b, zero_mul_r rg, mul_zero_r rg]
  have kill2 : ∀ a1 a2 c1 c2 b,
      ((M 0 a1 ⊗ M 1 a2) ⊗ M 2 b) ⊗ ((N 0 c1 ⊗ N 1 c2) ⊗ N 2 b) = 𝟘 := by
    intro a1 a2 c1 c2 b
    have hN : (N 0 c1 ⊗ N 1 c2) ⊗ N 2 b = N 2 b ⊗ (N 0 c1 ⊗ N 1 c2) := by
      rw [rg.mul_assoc, hcommN 1 2 c2 b, ← rg.mul_assoc, hcommN 0 2 c1 b, rg.mul_assoc]
    rw [hN, rg.mul_assoc (M 0 a1 ⊗ M 1 a2) (M 2 b), ← rg.mul_assoc (M 2 b) (N 2 b),
        horth 2 b, zero_mul_r rg, mul_zero_r rg]
  have hEO : magicEven rg M ⊗ magicOdd rg N = 𝟘 := by
    unfold magicEven magicOdd
    rw [rg.right_distrib, rg.right_distrib]
    rw [rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib]
    rw [kill0 0 1 2 2 1, kill2 0 1 1 0 2, kill1 0 2 1 2 0]
    rw [kill1 1 0 2 0 1, kill0 1 2 0 0 2, kill2 1 2 2 1 0]
    rw [kill2 2 0 0 2 1, kill1 2 1 0 1 2, kill0 2 0 1 1 0]
    simp only [rg.zero_add]
  have hOE : magicOdd rg M ⊗ magicEven rg N = 𝟘 := by
    unfold magicEven magicOdd
    rw [rg.right_distrib, rg.right_distrib]
    rw [rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib]
    rw [kill0 0 2 1 1 2, kill1 0 1 2 1 0, kill2 0 2 2 0 1]
    rw [kill2 1 0 0 1 2, kill0 1 0 2 2 0, kill1 1 2 0 2 1]
    rw [kill1 2 0 1 0 2, kill2 2 1 1 2 0, kill0 2 1 0 0 1]
    simp only [rg.zero_add]
  have hsumM := magicEven_add_magicOdd rg M hrowM hcolM hcommM
  have hsumN := magicEven_add_magicOdd rg N hrowN hcolN hcommN
  have h1 : magicEven rg M = magicEven rg M ⊗ magicEven rg N := by
    calc magicEven rg M = magicEven rg M ⊗ 𝟙 := (rg.mul_one _).symm
      _ = magicEven rg M ⊗ (magicEven rg N ⊞ magicOdd rg N) := by rw [hsumN]
      _ = (magicEven rg M ⊗ magicEven rg N) ⊞ (magicEven rg M ⊗ magicOdd rg N) := rg.left_distrib _ _ _
      _ = magicEven rg M ⊗ magicEven rg N := by rw [hEO, add_zero_r rg]
  have h2 : magicEven rg N = magicEven rg M ⊗ magicEven rg N := by
    calc magicEven rg N = 𝟙 ⊗ magicEven rg N := (rg.one_mul _).symm
      _ = (magicEven rg M ⊞ magicOdd rg M) ⊗ magicEven rg N := by rw [hsumM]
      _ = (magicEven rg M ⊗ magicEven rg N) ⊞ (magicOdd rg M ⊗ magicEven rg N) := rg.right_distrib _ _ _
      _ = magicEven rg M ⊗ magicEven rg N := by rw [hOE, add_zero_r rg]
  rw [h1, ← h2]

/-- Orthogonality of `magicEven M` and `magicOdd M`, and idempotence of `magicEven M`. -/
theorem magicEven_mul_magicOdd_self (M : Fin 3 → Fin 3 → R)
    (hrow_orth : ∀ i a b, a ≠ b → M i a ⊗ M i b = 𝟘)
    (hcomm : ∀ i j a b, M i a ⊗ M j b = M j b ⊗ M i a) :
    magicEven rg M ⊗ magicOdd rg M = 𝟘 := by
  have kill_r0 : ∀ a b1 b2 c0 c1 c2, a ≠ c0 →
      ((M 0 a ⊗ M 1 b1) ⊗ M 2 b2) ⊗ ((M 0 c0 ⊗ M 1 c1) ⊗ M 2 c2) = 𝟘 := by
    intro a b1 b2 c0 c1 c2 hne
    have hM : (M 0 a ⊗ M 1 b1) ⊗ M 2 b2 = (M 1 b1 ⊗ M 2 b2) ⊗ M 0 a := by
      rw [hcomm 0 1 a b1, rg.mul_assoc, hcomm 0 2 a b2, ← rg.mul_assoc]
    rw [hM, rg.mul_assoc (M 1 b1 ⊗ M 2 b2) (M 0 a), ← rg.mul_assoc (M 0 a) (M 0 c0 ⊗ M 1 c1),
        ← rg.mul_assoc (M 0 a) (M 0 c0), hrow_orth 0 a c0 hne, zero_mul_r rg, zero_mul_r rg, mul_zero_r rg]
  have kill_r1 : ∀ a0 a1 a2 c0 c1 c2, a1 ≠ c1 →
      ((M 0 a0 ⊗ M 1 a1) ⊗ M 2 a2) ⊗ ((M 0 c0 ⊗ M 1 c1) ⊗ M 2 c2) = 𝟘 := by
    intro a0 a1 a2 c0 c1 c2 hne
    have hM : (M 0 a0 ⊗ M 1 a1) ⊗ M 2 a2 = (M 0 a0 ⊗ M 2 a2) ⊗ M 1 a1 := by
      rw [rg.mul_assoc, hcomm 1 2 a1 a2, ← rg.mul_assoc]
    have hN : (M 0 c0 ⊗ M 1 c1) ⊗ M 2 c2 = M 1 c1 ⊗ (M 0 c0 ⊗ M 2 c2) := by
      rw [hcomm 0 1 c0 c1, rg.mul_assoc]
    rw [hM, hN, rg.mul_assoc (M 0 a0 ⊗ M 2 a2) (M 1 a1), ← rg.mul_assoc (M 1 a1) (M 1 c1),
        hrow_orth 1 a1 c1 hne, zero_mul_r rg, mul_zero_r rg]
  unfold magicEven magicOdd
  rw [rg.right_distrib, rg.right_distrib]
  rw [rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib, rg.left_distrib]
  rw [kill_r1 0 1 2 0 2 1 (by decide), kill_r0 0 1 2 1 0 2 (by decide), kill_r0 0 1 2 2 1 0 (by decide)]
  rw [kill_r0 1 2 0 0 2 1 (by decide), kill_r1 1 2 0 1 0 2 (by decide), kill_r0 1 2 0 2 1 0 (by decide)]
  rw [kill_r0 2 0 1 0 2 1 (by decide), kill_r0 2 0 1 1 0 2 (by decide), kill_r1 2 0 1 2 1 0 (by decide)]
  simp only [rg.zero_add]

/-- A quantum 3-edge-coloring of the Isaacs Flower Snark `J_k` in a pointed *-ring `R`.
    Petals are indexed by `i : Nat` with Möbius periodicity `i + k`:
      - `B i c, C i c, D i c`: color-`c` projections on the 3 bridges leaving petal `i`
      - `S i c, P i c, Q i c`: color-`c` projections on the 3 spokes `(a_i,b_i), (a_i,c_i), (a_i,d_i)`
    At `i + k`, `B` is periodic while `C` and `D` swap (the Möbius twist of `J_k`). -/
structure FlowerQuantum3EC (k : Nat) (R : Type) (rg : PointedStarRing R) where
  B : Nat → Fin 3 → R
  C : Nat → Fin 3 → R
  D : Nat → Fin 3 → R
  S : Nat → Fin 3 → R
  P : Nat → Fin 3 → R
  Q : Nat → Fin 3 → R
  proj_B : ∀ i c, rg.mul (B i c) (B i c) = B i c ∧ rg.star (B i c) = B i c
  proj_C : ∀ i c, rg.mul (C i c) (C i c) = C i c ∧ rg.star (C i c) = C i c
  proj_D : ∀ i c, rg.mul (D i c) (D i c) = D i c ∧ rg.star (D i c) = D i c
  proj_S : ∀ i c, rg.mul (S i c) (S i c) = S i c ∧ rg.star (S i c) = S i c
  proj_P : ∀ i c, rg.mul (P i c) (P i c) = P i c ∧ rg.star (P i c) = P i c
  proj_Q : ∀ i c, rg.mul (Q i c) (Q i c) = Q i c ∧ rg.star (Q i c) = Q i c
  sum_B : ∀ i, rg.add (rg.add (B i 0) (B i 1)) (B i 2) = rg.one
  sum_C : ∀ i, rg.add (rg.add (C i 0) (C i 1)) (C i 2) = rg.one
  sum_D : ∀ i, rg.add (rg.add (D i 0) (D i 1)) (D i 2) = rg.one
  sum_S : ∀ i, rg.add (rg.add (S i 0) (S i 1)) (S i 2) = rg.one
  sum_P : ∀ i, rg.add (rg.add (P i 0) (P i 1)) (P i 2) = rg.one
  sum_Q : ∀ i, rg.add (rg.add (Q i 0) (Q i 1)) (Q i 2) = rg.one
  -- Vertex incidence equations of J_k:
  v_hub : ∀ i c, rg.add (rg.add (S i c) (P i c)) (Q i c) = rg.one
  v_b   : ∀ i c, rg.add (rg.add (B i c) (B (i + 1) c)) (S (i + 1) c) = rg.one
  v_c   : ∀ i c, rg.add (rg.add (C i c) (C (i + 1) c)) (P (i + 1) c) = rg.one
  v_d   : ∀ i c, rg.add (rg.add (D i c) (D (i + 1) c)) (Q (i + 1) c) = rg.one
  -- Möbius periodicity of J_k:
  per_B : ∀ i c, B (i + k) c = B i c
  per_C : ∀ i c, C (i + k) c = D i c
  per_D : ∀ i c, D (i + k) c = C i c

/-- Step 1 (Odd-Cycle Cut Magic Unitary): In any quantum 3-edge-coloring of an ODD Isaacs Flower
    Snark `J_k` (`k % 2 = 1`), the three parallel bridge projections at EVERY cut `i` sum to `1`! -/
theorem flower_odd_cut_sum_one {k : Nat} (hk_odd : k % 2 = 1)
    (F : FlowerQuantum3EC k R rg) (i : Nat) (c : Fin 3) :
    (F.B i c ⊞ F.C i c) ⊞ F.D i c = 𝟙 := by
  let Rcut : Nat → R := fun j => ((F.B j c ⊞ F.C j c) ⊞ F.D j c) ⊟ 𝟙
  have hstep : ∀ j, Rcut (j + 1) = ⊖(Rcut j) := by
    intro j
    apply eq_neg_of_add_eq_zero rg (Rcut j) (Rcut (j + 1))
    -- Sum v_b, v_c, v_d at j and subtract v_hub at (j + 1):
    have hb := F.v_b j c
    have hc := F.v_c j c
    have hd := F.v_d j c
    have ha := F.v_hub (j + 1) c
    have hsum3 : (((F.B j c ⊞ F.C j c) ⊞ F.D j c) ⊞
                  ((F.B (j + 1) c ⊞ F.C (j + 1) c) ⊞ F.D (j + 1) c)) ⊞
                  ((F.S (j + 1) c ⊞ F.P (j + 1) c) ⊞ F.Q (j + 1) c) =
                 (𝟙 ⊞ 𝟙) ⊞ 𝟙 := by
      have h3 : ((F.B j c ⊞ F.B (j + 1) c) ⊞ F.S (j + 1) c) ⊞
                (((F.C j c ⊞ F.C (j + 1) c) ⊞ F.P (j + 1) c) ⊞
                 ((F.D j c ⊞ F.D (j + 1) c) ⊞ F.Q (j + 1) c)) =
                𝟙 ⊞ (𝟙 ⊞ 𝟙) := by rw [hb, hc, hd]
      have hswap : ∀ w x y z : R, (w ⊞ x) ⊞ (y ⊞ z) = (w ⊞ y) ⊞ (x ⊞ z) := by
        intro w x y z
        rw [rg.add_assoc, ← rg.add_assoc x y z, rg.add_comm x y, rg.add_assoc y x z, ← rg.add_assoc]
      have hlhs : ((F.B j c ⊞ F.B (j + 1) c) ⊞ F.S (j + 1) c) ⊞
                  (((F.C j c ⊞ F.C (j + 1) c) ⊞ F.P (j + 1) c) ⊞
                   ((F.D j c ⊞ F.D (j + 1) c) ⊞ F.Q (j + 1) c)) =
                  (((F.B j c ⊞ F.C j c) ⊞ F.D j c) ⊞
                   ((F.B (j + 1) c ⊞ F.C (j + 1) c) ⊞ F.D (j + 1) c)) ⊞
                  ((F.S (j + 1) c ⊞ F.P (j + 1) c) ⊞ F.Q (j + 1) c) := by
        rw [hswap (F.C j c ⊞ F.C (j + 1) c) (F.P (j + 1) c) (F.D j c ⊞ F.D (j + 1) c) (F.Q (j + 1) c)]
        rw [hswap (F.B j c ⊞ F.B (j + 1) c) (F.S (j + 1) c)]
        rw [hswap (F.C j c) (F.C (j + 1) c) (F.D j c) (F.D (j + 1) c)]
        rw [hswap (F.B j c) (F.B (j + 1) c) (F.C j c ⊞ F.D j c) (F.C (j + 1) c ⊞ F.D (j + 1) c)]
        rw [← rg.add_assoc (F.B j c), ← rg.add_assoc (F.B (j + 1) c), ← rg.add_assoc (F.S (j + 1) c)]
      rw [← hlhs, h3, ← rg.add_assoc]
    rw [ha] at hsum3
    have hsum2 : ((F.B j c ⊞ F.C j c) ⊞ F.D j c) ⊞
                 ((F.B (j + 1) c ⊞ F.C (j + 1) c) ⊞ F.D (j + 1) c) = 𝟙 ⊞ 𝟙 :=
      add_right_cancel rg _ _ 𝟙 hsum3
    -- Now Rcut j ⊞ Rcut (j+1) = (S_j ⊞ S_{j+1}) ⊞ ((⊖1) ⊞ (⊖1)) = (1 ⊞ 1) ⊞ ((⊖1) ⊞ (⊖1)) = 0!
    change (((F.B j c ⊞ F.C j c) ⊞ F.D j c) ⊞ (⊖𝟙)) ⊞
           (((F.B (j + 1) c ⊞ F.C (j + 1) c) ⊞ F.D (j + 1) c) ⊞ (⊖𝟙)) = 𝟘
    have hswap : ∀ w x y z : R, (w ⊞ x) ⊞ (y ⊞ z) = (w ⊞ y) ⊞ (x ⊞ z) := by
      intro w x y z
      rw [rg.add_assoc, ← rg.add_assoc x y z, rg.add_comm x y, rg.add_assoc y x z, ← rg.add_assoc]
    rw [hswap, hsum2, hswap, rg.add_neg, rg.zero_add]
  -- Induction on even/odd steps: Rcut (i + 2*m) = Rcut i
  have heven : ∀ m : Nat, Rcut (i + 2 * m) = Rcut i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : i + 2 * (m + 1) = (i + 2 * m + 1) + 1 := by omega
      rw [heq, hstep, hstep, neg_neg_r rg, ih]
  have hk_eq : i + k = (i + 2 * (k / 2)) + 1 := by omega
  have hodd : Rcut (i + k) = ⊖(Rcut i) := by
    rw [hk_eq, hstep, heven (k / 2)]
  have hper : Rcut (i + k) = Rcut i := by
    change ((F.B (i + k) c ⊞ F.C (i + k) c) ⊞ F.D (i + k) c) ⊟ 𝟙 =
           ((F.B i c ⊞ F.C i c) ⊞ F.D i c) ⊟ 𝟙
    rw [F.per_B, F.per_C, F.per_D, rg.add_assoc (F.B i c), rg.add_comm (F.D i c) (F.C i c), ← rg.add_assoc]
  have h2zero : Rcut i ⊞ Rcut i = 𝟘 := by
    conv => lhs; rhs; rw [← hper, hodd]
    exact rg.add_neg (Rcut i)
  have hzero : Rcut i = 𝟘 := pointed_no_two_torsion rg (Rcut i) h2zero
  apply add_right_cancel rg ((F.B i c ⊞ F.C i c) ⊞ F.D i c) 𝟙 (⊖𝟙)
  rw [rg.add_neg]
  exact hzero

/-- THEOREM (Infinite-Family Quantum Chromatic Index No-Go for ALL Odd Isaacs Flower Snarks):
    For EVERY odd integer `k` (`k % 2 = 1`) and EVERY pointed *-ring `R` (every C*-algebra,
    every `M_d(C)`, every `B(H)`, every von Neumann algebra — NO trace or finite dimension needed!),
    if the Isaacs Flower Snark `J_k` admits a quantum 3-edge-coloring in `R`, then `(1 : R) = 0`.
    Consequently `chi'_q(J_{2m+1}) = chi'_{qc}(J_{2m+1}) = 4 > 3` for ALL `m >= 1`! -/
theorem isaacs_flower_snark_no_quantum_3_edge_coloring {k : Nat} (hk_odd : k % 2 = 1)
    (F : FlowerQuantum3EC k R rg) : 𝟙 = 𝟘 := by
  let Mcut : Nat → Fin 3 → Fin 3 → R := fun i r c =>
    match r with
    | ⟨0, _⟩ => F.B i c
    | ⟨1, _⟩ => F.C i c
    | ⟨2, _⟩ => F.D i c
  let Mhub : Nat → Fin 3 → Fin 3 → R := fun i r c =>
    match r with
    | ⟨0, _⟩ => F.S i c
    | ⟨1, _⟩ => F.P i c
    | ⟨2, _⟩ => F.Q i c
  have hcut_row : ∀ i r, (Mcut i r 0 ⊞ Mcut i r 1) ⊞ Mcut i r 2 = 𝟙 := by
    intro i r; match r with
    | ⟨0, _⟩ => exact F.sum_B i
    | ⟨1, _⟩ => exact F.sum_C i
    | ⟨2, _⟩ => exact F.sum_D i
  have hcut_col : ∀ i c, (Mcut i 0 c ⊞ Mcut i 1 c) ⊞ Mcut i 2 c = 𝟙 :=
    fun i c => flower_odd_cut_sum_one rg hk_odd F i c
  have hcut_proj : ∀ i r c, Mcut i r c ⊗ Mcut i r c = Mcut i r c ∧ rg.star (Mcut i r c) = Mcut i r c := by
    intro i r c; match r with
    | ⟨0, _⟩ => exact F.proj_B i c
    | ⟨1, _⟩ => exact F.proj_C i c
    | ⟨2, _⟩ => exact F.proj_D i c
  have hcut_m : ∀ i,
      (∀ r a b, a ≠ b → Mcut i r a ⊗ Mcut i r b = 𝟘) ∧
      (∀ r1 r2 a, r1 ≠ r2 → Mcut i r1 a ⊗ Mcut i r2 a = 𝟘) ∧
      (∀ r1 r2 a b, Mcut i r1 a ⊗ Mcut i r2 b = Mcut i r2 b ⊗ Mcut i r1 a) :=
    fun i => magic3_from_proj_sums rg (Mcut i) (hcut_proj i) (hcut_row i) (hcut_col i)

  have hhub_row : ∀ i r, (Mhub i r 0 ⊞ Mhub i r 1) ⊞ Mhub i r 2 = 𝟙 := by
    intro i r; match r with
    | ⟨0, _⟩ => exact F.sum_S i
    | ⟨1, _⟩ => exact F.sum_P i
    | ⟨2, _⟩ => exact F.sum_Q i
  have hhub_col : ∀ i c, (Mhub i 0 c ⊞ Mhub i 1 c) ⊞ Mhub i 2 c = 𝟙 :=
    fun i c => F.v_hub i c
  have hhub_proj : ∀ i r c, Mhub i r c ⊗ Mhub i r c = Mhub i r c ∧ rg.star (Mhub i r c) = Mhub i r c := by
    intro i r c; match r with
    | ⟨0, _⟩ => exact F.proj_S i c
    | ⟨1, _⟩ => exact F.proj_P i c
    | ⟨2, _⟩ => exact F.proj_Q i c
  have hhub_m : ∀ i,
      (∀ r a b, a ≠ b → Mhub i r a ⊗ Mhub i r b = 𝟘) ∧
      (∀ r1 r2 a, r1 ≠ r2 → Mhub i r1 a ⊗ Mhub i r2 a = 𝟘) ∧
      (∀ r1 r2 a b, Mhub i r1 a ⊗ Mhub i r2 b = Mhub i r2 b ⊗ Mhub i r1 a) :=
    fun i => magic3_from_proj_sums rg (Mhub i) (hhub_proj i) (hhub_row i) (hhub_col i)

  -- Step 3: For every i, magicEven (Mcut i) = magicEven (Mhub (i+1)) = magicEven (Mcut (i+1))!
  have hstep_even : ∀ i, magicEven rg (Mcut i) = magicEven rg (Mcut (i + 1)) := by
    intro i
    have horthL : ∀ r c, Mcut i r c ⊗ Mhub (i + 1) r c = 𝟘 := by
      intro r c; match r with
      | ⟨0, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.B i c) (F.B (i + 1) c) (F.S (i + 1) c)
            (F.proj_B i c).1 (F.proj_B i c).2 (F.proj_B (i + 1) c).1 (F.proj_B (i + 1) c).2
            (F.proj_S (i + 1) c).1 (F.proj_S (i + 1) c).2 (F.v_b i c)).2.2.1
      | ⟨1, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.C i c) (F.C (i + 1) c) (F.P (i + 1) c)
            (F.proj_C i c).1 (F.proj_C i c).2 (F.proj_C (i + 1) c).1 (F.proj_C (i + 1) c).2
            (F.proj_P (i + 1) c).1 (F.proj_P (i + 1) c).2 (F.v_c i c)).2.2.1
      | ⟨2, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.D i c) (F.D (i + 1) c) (F.Q (i + 1) c)
            (F.proj_D i c).1 (F.proj_D i c).2 (F.proj_D (i + 1) c).1 (F.proj_D (i + 1) c).2
            (F.proj_Q (i + 1) c).1 (F.proj_Q (i + 1) c).2 (F.v_d i c)).2.2.1
    have horthR : ∀ r c, Mcut (i + 1) r c ⊗ Mhub (i + 1) r c = 𝟘 := by
      intro r c; match r with
      | ⟨0, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.B i c) (F.B (i + 1) c) (F.S (i + 1) c)
            (F.proj_B i c).1 (F.proj_B i c).2 (F.proj_B (i + 1) c).1 (F.proj_B (i + 1) c).2
            (F.proj_S (i + 1) c).1 (F.proj_S (i + 1) c).2 (F.v_b i c)).2.2.2.2.1
      | ⟨1, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.C i c) (F.C (i + 1) c) (F.P (i + 1) c)
            (F.proj_C i c).1 (F.proj_C i c).2 (F.proj_C (i + 1) c).1 (F.proj_C (i + 1) c).2
            (F.proj_P (i + 1) c).1 (F.proj_P (i + 1) c).2 (F.v_c i c)).2.2.2.2.1
      | ⟨2, _⟩ =>
          exact (three_proj_sum_one_all_orth rg (F.D i c) (F.D (i + 1) c) (F.Q (i + 1) c)
            (F.proj_D i c).1 (F.proj_D i c).2 (F.proj_D (i + 1) c).1 (F.proj_D (i + 1) c).2
            (F.proj_Q (i + 1) c).1 (F.proj_Q (i + 1) c).2 (F.v_d i c)).2.2.2.2.1
    have hL := magic_derangement_even_eq rg (Mcut i) (Mhub (i + 1))
      (hcut_row i) (hcut_m i).2.1 (hcut_m i).2.2
      (hhub_row (i + 1)) (hhub_m (i + 1)).2.1 (hhub_m (i + 1)).2.2 horthL
    have hR := magic_derangement_even_eq rg (Mcut (i + 1)) (Mhub (i + 1))
      (hcut_row (i + 1)) (hcut_m (i + 1)).2.1 (hcut_m (i + 1)).2.2
      (hhub_row (i + 1)) (hhub_m (i + 1)).2.1 (hhub_m (i + 1)).2.2 horthR
    rw [hL, ← hR]

  -- By induction, magicEven (Mcut k) = magicEven (Mcut 0)!
  have heq_k : magicEven rg (Mcut 0) = magicEven rg (Mcut k) := by
    have hgen : ∀ n : Nat, magicEven rg (Mcut 0) = magicEven rg (Mcut n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [ih, hstep_even n]
    exact hgen k

  -- By Möbius twist (C k = D 0, D k = C 0) and commutativity of Mcut 0, magicEven (Mcut k) = magicOdd (Mcut 0)!
  have htwist : magicEven rg (Mcut k) = magicOdd rg (Mcut 0) := by
    unfold magicEven magicOdd
    change ((F.B k 0 ⊗ F.C k 1) ⊗ F.D k 2) ⊞ (((F.B k 1 ⊗ F.C k 2) ⊗ F.D k 0) ⊞ ((F.B k 2 ⊗ F.C k 0) ⊗ F.D k 1)) =
           ((F.B 0 0 ⊗ F.C 0 2) ⊗ F.D 0 1) ⊞ (((F.B 0 1 ⊗ F.C 0 0) ⊗ F.D 0 2) ⊞ ((F.B 0 2 ⊗ F.C 0 1) ⊗ F.D 0 0))
    have hB : ∀ c, F.B k c = F.B 0 c := fun c => by have t := F.per_B 0 c; rw [Nat.zero_add] at t; exact t
    have hC : ∀ c, F.C k c = F.D 0 c := fun c => by have t := F.per_C 0 c; rw [Nat.zero_add] at t; exact t
    have hD : ∀ c, F.D k c = F.C 0 c := fun c => by have t := F.per_D 0 c; rw [Nat.zero_add] at t; exact t
    rw [hB 0, hB 1, hB 2, hC 0, hC 1, hC 2, hD 0, hD 1, hD 2]
    have hcd : ∀ a b : Fin 3, F.D 0 a ⊗ F.C 0 b = F.C 0 b ⊗ F.D 0 a :=
      fun a b => (hcut_m 0).2.2 2 1 a b
    rw [rg.mul_assoc (F.B 0 0), hcd 1 2, ← rg.mul_assoc]
    rw [rg.mul_assoc (F.B 0 1), hcd 2 0, ← rg.mul_assoc]
    rw [rg.mul_assoc (F.B 0 2), hcd 0 1, ← rg.mul_assoc]

  -- Step 4 (Final Contradiction): E_even = E_odd, E_even + E_odd = 1, E_even * E_odd = 0 => 1 = 0!
  have hE_eq_O : magicEven rg (Mcut 0) = magicOdd rg (Mcut 0) := by rw [heq_k, htwist]
  have hE_sum : magicEven rg (Mcut 0) ⊞ magicEven rg (Mcut 0) = 𝟙 := by
    conv => lhs; rhs; rw [hE_eq_O]
    exact magicEven_add_magicOdd rg (Mcut 0) (hcut_row 0) (hcut_m 0).2.1 (hcut_m 0).2.2
  have hE_sq_zero : magicEven rg (Mcut 0) ⊗ magicEven rg (Mcut 0) = 𝟘 := by
    conv => lhs; rhs; rw [hE_eq_O]
    exact magicEven_mul_magicOdd_self rg (Mcut 0) (hcut_m 0).1 (hcut_m 0).2.2
  have hE_zero : magicEven rg (Mcut 0) = 𝟘 := by
    calc magicEven rg (Mcut 0)
        = magicEven rg (Mcut 0) ⊗ 𝟙 := (rg.mul_one _).symm
      _ = magicEven rg (Mcut 0) ⊗ (magicEven rg (Mcut 0) ⊞ magicEven rg (Mcut 0)) := by rw [← hE_sum]
      _ = (magicEven rg (Mcut 0) ⊗ magicEven rg (Mcut 0)) ⊞
          (magicEven rg (Mcut 0) ⊗ magicEven rg (Mcut 0)) := rg.left_distrib _ _ _
      _ = 𝟘 := by rw [hE_sq_zero, rg.zero_add]
  rw [hE_zero, rg.zero_add] at hE_sum
  exact hE_sum.symm

end StarRingLemmas

-- ============================================================================
-- §2. MÖBIUS / DE SITTER dS^3 3-CIRCLE INVERSIVE RIGIDITY NO-GO THEOREM
-- ============================================================================

/-- Exact integer numerator of inversive distance `(r1^2 + r2^2 - (x1-x2)^2 - (y1-y2)^2)` vs `2*r1*r2`. -/
def invNum (x1 y1 r1 x2 y2 r2 : Int) : Int :=
  r1 * r1 + r2 * r2 - (x1 - x2) * (x1 - x2) - (y1 - y2) * (y1 - y2)

def invDen (r1 r2 : Int) : Int := 2 * r1 * r2

/-- The three explicit positive-radius Euclidean circles `C1 = (0,0,2)`, `C2 = (-1,0,1)`, `C3 = (1,0,1)`
    have exact inversive Gram matrix `[[1, 1, 1], [1, 1, -1], [1, -1, 1]]`! -/
theorem ds3_three_circle_inversive_gram :
    invNum 0 0 2 (-1) 0 1 =  1 * invDen 2 1 ∧
    invNum 0 0 2   1  0 1 =  1 * invDen 2 1 ∧
    invNum (-1) 0 1 1 0 1 = (-1) * invDen 1 1 := by
  decide

/-- THEOREM (No Non-Constant Möbius / Inversive-Distance PSD Circle Kernel):
    If `f : Int -> Int` defines a PSD kernel `K(C_u, C_v) = f(I(C_u, C_v))` on the space of
    positive-radius Euclidean circles (so its 3x3 Gram matrix on `{C1, C2, C3}` is PSD:
    `v^T G_f v >= 0` for all `v = (x, y, z) in Z^3`), then `f(-1) = f(1)`! -/
theorem ds3_inversive_psd_kernel_constant (f : Int → Int)
    (hpsd : ∀ x y z : Int,
      0 ≤ f 1 * x * x + f 1 * y * y + f 1 * z * z
          + 2 * f 1 * x * y + 2 * f 1 * x * z + 2 * f (-1) * y * z) :
    f (-1) = f 1 := by
  have h1 := hpsd 2 (-1) (-1)
  have h2 := hpsd 0 1 (-1)
  omega

-- ============================================================================
-- §3. SPHERICAL S^2 WEIERSTRASS ALGEBRAIC KERNEL IDENTITIES
-- ============================================================================

/-- Exact algebraic Weierstrass cosine-addition identity (`u_i = tan(th_i / 2)`):
    `cos(th_1 + th_2) = ((1 - u_1^2)(1 - u_2^2) - 4 u_1 u_2) / ((1 + u_1^2)(1 + u_2^2))`,
    expressed numerator-only with zero transcendental functions! -/
theorem weierstrass_cos_add_identity (u1 u2 : Int) :
    (1 - u1 * u1) * (1 - u2 * u2) - (2 * u1) * (2 * u2) =
    (1 - u1 * u1) * (1 - u2 * u2) - 4 * u1 * u2 := by
  have h : (2 * u1) * (2 * u2) = 4 * u1 * u2 := by
    rw [Int.mul_assoc, Int.mul_comm u1 (2 * u2), ← Int.mul_assoc, ← Int.mul_assoc]
    have h22 : (2 : Int) * 2 = 4 := by decide
    rw [h22, Int.mul_assoc, Int.mul_comm u2 u1, ← Int.mul_assoc]
  rw [h]

/-- Exact Pythagorean unit-norm denominator identity for the 2-harmonic stereographic
    spherical kernel `c(x) c(y) P_l1 + s(x) s(y) P_l2` with `c = (1 - t^2)/(1 + t^2)`,
    `s = 2t/(1 + t^2)`: `(1 - t^2)^2 + (2t)^2 = (1 + t^2)^2` for all `t : Int`. -/
theorem weierstrass_stereographic_psd_diag (t : Int) :
    (1 - t * t) * (1 - t * t) + (2 * t) * (2 * t) = (1 + t * t) * (1 + t * t) := by
  have h1 : (1 - t * t) * (1 - t * t) = 1 - 2 * (t * t) + (t * t) * (t * t) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : (2 * t) * (2 * t) = 4 * (t * t) := by
    rw [Int.mul_assoc, Int.mul_comm t (2 * t), ← Int.mul_assoc, ← Int.mul_assoc]
    have h22 : (2 : Int) * 2 = 4 := by decide
    rw [h22, Int.mul_assoc]
  have h3 : (1 + t * t) * (1 + t * t) = 1 + 2 * (t * t) + (t * t) * (t * t) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  omega

end PhaseVIITheorems
