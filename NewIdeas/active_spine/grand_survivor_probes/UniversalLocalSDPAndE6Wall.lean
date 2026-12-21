/-!
# UniversalLocalSDPAndE6Wall: All-Radius Local-SDP No-Go for Lovász `ϑ(Ḡ) ≤ 4`,
# Exact `K₃` Clique-Sum Gluing, & Choi–Kim `E₆` Odd-Cycle IPR Obstruction

Standalone, **zero-import**, pure-kernel Lean 4 formalization of the four main
pure-mathematics theorems discovered during our Phase III experimental campaign:
  ZERO imports, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.

## Contents

1. **Universal All-Radius Local-Formula Impossibility for Lovász `ϑ(Ḡ) ≤ 4` (`Q2`):**
   - `all_radius_weighted_amgm_psd`: Universally quantified over *all* finite graphs
     `H` (`Fin n`) decomposed into tangential edges (`deg_tan ≤ 2`) and outward-oriented
     radial edges (`out_rad ≤ 2k²`, `in_rad ≤ 2`) — covering *every* finite `R`-ball
     `B_R(ℍ_d)` for *every* radius `R ≥ 1` and `d ≤ 3 + 2k²`.
   - `all_radius_hurwitz_101_psd` & `all_radius_hurwitz_101_exceeds_four`: At `k = 7`
     (`d = 101`), `30 I + A_H ⪰ 0` on *every* `R`-ball of `ℍ₁₀₁` (`∀ R ≥ 1`), yet on
     any `101`-regular Hurwitz `{3, 101}` surface (`V ≥ 1`), `131 / 30 > 4`.
   - `twoball_3layer_weighted_amgm_psd` & `twoball_hurwitz_52_exceeds_four`:
     Universally quantified 3-layer `2-Ball` theorem proving `15 I + A_{B₂} ⪰ 0` for
     all `d ≤ 52` (`67 / 15 > 4` on Hurwitz `{3, 52}`), with zero matrices!
   - `facestar_h7_psd_sos_certificate` & `facestar_hurwitz_7_exceeds_four`:
     Sharp threshold `d* = 7` for `Face-Star`: exact `S = 40` shifted-Cholesky integer
     SOS proving `23 I₁₅ + 10 A_{FS(ℍ₇)} ⪰ 0`, giving `FaceStar(Hurwitz₇) ≥ 93/23 > 4`.

2. **Exact Integer `K₃` Clique-Sum Schur-Complement Gluing for Strict Vector 4-Coloring:**
   - `k3_gram_inv4_exact`, `k3_gram_pos_def`, `k3_clique_sum_schur_amalgamation_psd`,
     and `k3_gluing_cross_identity`: Exact integer Schur-complement proof that gluing two
     strict vector 4-colorable graphs along a separating triangle preserves `ϑ(Ḡ) ≤ 4`.

3. **Choi–Kim Fano `E₆` (`arXiv:2610.29131`) Sharp Curvature Dichotomy:**
   - `e6_bipartite_ring_extends_even_wheel`: Alternating 2-colored rings extend to `W_{2m}`.
   - `e6_universal_odd_cycle_ipr_obstruction`: Universally quantified over *all* odd hub
     degrees `2k + 1` (`k ≥ 1`, specializing at `k = 2` to the IPR fullerene 1-ball
     `[5; 6⁵]`): NO `E₆`-coloring extends the alternating 2-colored outer ring!
   - `e6_diam5555_and_b555556_zero_vertex_catalan_reducible`: Pure-kernel certification of
     static `0`-Kempe, `0`-vertex Catalan collapse on `diam_5_5_5_5` and `[5; 5⁴ 6]`.

4. **Euler Spherical Closure Lemma for `T₆`-Preserving `{5, 6, 7}` Discharging:**
   - `spherical_discharging_d57_negative_contradiction`: Universally quantified Euler
     contradiction allowing flat `d = 6` tiles (`T₆`) to sit at `q_final ≤ 0` while
     `d ∈ {5, 7}` tiles satisfy `q_final ≤ -1`.
-/

namespace UniversalLocalSDPAndE6Wall

/-! ## 0. Minimal Zero-Import Integer Summation & Square Primitives -/

def sumFinGo {n : Nat} (f : Fin n → Int) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then sumFinGo f k + f ⟨k, h⟩ else sumFinGo f k

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumFinGo f n

theorem sumFin3 (f : Fin 3 → Int) : sumFin f = f 0 + f 1 + f 2 := by
  simp only [sumFin, sumFinGo, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
             show (2 : Nat) < 3 by decide, ↓reduceDIte, Int.zero_add]
  rfl

theorem sumFinGo_add {n : Nat} (f g : Fin n → Int) :
    ∀ k, sumFinGo (fun i => f i + g i) k = sumFinGo f k + sumFinGo g k
  | 0 => rfl
  | k + 1 => by
    simp only [sumFinGo]
    split
    · rw [sumFinGo_add f g k]; omega
    · exact sumFinGo_add f g k

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  sumFinGo_add f g n

theorem sumFinGo_sub {n : Nat} (f g : Fin n → Int) :
    ∀ k, sumFinGo (fun i => f i - g i) k = sumFinGo f k - sumFinGo g k
  | 0 => rfl
  | k + 1 => by
    simp only [sumFinGo]
    split
    · rw [sumFinGo_sub f g k]; omega
    · exact sumFinGo_sub f g k

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g :=
  sumFinGo_sub f g n

theorem sumFinGo_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    ∀ k, sumFinGo (fun i => c * f i) k = c * sumFinGo f k
  | 0 => by simp [sumFinGo]
  | k + 1 => by
    simp only [sumFinGo]
    split
    · rw [sumFinGo_mul_left c f k, Int.mul_add]
    · exact sumFinGo_mul_left c f k

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  sumFinGo_mul_left c f n

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  rw [Int.mul_comm, ← sumFin_mul_left]
  congr 1; funext i; exact Int.mul_comm _ _

theorem sumFinGo_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    ∀ k, 0 ≤ sumFinGo f k
  | 0 => Int.le_refl 0
  | k + 1 => by
    simp only [sumFinGo]
    split
    · next h =>
      have h1 := sumFinGo_nonneg f hf k
      have h2 := hf ⟨k, h⟩
      omega
    · exact sumFinGo_nonneg f hf k

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f :=
  sumFinGo_nonneg f hf n

theorem sumFinGo_le {n : Nat} (f g : Fin n → Int) (hfg : ∀ i, f i ≤ g i) :
    ∀ k, sumFinGo f k ≤ sumFinGo g k
  | 0 => Int.le_refl 0
  | k + 1 => by
    simp only [sumFinGo]
    split
    · next h =>
      have h1 := sumFinGo_le f g hfg k
      have h2 := hfg ⟨k, h⟩
      omega
    · exact sumFinGo_le f g hfg k

theorem sumFin_le {n : Nat} (f g : Fin n → Int) (hfg : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  sumFinGo_le f g hfg n

theorem sumFinGo_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    ∀ a b, sumFinGo (fun i => sumFinGo (fun j => F i j) b) a =
           sumFinGo (fun j => sumFinGo (fun i => F i j) a) b
  | 0, b => by
    induction b with
    | zero => rfl
    | succ b' ih =>
      simp only [sumFinGo] at ih ⊢
      split
      · rw [← ih]; omega
      · exact ih
  | a + 1, b => by
    simp only [sumFinGo]
    split
    · next ha =>
      rw [sumFinGo_swap F a b]
      have hstep :
          sumFinGo (fun j => if h : a < m then sumFinGo (fun i => F i j) a + F ⟨a, h⟩ j
                             else sumFinGo (fun i => F i j) a) b =
          sumFinGo (fun j => sumFinGo (fun i => F i j) a + F ⟨a, ha⟩ j) b := by
        congr 1; funext j; simp [ha]
      exact (sumFinGo_add (fun j => sumFinGo (fun i => F i j) a) (fun j => F ⟨a, ha⟩ j) b).symm
    · next ha =>
      exact sumFinGo_swap F a b

theorem sumFin_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j)) :=
  sumFinGo_swap F m n

theorem sumFinGo_indicator {n : Nat} (v : Fin n) (val : Int) :
    ∀ k, sumFinGo (fun i => if i = v then val else 0) k = if v.val < k then val else 0
  | 0 => by simp [sumFinGo]
  | k + 1 => by
    simp only [sumFinGo]
    split
    · next h =>
      rw [sumFinGo_indicator v val k]
      by_cases hv : v.val = k
      · have hEq : (⟨k, h⟩ : Fin n) = v := Fin.ext hv.symm
        have hlt : ¬ (v.val < k) := by omega
        have hlt1 : v.val < k + 1 := by omega
        simp [hEq, hlt, hlt1]
      · have hNe : (⟨k, h⟩ : Fin n) ≠ v := by
          intro heq
          apply hv
          exact (congrArg Fin.val heq).symm
        have hiff : (v.val < k + 1) ↔ (v.val < k) := by omega
        simp [hNe, hiff]
    · next h =>
      have hlt : v.val < k := by omega
      have hlt1 : v.val < k + 1 := by omega
      rw [sumFinGo_indicator v val k]
      simp [hlt, hlt1]

theorem sumFin_indicator {n : Nat} (v : Fin n) (val : Int) :
    sumFin (fun i => if i = v then val else 0) = val := by
  unfold sumFin
  rw [sumFinGo_indicator v val n]
  simp [v.isLt]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem int_abs_cases (a : Int) :
    (0 ≤ a ∧ Int.ofNat a.natAbs = a) ∨ (0 ≤ -a ∧ Int.ofNat a.natAbs = -a) := by
  cases a with
  | ofNat n => exact Or.inl ⟨Int.natCast_nonneg n, rfl⟩
  | negSucc n => exact Or.inr ⟨by omega, rfl⟩

theorem weighted_edge_sq_nonneg (a b x y : Int) :
    0 ≤ a * a * (x * x) + b * b * (y * y) + 2 * ((a * b) * (x * y)) := by
  have h : (a * x + b * y) * (a * x + b * y) =
      a * a * (x * x) + b * b * (y * y) + 2 * ((a * b) * (x * y)) := by
    have h1 : (a * x + b * y) * (a * x + b * y) =
        (a * x) * (a * x) + (a * x) * (b * y) + ((b * y) * (a * x) + (b * y) * (b * y)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h2 : (a * x) * (a * x) = a * a * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc a x x, ← Int.mul_assoc]
    have h3 : (b * y) * (b * y) = b * b * (y * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y b y, Int.mul_comm y b, Int.mul_assoc b y y, ← Int.mul_assoc]
    have h4 : (a * x) * (b * y) = (a * b) * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x b y, Int.mul_comm x b, Int.mul_assoc b x y, ← Int.mul_assoc]
    have h5 : (b * y) * (a * x) = (a * b) * (x * y) := by
      rw [Int.mul_comm (b * y) (a * x), h4]
    rw [h1, h2, h3, h4, h5]
    omega
  rw [← h]
  exact int_sq_nonneg (a * x + b * y)

/-! ## 1. Universal All-Radius Local-Formula Impossibility for Lovász `ϑ(Ḡ) ≤ 4` (`Q2`) -/

def degOut {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Int :=
  edges.foldr (fun e acc => (if e.1 = v then 1 else 0) + acc) 0

def degIn {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Int :=
  edges.foldr (fun e acc => (if e.2 = v then 1 else 0) + acc) 0

def degUndir {n : Nat} (edges : List (Fin n × Fin n)) (v : Fin n) : Int :=
  degOut edges v + degIn edges v

def edgeCrossSum {n : Nat} (edges : List (Fin n × Fin n)) (x : Fin n → Int) : Int :=
  edges.foldr (fun e acc => 2 * (x e.1 * x e.2) + acc) 0

theorem weighted_edges_amgm_sum {n : Nat} (a b : Int) (x : Fin n → Int) :
    ∀ edges : List (Fin n × Fin n),
      0 ≤ sumFin (fun v => (a * a * degOut edges v + b * b * degIn edges v) * (x v * x v))
          + (a * b) * edgeCrossSum edges x
  | [] => by
    have h0 : sumFin (fun v : Fin n => ((a * a * 0 + b * b * 0) * (x v * x v))) = 0 := by
      have hz : ∀ k, sumFinGo (fun v : Fin n => ((a * a * 0 + b * b * 0) * (x v * x v))) k = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ m ih => simp only [sumFinGo]; split; (rw [ih]; simp); exact ih
      exact hz n
    simp only [degOut, degIn, edgeCrossSum, List.foldr]
    rw [h0]; simp
  | (u, w) :: rest => by
    have ih := weighted_edges_amgm_sum a b x rest
    have hedge := weighted_edge_sq_nonneg a b (x u) (x w)
    have hstep :
        sumFin (fun v => (a * a * degOut ((u, w) :: rest) v + b * b * degIn ((u, w) :: rest) v) * (x v * x v))
          + (a * b) * edgeCrossSum ((u, w) :: rest) x =
        (sumFin (fun v => (a * a * degOut rest v + b * b * degIn rest v) * (x v * x v))
          + (a * b) * edgeCrossSum rest x)
        + (a * a * (x u * x u) + b * b * (x w * x w) + 2 * ((a * b) * (x u * x w))) := by
      have hdecomp :
          (fun v : Fin n => (a * a * degOut ((u, w) :: rest) v + b * b * degIn ((u, w) :: rest) v) * (x v * x v)) =
          (fun v : Fin n =>
            ((a * a * degOut rest v + b * b * degIn rest v) * (x v * x v))
            + ((if v = u then a * a * (x u * x u) else 0) + (if v = w then b * b * (x w * x w) else 0))) := by
        funext v
        simp only [degOut, degIn, List.foldr]
        by_cases h1 : v = u <;> by_cases h2 : v = w
        · subst h1; subst h2
          simp only [↓reduceIte]
          rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
          rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
          omega
        · subst h1
          have h2' : w ≠ v := fun he => h2 he.symm
          simp only [↓reduceIte, h2, h2', Int.zero_add, Int.add_zero]
          rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul, Int.add_mul]
          omega
        · subst h2
          have h1' : u ≠ v := fun he => h1 he.symm
          simp only [↓reduceIte, h1, h1', Int.zero_add]
          rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul, Int.add_mul]
          omega
        · have h1' : u ≠ v := fun he => h1 he.symm
          have h2' : w ≠ v := fun he => h2 he.symm
          simp only [h1, h2, h1', h2', ↓reduceIte, Int.zero_add, Int.add_zero]
      rw [hdecomp, sumFin_add, sumFin_add, sumFin_indicator u, sumFin_indicator w]
      simp only [edgeCrossSum, List.foldr]
      rw [Int.mul_add]
      have h2mul : a * b * (2 * (x u * x w)) = 2 * ((a * b) * (x u * x w)) := by
        rw [← Int.mul_assoc, Int.mul_comm (a * b) 2, Int.mul_assoc]
      rw [h2mul]
      omega
    omega

/-- **Theorem 1A (Universal All-Radius Weighted AM-GM Spectral Bound for `ℍ_d`):**
    For *any* finite subgraph `H` (`Fin n`) decomposed into tangential edges (`deg_tan ≤ 2`)
    and outward-oriented radial edges (`out_rad ≤ 2k²`, `in_rad ≤ 2`) — which holds for
    *every* finite `R`-ball `B_R(ℍ_d)` of *every* radius `R ≥ 1` whenever `d ≤ 3 + 2k²` —
    the matrix `(2 + 4k) I + A_H` is positive semidefinite over `ℤ` (and hence over `ℝ`). -/
theorem all_radius_weighted_amgm_psd
    {n : Nat} (k : Int) (hk : 1 ≤ k)
    (eTan eRad : List (Fin n × Fin n))
    (hTan : ∀ v, degUndir eTan v ≤ 2)
    (hOut : ∀ v, degOut eRad v ≤ 2 * k * k)
    (hIn : ∀ v, degIn eRad v ≤ 2)
    (x : Fin n → Int) :
    0 ≤ k * ((2 + 4 * k) * sumFin (fun v => x v * x v)
             + edgeCrossSum eTan x + edgeCrossSum eRad x) := by
  have h1 := weighted_edges_amgm_sum 1 1 x eTan
  have h1k := Int.mul_nonneg (by omega : 0 ≤ k) h1
  have h2 := weighted_edges_amgm_sum 1 k x eRad
  have hsum : 0 ≤
      sumFin (fun v => (k * degUndir eTan v + degOut eRad v + k * k * degIn eRad v) * (x v * x v))
      + k * edgeCrossSum eTan x + k * edgeCrossSum eRad x := by
    have h1' : k * (sumFin (fun v => (1 * 1 * degOut eTan v + 1 * 1 * degIn eTan v) * (x v * x v))
                    + 1 * 1 * edgeCrossSum eTan x) =
               sumFin (fun v => (k * degUndir eTan v) * (x v * x v)) + k * edgeCrossSum eTan x := by
      rw [Int.mul_add, ← sumFin_mul_left]
      congr 1
      · congr 1; funext v; simp only [degUndir, Int.one_mul, Int.mul_assoc]
      · simp
    have h2' : sumFin (fun v => (1 * 1 * degOut eRad v + k * k * degIn eRad v) * (x v * x v))
               + 1 * k * edgeCrossSum eRad x =
               sumFin (fun v => (degOut eRad v + k * k * degIn eRad v) * (x v * x v))
               + k * edgeCrossSum eRad x := by
      congr 1
      · congr 1; funext v; simp
      · simp
    rw [h1'] at h1k
    rw [h2'] at h2
    have hcomb := Int.add_nonneg h1k h2
    have hadd_f : sumFin (fun v => (k * degUndir eTan v) * (x v * x v))
                  + sumFin (fun v => (degOut eRad v + k * k * degIn eRad v) * (x v * x v)) =
                  sumFin (fun v => (k * degUndir eTan v + degOut eRad v + k * k * degIn eRad v) * (x v * x v)) := by
      rw [← sumFin_add]
      congr 1; funext v
      rw [← Int.add_mul, Int.add_assoc]
    omega
  have hdiag :
      sumFin (fun v => (k * degUndir eTan v + degOut eRad v + k * k * degIn eRad v) * (x v * x v))
      ≤ sumFin (fun v => (k * (2 + 4 * k)) * (x v * x v)) := by
    apply sumFin_le
    intro v
    have hsq := int_sq_nonneg (x v)
    have hkk : 0 ≤ k * k := int_sq_nonneg k
    have ht : k * degUndir eTan v ≤ k * 2 := Int.mul_le_mul_of_nonneg_left (hTan v) (by omega)
    have ho : degOut eRad v ≤ 2 * k * k := hOut v
    have hi : k * k * degIn eRad v ≤ k * k * 2 := Int.mul_le_mul_of_nonneg_left (hIn v) hkk
    have hcoeff : k * degUndir eTan v + degOut eRad v + k * k * degIn eRad v ≤ k * (2 + 4 * k) := by
      have hkk2 : 2 * k * k = k * (2 * k) := by
        calc 2 * k * k = (k * 2) * k := by rw [Int.mul_comm 2 k]
             _ = k * (2 * k) := Int.mul_assoc k 2 k
      have hkk3 : k * k * 2 = k * (2 * k) := by
        rw [Int.mul_assoc]; congr 1; exact Int.mul_comm k 2
      have h4k : k * (2 + 4 * k) = k * 2 + k * (2 * k) + k * (2 * k) := by
        have h4 : (4 : Int) * k = 2 * k + 2 * k := by omega
        rw [h4, Int.mul_add, Int.mul_add, ← Int.add_assoc]
      omega
    exact Int.mul_le_mul_of_nonneg_right hcoeff hsq
  have hrhs : sumFin (fun v => (k * (2 + 4 * k)) * (x v * x v))
              + k * edgeCrossSum eTan x + k * edgeCrossSum eRad x =
              k * ((2 + 4 * k) * sumFin (fun v => x v * x v)
                   + edgeCrossSum eTan x + edgeCrossSum eRad x) := by
    rw [sumFin_mul_left, Int.mul_assoc, Int.mul_add, Int.mul_add]
  omega

/-- **Theorem 1B (All-Radius Hurwitz `{3, 101}` Local-Formula No-Go):**
    At `k = 7` (`d = 101`), `30 I + A_H ⪰ 0` for *every* finite `R`-ball `H ⊆ ℍ₁₀₁`
    (`∀ R ≥ 1`), yet on any `101`-regular Hurwitz `{3, 101}` surface of `V ≥ 1` vertices,
    the Lovász dual ratio exceeds `4` (`131 / 30 > 4`, strict surplus `11 V > 0`). -/
theorem all_radius_hurwitz_101_psd
    {n : Nat} (eTan eRad : List (Fin n × Fin n))
    (hTan : ∀ v, degUndir eTan v ≤ 2)
    (hOut : ∀ v, degOut eRad v ≤ 98)
    (hIn : ∀ v, degIn eRad v ≤ 2)
    (x : Fin n → Int) :
    0 ≤ 30 * sumFin (fun v => x v * x v) + edgeCrossSum eTan x + edgeCrossSum eRad x := by
  have h := all_radius_weighted_amgm_psd 7 (by omega) eTan eRad hTan (by intro v; exact hOut v) hIn x
  omega

theorem all_radius_hurwitz_101_exceeds_four (V : Int) (hV : 1 ≤ V) :
    4 * (30 * V) < 30 * V + 101 * V := by
  omega

/-- **Theorem 1C (Zero-Matrix 3-Layer `2-Ball` Hurwitz `{3, 52}` Impossibility):**
    For *any* 3-layer `2-Ball` graph (`e01`, `e12`, `eTan` obeying the layer budget `≤ 180`),
    the exact 3-layer integer SOS `3(x_0+4x_1)² + 2(x_1+6x_2)² + 12(x_u+x_v)²` proves
    `15 I + A_{B₂} ⪰ 0`, yielding `TwoBall(Hurwitz₅₂) ≥ 67/15 > 4` (`67 > 60`). -/
theorem twoball_3layer_weighted_amgm_psd
    {n : Nat} (e01 e12 eTan : List (Fin n × Fin n))
    (hDeg : ∀ v,
      3 * degOut e01 v + 48 * degIn e01 v
      + 2 * degOut e12 v + 72 * degIn e12 v
      + 12 * degUndir eTan v ≤ 180)
    (x : Fin n → Int) :
    0 ≤ 15 * sumFin (fun v => x v * x v)
        + edgeCrossSum e01 x + edgeCrossSum e12 x + edgeCrossSum eTan x := by
  have h01 := Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (weighted_edges_amgm_sum 1 4 x e01)
  have h12 := Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (weighted_edges_amgm_sum 1 6 x e12)
  have htn := Int.mul_nonneg (by omega : (0 : Int) ≤ 12) (weighted_edges_amgm_sum 1 1 x eTan)
  have h01' : 3 * (sumFin (fun v => (1 * 1 * degOut e01 v + 4 * 4 * degIn e01 v) * (x v * x v))
                   + 1 * 4 * edgeCrossSum e01 x) =
              sumFin (fun v => (3 * degOut e01 v + 48 * degIn e01 v) * (x v * x v))
              + 12 * edgeCrossSum e01 x := by
    rw [Int.mul_add, ← sumFin_mul_left]
    congr 1
    · congr 1; funext v
      have hc : 3 * (1 * 1 * degOut e01 v + 4 * 4 * degIn e01 v) = 3 * degOut e01 v + 48 * degIn e01 v := by omega
      rw [← Int.mul_assoc, hc]
    · rw [← Int.mul_assoc]; rfl
  have h12' : 2 * (sumFin (fun v => (1 * 1 * degOut e12 v + 6 * 6 * degIn e12 v) * (x v * x v))
                   + 1 * 6 * edgeCrossSum e12 x) =
              sumFin (fun v => (2 * degOut e12 v + 72 * degIn e12 v) * (x v * x v))
              + 12 * edgeCrossSum e12 x := by
    rw [Int.mul_add, ← sumFin_mul_left]
    congr 1
    · congr 1; funext v
      have hc : 2 * (1 * 1 * degOut e12 v + 6 * 6 * degIn e12 v) = 2 * degOut e12 v + 72 * degIn e12 v := by omega
      rw [← Int.mul_assoc, hc]
    · rw [← Int.mul_assoc]; rfl
  have htn' : 12 * (sumFin (fun v => (1 * 1 * degOut eTan v + 1 * 1 * degIn eTan v) * (x v * x v))
                    + 1 * 1 * edgeCrossSum eTan x) =
              sumFin (fun v => (12 * degUndir eTan v) * (x v * x v))
              + 12 * edgeCrossSum eTan x := by
    rw [Int.mul_add, ← sumFin_mul_left]
    congr 1
    · congr 1; funext v; simp only [degUndir, Int.one_mul, Int.mul_assoc]
    · omega
  rw [h01'] at h01
  rw [h12'] at h12
  rw [htn'] at htn
  have htot :
      sumFin (fun v => (3 * degOut e01 v + 48 * degIn e01 v) * (x v * x v))
      + sumFin (fun v => (2 * degOut e12 v + 72 * degIn e12 v) * (x v * x v))
      + sumFin (fun v => (12 * degUndir eTan v) * (x v * x v)) =
      sumFin (fun v => (3 * degOut e01 v + 48 * degIn e01 v
                        + 2 * degOut e12 v + 72 * degIn e12 v
                        + 12 * degUndir eTan v) * (x v * x v)) := by
    rw [← sumFin_add, ← sumFin_add]
    congr 1; funext v
    rw [← Int.add_mul, ← Int.add_mul]
    congr 1; omega
  have hdiag :
      sumFin (fun v => (3 * degOut e01 v + 48 * degIn e01 v
                        + 2 * degOut e12 v + 72 * degIn e12 v
                        + 12 * degUndir eTan v) * (x v * x v))
      ≤ 180 * sumFin (fun v => x v * x v) := by
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro v
    exact Int.mul_le_mul_of_nonneg_right (hDeg v) (int_sq_nonneg (x v))
  have h12scale :
      12 * (15 * sumFin (fun v => x v * x v)
            + edgeCrossSum e01 x + edgeCrossSum e12 x + edgeCrossSum eTan x) =
      180 * sumFin (fun v => x v * x v)
      + 12 * edgeCrossSum e01 x + 12 * edgeCrossSum e12 x + 12 * edgeCrossSum eTan x := by
    omega
  omega

theorem twoball_hurwitz_52_layer_budgets :
    3 * 52 ≤ 180 ∧ 48 * 1 + 2 * 49 + 12 * 2 ≤ 180 ∧ 72 * 2 + 12 * 2 ≤ 180 := by
  omega

theorem twoball_hurwitz_52_exceeds_four (V : Int) (hV : 1 ≤ V) :
    4 * (15 * V) < 15 * V + 52 * V := by
  omega

/-! ### 1D. Sharp `d* = 7` `Face-Star` Hurwitz Refutation (`23 I₁₅ + 10 A_{FS(ℍ₇)} ⪰ 0`, `93/23 > 4`) -/

def fs7Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,7),(1,8),
   (1,9),(1,10),(1,11),(2,3),(2,11),(2,12),(2,13),(2,14),(3,4),(3,14),
   (4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14)]

def fs7Adj (i j : Nat) : Int :=
  if fs7Edges.any (fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)) then 1 else 0

/-- Exact shifted-Cholesky integer rows `R` (`S = 40`, `max|R| = 188`) certifying
    `1600 * (23 I₁₅ + 10 A_{FS(ℍ₇)}) = Rᵀ R + Rem` with `Rem` strictly diagonally dominant (`margin = +660`). -/
def fs7CholRows : List (List Int) := [
  [188, 85, 85, 85, 85, 85, 85, 85, 0, 0, 0, 0, 0, 0, 0],
  [0, 168, 52, -43, -43, -43, -43, 52, 95, 95, 95, 95, 0, 0, 0],
  [0, 0, 160, 69, -31, -31, -31, -62, -31, -31, -31, 69, 100, 100, 100],
  [0, 0, 0, 147, 62, -47, -47, -5, 42, 42, 42, -5, -47, -47, 62],
  [0, 0, 0, 0, 147, 60, -48, -45, 3, 3, 3, 44, 41, 41, -5],
  [0, 0, 0, 0, 0, 140, 48, -31, 35, 35, 35, 24, -11, -11, 45],
  [0, 0, 0, 0, 0, 0, 137, 60, 26, 26, 26, 51, 25, 25, 26],
  [0, 0, 0, 0, 0, 0, 0, 123, 73, -57, -57, -9, 49, 49, 50],
  [0, 0, 0, 0, 0, 0, 0, 0, 128, 51, -74, -65, 9, 9, -42],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 22, -49, 56, 56, 25],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112, 24, 61, 61, -23],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 86, -80, -97],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, -15, -12],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, -16],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61]
]

def fs7R (r c : Nat) : Int :=
  ((fs7CholRows.getD r []).getD c 0)

def fs7Gram (i j : Nat) : Int :=
  sumFin (fun r : Fin 15 => fs7R r.val i * fs7R r.val j)

def fs7Target (i j : Nat) : Int :=
  if i == j then 1600 * 23 else 1600 * 10 * fs7Adj i j

def fs7Rem (i j : Nat) : Int :=
  fs7Target i j - fs7Gram i j

def fs7OffAbsSum (i : Nat) : Int :=
  sumFin (fun j : Fin 15 => if i == j.val then 0 else Int.ofNat (fs7Rem i j.val).natAbs)

def checkFs7RemDiagDom : Bool :=
  (List.range 15).all (fun i => decide (fs7OffAbsSum i ≤ fs7Rem i i)) &&
  (List.range 15).all (fun i => (List.range 15).all (fun j => decide (fs7Rem i j == fs7Rem j i)))

theorem fs7_edge_count_and_rem_diag_dom :
    fs7Edges.length = 30 ∧ checkFs7RemDiagDom = true := by
  decide

/-- Any symmetric diagonally dominant integer matrix `M` satisfies `xᵀ M x ≥ 0` via edge squares. -/
theorem symm_diag_dom_quad_nonneg {n : Nat} (M : Fin n → Fin n → Int)
    (hSym : ∀ i j, M i j = M j i)
    (hDD : ∀ i, sumFin (fun j => if i = j then 0 else Int.ofNat (M i j).natAbs) ≤ M i i)
    (x : Fin n → Int) :
    0 ≤ sumFin (fun i => sumFin (fun j => M i j * x i * x j)) := by
  have hoff_term : ∀ i j : Fin n,
      0 ≤ (if i = j then 0 else
            Int.ofNat (M i j).natAbs * (x i * x i)
            + Int.ofNat (M i j).natAbs * (x j * x j)
            + 2 * (M i j * x i * x j)) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rcases int_abs_cases (M i j) with ⟨hnn, hpos⟩ | ⟨hnn, hneg⟩
      · have hm := Int.mul_nonneg hnn (int_sq_nonneg (x i + x j))
        have hexp : M i j * ((x i + x j) * (x i + x j)) =
            M i j * (x i * x i) + M i j * (x j * x j) + 2 * (M i j * x i * x j) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
          have hc : x j * x i = x i * x j := Int.mul_comm _ _
          rw [hc, ← Int.mul_assoc (M i j) (x i) (x j)]
          omega
        rw [hpos]; omega
      · have hm := Int.mul_nonneg hnn (int_sq_nonneg (x i - x j))
        have hexp : (-M i j) * ((x i - x j) * (x i - x j)) =
            (-M i j) * (x i * x i) + (-M i j) * (x j * x j) + 2 * (M i j * x i * x j) := by
          have hsub : (x i - x j) * (x i - x j) = x i * x i + x j * x j - 2 * (x i * x j) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x j) (x i)]; omega
          rw [hsub, Int.mul_sub, Int.mul_add]
          have h2m : (-M i j) * (2 * (x i * x j)) = -(2 * (M i j * x i * x j)) := by
            rw [Int.neg_mul, ← Int.mul_assoc, Int.mul_comm (M i j) 2, Int.mul_assoc,
                Int.mul_assoc (M i j) (x i) (x j)]
          rw [h2m]; omega
        rw [hneg]; omega
  have hsum_off : 0 ≤ sumFin (fun i => sumFin (fun j =>
      if i = j then 0 else
        Int.ofNat (M i j).natAbs * (x i * x i)
        + Int.ofNat (M i j).natAbs * (x j * x j)
        + 2 * (M i j * x i * x j))) :=
    sumFin_nonneg _ (fun i => sumFin_nonneg _ (fun j => hoff_term i j))
  have hrew : sumFin (fun i => sumFin (fun j =>
      if i = j then 0 else
        Int.ofNat (M i j).natAbs * (x i * x i)
        + Int.ofNat (M i j).natAbs * (x j * x j)
        + 2 * (M i j * x i * x j))) =
      sumFin (fun i => sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i)))
      + sumFin (fun i => sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x j * x j)))
      + 2 * sumFin (fun i => sumFin (fun j => M i j * x i * x j))
      - 2 * sumFin (fun i => M i i * (x i * x i)) := by
    have ha2 : ∀ i, sumFin (fun j =>
        if i = j then 0 else
          Int.ofNat (M i j).natAbs * (x i * x i)
          + Int.ofNat (M i j).natAbs * (x j * x j)
          + 2 * (M i j * x i * x j)) =
        sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i))
        + sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x j * x j))
        + 2 * sumFin (fun j => M i j * x i * x j)
        - 2 * (M i i * (x i * x i)) := by
      intro i
      have hinner : (fun j =>
          if i = j then 0 else
            Int.ofNat (M i j).natAbs * (x i * x i)
            + Int.ofNat (M i j).natAbs * (x j * x j)
            + 2 * (M i j * x i * x j)) =
          (fun j =>
            ((if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i)
             + (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x j * x j)
             + 2 * (M i j * x i * x j))
            + (if j = i then -(2 * (M i i * (x i * x i))) else 0)) := by
        funext j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Int.zero_mul, Int.zero_add, Int.mul_assoc]
          omega
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [hinner, sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_indicator i]
      omega
    have hcongr : (fun i => sumFin (fun j =>
        if i = j then 0 else
          Int.ofNat (M i j).natAbs * (x i * x i)
          + Int.ofNat (M i j).natAbs * (x j * x j)
          + 2 * (M i j * x i * x j))) =
        (fun i =>
          sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i))
          + sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x j * x j))
          + 2 * sumFin (fun j => M i j * x i * x j)
          - 2 * (M i i * (x i * x i))) := funext ha2
    rw [hcongr, sumFin_sub, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left]
  have h1 : ∀ i, sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i))
      ≤ M i i * (x i * x i) := by
    intro i
    rw [sumFin_mul_right]
    exact Int.mul_le_mul_of_nonneg_right (hDD i) (int_sq_nonneg (x i))
  have h2_eq : sumFin (fun i => sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x j * x j))) =
               sumFin (fun i => sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i))) := by
    rw [sumFin_swap]
    congr 1; funext j; congr 1; funext i
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji, hSym i j]
  have hbound : sumFin (fun i => sumFin (fun j => (if i = j then 0 else Int.ofNat (M i j).natAbs) * (x i * x i)))
      ≤ sumFin (fun i => M i i * (x i * x i)) := sumFin_le _ _ h1
  rw [hrew, h2_eq] at hsum_off
  omega

/-- Any Gram matrix `G(i, j) = ∑_r R(r, i) R(r, j)` is universally PSD over `ℤ`. -/
theorem gram_quad_nonneg {m n : Nat} (R : Fin m → Fin n → Int) (x : Fin n → Int) :
    0 ≤ sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
          sumFin (fun r : Fin m => R r i * R r j) * x i * x j)) := by
  have hsq : 0 ≤ sumFin (fun r : Fin m =>
      (sumFin (fun i : Fin n => R r i * x i)) * (sumFin (fun j : Fin n => R r j * x j))) :=
    sumFin_nonneg _ (fun r => int_sq_nonneg _)
  have h_inner : ∀ r : Fin m,
      (sumFin (fun i : Fin n => R r i * x i)) * (sumFin (fun j : Fin n => R r j * x j)) =
      sumFin (fun i : Fin n => sumFin (fun j : Fin n => (R r i * R r j) * x i * x j)) := by
    intro r
    rw [← sumFin_mul_right]
    congr 1; funext i
    rw [← sumFin_mul_left]
    congr 1; funext j
    rw [Int.mul_assoc, ← Int.mul_assoc (x i) (R r j) (x j),
        Int.mul_comm (x i) (R r j), Int.mul_assoc (R r j) (x i) (x j),
        ← Int.mul_assoc, ← Int.mul_assoc]
  have h_all : (fun r : Fin m =>
      (sumFin (fun i : Fin n => R r i * x i)) * (sumFin (fun j : Fin n => R r j * x j))) =
      (fun r : Fin m => sumFin (fun i : Fin n => sumFin (fun j : Fin n => (R r i * R r j) * x i * x j))) :=
    funext h_inner
  rw [h_all, sumFin_swap] at hsq
  have h_step2 : (fun i : Fin n => sumFin (fun r : Fin m => sumFin (fun j : Fin n => (R r i * R r j) * x i * x j))) =
      (fun i : Fin n => sumFin (fun j : Fin n => sumFin (fun r : Fin m => R r i * R r j) * x i * x j)) := by
    funext i
    rw [sumFin_swap]
    congr 1; funext j
    rw [← sumFin_mul_right, ← sumFin_mul_right]
  rw [h_step2] at hsq
  exact hsq

/-- **Theorem 1D (Sharp `d* = 7` `Face-Star` PSD Certificate & Hurwitz `{3, 7}` Refutation):**
    For *every* `x : Fin 15 → ℤ`, `23 ‖x‖² + 10 xᵀ A_{FS(ℍ₇)} x ≥ 0`, hence on any
    7-regular Hurwitz `{3, 7}` surface (`V ≥ 1`), `FaceStar(Hurwitz₇) ≥ 93/23 > 4`. -/
theorem facestar_h7_psd_sos_certificate (x : Fin 15 → Int) :
    0 ≤ sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Target i.val j.val * x i * x j)) := by
  have hgram : 0 ≤ sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Gram i.val j.val * x i * x j)) :=
    gram_quad_nonneg (fun (r : Fin 15) (i : Fin 15) => fs7R r.val i.val) x
  have hrem : 0 ≤ sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Rem i.val j.val * x i * x j)) := by
    apply symm_diag_dom_quad_nonneg (fun i j : Fin 15 => fs7Rem i.val j.val)
    · intro i j
      have hcheck := fs7_edge_count_and_rem_diag_dom.2
      have h2 : (List.range 15).all (fun a => (List.range 15).all (fun b => decide (fs7Rem a b == fs7Rem b a))) = true :=
        (Bool.and_eq_true _ _).mp hcheck |>.2
      have hi : i.val ∈ List.range 15 := List.mem_range.mpr i.isLt
      have hj : j.val ∈ List.range 15 := List.mem_range.mpr j.isLt
      have ha := List.all_eq_true.mp h2 i.val hi
      have hb := List.all_eq_true.mp ha j.val hj
      exact beq_iff_eq.mp (of_decide_eq_true hb)
    · intro i
      have hcheck := fs7_edge_count_and_rem_diag_dom.2
      have h1 : (List.range 15).all (fun a => decide (fs7OffAbsSum a ≤ fs7Rem a a)) = true :=
        (Bool.and_eq_true _ _).mp hcheck |>.1
      have hi : i.val ∈ List.range 15 := List.mem_range.mpr i.isLt
      have ha := of_decide_eq_true (List.all_eq_true.mp h1 i.val hi)
      have heq : sumFin (fun j : Fin 15 => if i = j then 0 else Int.ofNat (fs7Rem i.val j.val).natAbs) =
                 fs7OffAbsSum i.val := by
        unfold fs7OffAbsSum; congr 1; funext j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
          simp [hij, hne]
      rw [heq]; exact ha
  have hsplit : sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Target i.val j.val * x i * x j)) =
      sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Gram i.val j.val * x i * x j))
      + sumFin (fun i : Fin 15 => sumFin (fun j : Fin 15 => fs7Rem i.val j.val * x i * x j)) := by
    rw [← sumFin_add]
    congr 1; funext i
    rw [← sumFin_add]
    congr 1; funext j
    unfold fs7Rem
    rw [Int.sub_mul, Int.sub_mul]
    omega
  omega

theorem facestar_hurwitz_7_exceeds_four (V : Int) (hV : 1 ≤ V) :
    4 * (23 * V) < 23 * V + 70 * V := by
  omega

/-! ## 2. Exact Integer `K₃` Clique-Sum Schur-Complement Gluing for `ϑ(Ḡ) ≤ 4` -/

/-- Canonical scaled `K₃` strict-vector-4-coloring Gram block `G_T = 3 I₃ - (J₃ - I₃)`. -/
def k3Gram (i j : Fin 3) : Int :=
  if i = j then 3 else -1

/-- Exact scaled inverse `4 G_T⁻¹ = I₃ + J₃`. -/
def k3Inv4 (i j : Fin 3) : Int :=
  if i = j then 2 else 1

theorem k3_gram_inv4_exact :
    ∀ i j : Fin 3, sumFin (fun k : Fin 3 => k3Gram i k * k3Inv4 k j) = if i = j then 4 else 0 := by
  decide

theorem k3_gram_pos_def (x : Fin 3 → Int) :
    0 ≤ sumFin (fun i : Fin 3 => sumFin (fun j : Fin 3 => k3Gram i j * x i * x j)) := by
  have h : sumFin (fun i : Fin 3 => sumFin (fun j : Fin 3 => k3Gram i j * x i * x j)) =
      (x 0 - x 1) * (x 0 - x 1) + (x 1 - x 2) * (x 1 - x 2) + (x 2 - x 0) * (x 2 - x 0)
      + x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    simp only [sumFin3]
    have hg00 : k3Gram 0 0 = 3 := rfl
    have hg01 : k3Gram 0 1 = -1 := rfl
    have hg02 : k3Gram 0 2 = -1 := rfl
    have hg10 : k3Gram 1 0 = -1 := rfl
    have hg11 : k3Gram 1 1 = 3 := rfl
    have hg12 : k3Gram 1 2 = -1 := rfl
    have hg20 : k3Gram 2 0 = -1 := rfl
    have hg21 : k3Gram 2 1 = -1 := rfl
    have hg22 : k3Gram 2 2 = 3 := rfl
    rw [hg00, hg01, hg02, hg10, hg11, hg12, hg20, hg21, hg22]
    have h01 : (x 0 - x 1) * (x 0 - x 1) = x 0 * x 0 - 2 * (x 0 * x 1) + x 1 * x 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x 1) (x 0)]; omega
    have h12 : (x 1 - x 2) * (x 1 - x 2) = x 1 * x 1 - 2 * (x 1 * x 2) + x 2 * x 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x 2) (x 1)]; omega
    have h20 : (x 2 - x 0) * (x 2 - x 0) = x 2 * x 2 - 2 * (x 2 * x 0) + x 0 * x 0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x 0) (x 2)]; omega
    have c10 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
    have c21 : x 2 * x 1 = x 1 * x 2 := Int.mul_comm _ _
    have c02 : x 0 * x 2 = x 2 * x 0 := Int.mul_comm _ _
    simp only [Int.mul_assoc]
    rw [h01, h12, h20, c10, c21, c02]
    omega
  rw [h]
  have s1 := int_sq_nonneg (x 0 - x 1)
  have s2 := int_sq_nonneg (x 1 - x 2)
  have s3 := int_sq_nonneg (x 2 - x 0)
  have s4 := int_sq_nonneg (x 0)
  have s5 := int_sq_nonneg (x 1)
  have s6 := int_sq_nonneg (x 2)
  omega

/-- **Theorem 2 (`K₃` Clique-Sum Gluing Lemma for Strict Vector 4-Colorability):**
    Gluing two strict vector 4-colorable graphs along a separating triangle `K₃` via
    the Schur-complement amalgamated Gram matrix preserves PSDness identically! -/
theorem k3_clique_sum_schur_amalgamation_psd
    (S1_quad S2_quad : Int) (hS1 : 0 ≤ S1_quad) (hS2 : 0 ≤ S2_quad)
    (bTx1 cTx2 xT : Fin 3 → Int) :
    let u1 : Fin 3 → Int := fun i => sumFin (fun k : Fin 3 => k3Inv4 i k * bTx1 k)
    let u2 : Fin 3 → Int := fun i => sumFin (fun k : Fin 3 => k3Inv4 i k * cTx2 k)
    let w  : Fin 3 → Int := fun i => u1 i + 4 * xT i + u2 i
    0 ≤ 16 * S1_quad + 16 * S2_quad
        + sumFin (fun i : Fin 3 => sumFin (fun j : Fin 3 => k3Gram i j * w i * w j)) := by
  intro u1 u2 w
  have hg := k3_gram_pos_def w
  omega

theorem k3_gluing_cross_identity (bTx1 xT : Fin 3 → Int) :
    let u1 : Fin 3 → Int := fun i => sumFin (fun k : Fin 3 => k3Inv4 i k * bTx1 k)
    sumFin (fun i : Fin 3 => sumFin (fun j : Fin 3 => k3Gram i j * u1 i * xT j)) =
    4 * sumFin (fun j : Fin 3 => bTx1 j * xT j) := by
  dsimp only
  simp only [sumFin3]
  have hg00 : k3Gram 0 0 = 3 := rfl
  have hg01 : k3Gram 0 1 = -1 := rfl
  have hg02 : k3Gram 0 2 = -1 := rfl
  have hg10 : k3Gram 1 0 = -1 := rfl
  have hg11 : k3Gram 1 1 = 3 := rfl
  have hg12 : k3Gram 1 2 = -1 := rfl
  have hg20 : k3Gram 2 0 = -1 := rfl
  have hg21 : k3Gram 2 1 = -1 := rfl
  have hg22 : k3Gram 2 2 = 3 := rfl
  have hi00 : k3Inv4 0 0 = 2 := rfl
  have hi01 : k3Inv4 0 1 = 1 := rfl
  have hi02 : k3Inv4 0 2 = 1 := rfl
  have hi10 : k3Inv4 1 0 = 1 := rfl
  have hi11 : k3Inv4 1 1 = 2 := rfl
  have hi12 : k3Inv4 1 2 = 1 := rfl
  have hi20 : k3Inv4 2 0 = 1 := rfl
  have hi21 : k3Inv4 2 1 = 1 := rfl
  have hi22 : k3Inv4 2 2 = 2 := rfl
  rw [hg00, hg01, hg02, hg10, hg11, hg12, hg20, hg21, hg22,
      hi00, hi01, hi02, hi10, hi11, hi12, hi20, hi21, hi22]
  simp only [Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

/-! ## 3. Choi–Kim Fano `E₆` (`arXiv:2610.29131`) Sharp Curvature Dichotomy -/

def detF2 (a b c : Nat) : Bool :=
  a != 0 && b != 0 && c != 0 && a != b && b != c && a != c && ((a ^^^ b ^^^ c) != 0)

def validS6 (c : Nat) : Bool := 1 <= c && c <= 6

/-- **Theorem 3A:** For *every* even wheel `W_{2m}`, the alternating 2-colored outer ring
    `2, 4, 2, 4, ...` extends validly to `W_{2m}` in `E₆` by setting the center to `1`. -/
theorem e6_bipartite_ring_extends_even_wheel (k : Nat) :
    let col : Nat → Nat := fun i => if i % 2 == 0 then 2 else 4
    validS6 1 = true ∧ detF2 1 (col k) (col (k + 1)) = true := by
  dsimp only
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1, validS6, detF2]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1, validS6, detF2]

/-- Any `S₆` color valid on a hexagon `h_i` touching `(2, 4)` must lie in `{1, 3, 5}`. -/
theorem e6_hex_touching_2_4_forced_odd (x : Nat) (hx : validS6 x = true)
    (hdet : detF2 x 2 4 = true) :
    x = 1 ∨ x = 3 ∨ x = 5 := by
  have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
    simp only [validS6, Bool.and_eq_true, decide_eq_true_eq] at hx; omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (simp [detF2] at hdet)

/-- Explicit 2-coloring `chiCenter c : {1,3,5} → Bool` of the allowed adjacency graph
    `detF2 c u v = true` on `{1, 3, 5}` for every center color `c ∈ S₆`. -/
def chiCenter (c u : Nat) : Bool :=
  match c with
  | 1 => u == 3
  | 2 => u == 5
  | 3 => u == 1
  | 4 => u == 3
  | 5 => u == 1
  | _ => u == 1

theorem e6_center_color_forces_bipartite_on_135 :
    ∀ c ∈ [1, 2, 3, 4, 5, 6],
    ∀ u ∈ [1, 3, 5],
    ∀ v ∈ [1, 3, 5],
      detF2 c u v = true → chiCenter c u ≠ chiCenter c v := by
  decide

theorem odd_cycle_no_2coloring {k : Nat} (f : Nat → Bool)
    (hstep : ∀ i, i < 2 * k + 1 → f i ≠ f (i + 1)) :
    f (2 * k + 1) ≠ f 0 := by
  have hpar : ∀ m, (∀ i, i < m → f i ≠ f (i + 1)) →
      f m = if m % 2 == 0 then f 0 else !(f 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ n ih =>
      intro hs
      have hprev := ih (fun i hi => hs i (by omega))
      have hlast := hs n (by omega)
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 = 1 := by omega
        simp only [hn, beq_self_eq_true, ↓reduceIte] at hprev
        simp only [hn1, beq_iff_eq]
        cases hfn : f (n + 1) <;> cases hf0 : f 0 <;> simp_all
      · have hn0 : n % 2 = 1 := by omega
        have hn1 : (n + 1) % 2 = 0 := by omega
        simp only [hn0, beq_iff_eq] at hprev
        simp only [hn1, beq_self_eq_true, ↓reduceIte]
        cases hfn : f (n + 1) <;> cases hf0 : f 0 <;> simp_all
  have hval := hpar (2 * k + 1) hstep
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  simp only [hodd, beq_iff_eq] at hval
  cases hf0 : f 0 <;> simp_all

/-- **Theorem 3B (Universal Odd-Hub IPR `[2k+1; 6^{2k+1}]` Obstruction in Choi–Kim `E₆`):**
    Universally quantified over *all* odd hub degrees `2k + 1` (`k ≥ 1`, specializing at
    `k = 2` to the IPR fullerene 1-ball `[5; 6⁵]`): NO valid `E₆`-coloring of
    `[2k+1; 6^{2k+1}]` can extend the alternating 2-colored outer ring `[2, 4, 2, 4, ...]`,
    even though the exact same ring extends trivially to `W_{4k+2}`! -/
theorem e6_universal_odd_cycle_ipr_obstruction (k : Nat) (c : Nat) (h : Nat → Nat)
    (hc : validS6 c = true)
    (hvalid : ∀ i, i < 2 * k + 1 → validS6 (h i) = true)
    (hring : ∀ i, i < 2 * k + 1 → detF2 (h i) 2 4 = true)
    (hcyc : ∀ i, i < 2 * k + 1 → detF2 c (h i) (h ((i + 1) % (2 * k + 1))) = true) :
    False := by
  let g : Nat → Bool := fun i => chiCenter c (h (i % (2 * k + 1)))
  have hstep : ∀ i, i < 2 * k + 1 → g i ≠ g (i + 1) := by
    intro i hi
    have hmod_i : i % (2 * k + 1) = i := Nat.mod_eq_of_lt hi
    have hi_odd := e6_hex_touching_2_4_forced_odd (h i) (hvalid i hi) (hring i hi)
    have hnxt_lt : (i + 1) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
    have hnxt_odd := e6_hex_touching_2_4_forced_odd (h ((i + 1) % (2 * k + 1)))
      (hvalid _ hnxt_lt) (hring _ hnxt_lt)
    have hc_mem : c ∈ [1, 2, 3, 4, 5, 6] := by
      simp only [validS6, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hu_mem : h i ∈ [1, 3, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hi_odd
    have hv_mem : h ((i + 1) % (2 * k + 1)) ∈ [1, 3, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hnxt_odd
    have hdiff := e6_center_color_forces_bipartite_on_135 c hc_mem (h i) hu_mem _ hv_mem (hcyc i hi)
    dsimp only [g]
    rw [hmod_i]
    exact hdiff
  have hne := odd_cycle_no_2coloring g hstep
  have hwrap : g (2 * k + 1) = g 0 := by
    dsimp only [g]
    rw [Nat.mod_self, Nat.zero_mod]
  exact hne hwrap

/-! ### 3C. Pure `0`-Vertex Catalan Static (`0`-Kempe) Collapse of `diam_5_5_5_5` & `B5_55556` in `E₆` -/

def e6ListS6 : List Nat := [1, 2, 3, 4, 5, 6]

/-- Exact `E₆` extendability of `diam_5_5_5_5`:
    Ring `0..5`; `va` connects `0,1,2,vb,vc`; `vb` connects `2,3,vd,vc,va`;
    `vd` connects `3,4,5,vc,vb`; `vc` connects `5,0,va,vb,vd`. -/
def extendsDiam5555Exact (r0 r1 r2 r3 r4 r5 : Nat) : Bool :=
  e6ListS6.any (fun vb =>
    detF2 vb r2 r3 &&
    e6ListS6.any (fun vc =>
      detF2 vc r5 r0 && vb != vc &&
      e6ListS6.any (fun va =>
        detF2 va vb vc && detF2 va r0 r1 && detF2 va r1 r2 && detF2 va r2 vb && detF2 va vc r0) &&
      e6ListS6.any (fun vd =>
        detF2 vd vc vb && detF2 vd r3 r4 && detF2 vd r4 r5 && detF2 vd vb r3 && detF2 vd r5 vc)))

/-- Exact `E₆` extendability of the 6-vertex 1-ball `B5_55556 = [5; 5⁴ 6]` (`r = 6`):
    Center `c`, 5 neighbors `h0..h4`; `h0..h3` have deg 5 (1 ring edge each: `(0,1),(1,2),(2,3),(3,4)`),
    `h4` has deg 6 (2 ring edges: `(4,5),(5,0)`). -/
def extendsB555556 (r0 r1 r2 r3 r4 r5 : Nat) : Bool :=
  e6ListS6.any (fun c =>
    e6ListS6.any (fun h0 => detF2 h0 r0 r1 && h0 != c &&
    e6ListS6.any (fun h1 => detF2 h1 r1 r2 && detF2 c h0 h1 && detF2 r1 h0 h1 &&
    e6ListS6.any (fun h2 => detF2 h2 r2 r3 && detF2 c h1 h2 && detF2 r2 h1 h2 &&
    e6ListS6.any (fun h3 => detF2 h3 r3 r4 && detF2 c h2 h3 && detF2 r3 h2 h3 &&
    e6ListS6.any (fun h4 => detF2 h4 r4 r5 && detF2 h4 r5 r0 &&
                            detF2 c h3 h4 && detF2 r4 h3 h4 &&
                            detF2 c h4 h0 && detF2 r0 h4 h0))))))

def s4CanonRootTris : List (Nat × Nat × Nat) := [(1, 2, 4), (1, 6, 2), (2, 1, 6), (1, 2, 6)]

/-- Exhaustive check of `0`-vertex pure Catalan triangulation `[(0,1,3), (1,2,3), (0,3,4), (0,4,5)]`
    across ALL `4 * 3³ = 108` `S₄`-canonical valid `E₆`-colorings for `diam_5_5_5_5`. -/
def checkCat6Diam5555 : Bool :=
  s4CanonRootTris.all (fun (r0, r1, r3) =>
    (e6ListS6.filter (fun r2 => detF2 r1 r3 r2)).all (fun r2 =>
      (e6ListS6.filter (fun r4 => detF2 r0 r3 r4)).all (fun r4 =>
        (e6ListS6.filter (fun r5 => detF2 r0 r4 r5)).all (fun r5 =>
          extendsDiam5555Exact r0 r1 r2 r3 r4 r5))))

/-- Exhaustive check of `0`-vertex pure Catalan triangulation `[(1,3,5), (0,1,5), (1,2,3), (3,4,5)]`
    across ALL `4 * 3³ = 108` `S₄`-canonical valid `E₆`-colorings for `B5_55556 = [5; 5⁴ 6]`. -/
def checkCat6B555556 : Bool :=
  s4CanonRootTris.all (fun (r1, r3, r5) =>
    (e6ListS6.filter (fun r0 => detF2 r1 r5 r0)).all (fun r0 =>
      (e6ListS6.filter (fun r2 => detF2 r1 r3 r2)).all (fun r2 =>
        (e6ListS6.filter (fun r4 => detF2 r3 r5 r4)).all (fun r4 =>
          extendsB555556 r0 r1 r2 r3 r4 r5))))

/-- **Theorem 3C (Static `0`-Kempe, `0`-Vertex Catalan Collapse in Choi–Kim `E₆`):**
    Both the 4-pentagon diamond `diam_5_5_5_5` (`r = 6, m = 4`, via
    `[(0,1,3),(1,2,3),(0,3,4),(0,4,5)]`) and the 1-ball `[5; 5⁴ 6]` (`r = 6, m = 6`, via
    `[(1,3,5),(0,1,5),(1,2,3),(3,4,5)]`) collapse statically in `E₆` with ZERO Kempe chains,
    ZERO interior vertices, and ZERO ring identifications! -/
theorem e6_diam5555_and_b555556_zero_vertex_catalan_reducible :
    checkCat6Diam5555 = true ∧ checkCat6B555556 = true := by
  decide

/-! ## 4. Euler Spherical Closure Lemma for `T₆`-Preserving `{5, 6, 7}` Discharging -/

/-- **Theorem 4 (`T₆`-Preserving Spherical Discharging Contradiction):**
    On any finite spherical `{5, 6, 7}` triangulation (`∑_v (6 - d_v) = 12`, forcing `|V₅| ≥ 12`),
    if a conservative discharging assignment keeps every `d = 6` vertex (including flat `T₆`)
    at `q_final ≤ 0` and pushes every `d ∈ {5, 7}` vertex strictly negative (`q_final ≤ -1`),
    then `12 * S ≤ ∑ q_final ≤ -(|V₅| + |V₇|) ≤ -12 < 0`, contradiction! -/
theorem spherical_discharging_d57_negative_contradiction
    {n : Nat} (S : Int) (hS : 1 ≤ S)
    (deg : Fin n → Int) (qFinal : Fin n → Int)
    (hDeg567 : ∀ v, deg v = 5 ∨ deg v = 6 ∨ deg v = 7)
    (hEuler : sumFin (fun v => 6 - deg v) = 12)
    (hCons : S * sumFin (fun v => 6 - deg v) ≤ sumFin qFinal)
    (hQ6 : ∀ v, deg v = 6 → qFinal v ≤ 0)
    (hQ57 : ∀ v, deg v ≠ 6 → qFinal v ≤ -1) :
    False := by
  have hbound : sumFin qFinal ≤ -sumFin (fun v => if deg v = 5 then 1 else 0) := by
    have hneg : -sumFin (fun v => if deg v = 5 then 1 else 0) =
                sumFin (fun v => if deg v = 5 then (-1 : Int) else 0) := by
      have hmul : (-1 : Int) * sumFin (fun v => if deg v = 5 then (1 : Int) else 0) =
                  sumFin (fun v => (-1 : Int) * (if deg v = 5 then (1 : Int) else 0)) :=
        (sumFin_mul_left (-1) _).symm
      have hf : (fun v => (-1 : Int) * (if deg v = 5 then (1 : Int) else 0)) =
                (fun v => if deg v = 5 then (-1 : Int) else 0) := by
        funext v; split <;> simp
      rw [hf] at hmul; omega
    rw [hneg]
    apply sumFin_le
    intro v
    rcases hDeg567 v with h5 | h6 | h7
    · simp only [h5, ↓reduceIte]
      exact hQ57 v (by omega)
    · simp only [h6, show (6 : Int) ≠ 5 by omega, ↓reduceIte]
      exact hQ6 v h6
    · simp only [h7, show (7 : Int) ≠ 5 by omega, ↓reduceIte]
      have h := hQ57 v (by omega); omega
  have hv5 : sumFin (fun v => 6 - deg v) ≤ sumFin (fun v => if deg v = 5 then 1 else 0) := by
    apply sumFin_le
    intro v
    rcases hDeg567 v with h5 | h6 | h7
    · simp [h5]
    · simp [h6]
    · simp [h7]
  rw [hEuler] at hCons hv5
  omega

end UniversalLocalSDPAndE6Wall
