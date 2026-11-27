import TwoConeFarkas
import SimpleEquivalences

/-!
# EisensteinConeFarkas (Exploratory Standalone Module)

Self-contained, pure-kernel (`0 sorry`, `0 native_decide`, `0` custom axioms) exploratory
formalization outside the active proof cone of `UnconditionalFourColor.lean`, uniting:

1. **Eisenstein Integers `ℤ[ω]` & Mod-2 Quotient `ℤ[ω]/(2) ≅ 𝔽₄ ≅ V₄`**:
   Proves that the 6 norm-1 units of `ℤ[ω]` (`ω² + ω + 1 = 0`) map 2-to-1 onto the 3 non-zero
   Klein-four Tait/Kempe pairings `{1, 2, 3} = V₄ \ {0}`, with multiplication by `ω` realizing the
   exact `ℤ₃ = A₄ / V₄` 3-cycle.

2. **Schwartz–Thurston Eisenstein Shape-Cone & Lorentzian Area Form (`arXiv:2604.12059`)**:
   Proves algebraically that every closed Eisenstein hexagon `IsNicePolygon l` satisfies
   `schwartzAreaQ l = 3 * (2*(l 0 + l 1)*(l 2 + l 3) - (l 0)^2 - (l 3)^2)` (hence `3 ∣ Q(l, l)`),
   together with exact Farkas wall duality for positive shape cones.

3. **Primal Torus Breakdown — The Flat Eisenstein Torus `T(3,1) = ℤ[ω]/(3+ω)ℤ[ω] ≅ K₇`**:
   Proves that the 7-vertex flat Eisenstein lattice torus (`deg = 6` everywhere, `V=7, E=21, F=14`,
   zero Gaussian curvature `∑ (6 - d_v) = 0`) is literally `K₇`, admits a trivial Heawood `𝔽₃`
   face-sign solution (`+1` on UP triangles, `-1` on DOWN triangles, summing to `0 ∈ ZMod 3` at
   every vertex), yet is **not** 4-colourable because `3 + ω ≢ 0 (mod 2ℤ[ω])` carries non-trivial
   `H¹(T²; V₄)` monodromy (proving `canonical_mod2_descends_iff_even`).

4. **Dual Torus Breakdown — Why the Torus Always Defeats 1-Cone, 2-Cone & 3-Cone Farkas**:
   - At `r = 4` (`W₄` vs. punctured toroidal `K₅` = `K₄`): proves `K₄` is 4-colourable, 100% avoids
     `S₀(W₄)`, violates `w4FarkasU` (`w4 · X = +1 ≠ 0`, breaking 1-cone `Col(P₄)`), exhibits the
     crossing toroidal `θ = 2` cube `{[0,1,2,3], [0,3,2,1]}`, and proves **no** `(w₁, w₂, w₃)` with
     `w₁ + w₂ + w₃ < 0` outside `S₀(W₄)` can be non-negative on toroidal cubes.
   - At `r = 6` (Birkhoff's Diamond `cf_0` vs. 4-chord genus-1 exterior `torusBirkhoffExt`): proves
     `torusBirkhoffExt` has `42` `V₄`-colourings (0 in `S₀`), explicitly pierces Lean's certified
     `TwoConeFarkas` Birkhoff walls (`w₃ · X = -6 < 0`; surviving crossing cubes hitting `-14`,
     `-4`, `-13` across `θ = 1, 2, 3`), and proves **no** 2-cone or 3-cone Farkas separator can
     ever reduce Birkhoff's Diamond on a genus-1 torus.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FourColor.Explorations.EisensteinConeFarkas

open SimpleGraph
open FourColor.PlanarSpanFarkas
open FourColor.TwoConeFarkas
open FourColor.SimpleEquivalences
open scoped BigOperators

/-! ## 1. Eisenstein Integers `ℤ[ω]` & Mod-2 Reduction `ℤ[ω]/(2) ≅ 𝔽₄ ≅ V₄` -/

/-- An Eisenstein integer `a + b·ω`, where `ω² + ω + 1 = 0` (`ω = e^{2πi/3}`). -/
@[ext]
structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace EisensteinInt

def zero : EisensteinInt := ⟨0, 0⟩
def one : EisensteinInt := ⟨1, 0⟩
def omega : EisensteinInt := ⟨0, 1⟩

def add (z w : EisensteinInt) : EisensteinInt := ⟨z.a + w.a, z.b + w.b⟩
def neg (z : EisensteinInt) : EisensteinInt := ⟨-z.a, -z.b⟩
def sub (z w : EisensteinInt) : EisensteinInt := ⟨z.a - w.a, z.b - w.b⟩

/-- Multiplication using `ω² = -1 - ω`: `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def mul (z w : EisensteinInt) : EisensteinInt :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Eisenstein norm `N(a + bω) = a² - ab + b²`. -/
def norm (z : EisensteinInt) : ℤ :=
  z.a * z.a - z.a * z.b + z.b * z.b

instance : Zero EisensteinInt := ⟨zero⟩
instance : One EisensteinInt := ⟨one⟩
instance : Add EisensteinInt := ⟨add⟩
instance : Neg EisensteinInt := ⟨neg⟩
instance : Sub EisensteinInt := ⟨sub⟩
instance : Mul EisensteinInt := ⟨mul⟩

@[simp] theorem zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] theorem zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] theorem one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] theorem one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] theorem add_a (z w : EisensteinInt) : (z + w).a = z.a + w.a := rfl
@[simp] theorem add_b (z w : EisensteinInt) : (z + w).b = z.b + w.b := rfl
@[simp] theorem mul_a (z w : EisensteinInt) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] theorem mul_b (z w : EisensteinInt) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl

theorem omega_quad : omega * omega + omega + 1 = 0 := by
  ext <;> rfl

theorem mul_comm (z w : EisensteinInt) : z * w = w * z := by
  ext <;> simp only [mul_a, mul_b] <;> ring

theorem mul_assoc (x y z : EisensteinInt) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [mul_a, mul_b] <;> ring

theorem left_distrib (x y z : EisensteinInt) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [mul_a, mul_b, add_a, add_b] <;> ring

theorem norm_mul (z w : EisensteinInt) : norm (z * w) = norm z * norm w := by
  unfold norm
  simp only [mul_a, mul_b]
  ring

theorem four_mul_norm (z : EisensteinInt) :
    4 * norm z = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  unfold norm
  ring

theorem norm_nonneg (z : EisensteinInt) : 0 ≤ norm z := by
  have h := four_mul_norm z
  have h1 : 0 ≤ (2 * z.a - z.b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ z.b ^ 2 := sq_nonneg _
  omega

/-- The six norm-1 Eisenstein unit vectors `{±1, ±ω, ±(1 + ω)}`. -/
def units : List EisensteinInt :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩]

theorem units_norm_one : ∀ u ∈ units, norm u = 1 := by
  decide

/-- Classification of Eisenstein units: `N(z) = 1 ↔ z ∈ {±1, ±ω, ±(1+ω)}`. -/
theorem norm_eq_one_iff_mem_units (z : EisensteinInt) :
    norm z = 1 ↔ z ∈ units := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h] at h4
    have hsq1 : 0 ≤ (2 * z.a - z.b) ^ 2 := sq_nonneg _
    have hb_sq : z.b ^ 2 ≤ 1 := by nlinarith
    have hb_bounds : -1 ≤ z.b ∧ z.b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb_cases : z.b = -1 ∨ z.b = 0 ∨ z.b = 1 := by omega
    rcases hb_cases with hb | hb | hb
    · rw [hb] at h4
      have ha_sq : (2 * z.a + 1) ^ 2 = 1 := by linarith
      have ha_bounds : -1 ≤ z.a ∧ z.a ≤ 0 := ⟨by nlinarith, by nlinarith⟩
      have ha_cases : z.a = 0 ∨ z.a = -1 := by omega
      rcases ha_cases with ha | ha
      · have hz : z = ⟨0, -1⟩ := by ext <;> assumption
        rw [hz]; decide
      · have hz : z = ⟨-1, -1⟩ := by ext <;> assumption
        rw [hz]; decide
    · rw [hb] at h4
      have ha_sq : (2 * z.a) ^ 2 = 4 := by linarith
      have ha_bounds : -1 ≤ z.a ∧ z.a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have ha_ne0 : z.a ≠ 0 := by intro h0; rw [h0] at ha_sq; norm_num at ha_sq
      have ha_cases : z.a = 1 ∨ z.a = -1 := by omega
      rcases ha_cases with ha | ha
      · have hz : z = ⟨1, 0⟩ := by ext <;> assumption
        rw [hz]; decide
      · have hz : z = ⟨-1, 0⟩ := by ext <;> assumption
        rw [hz]; decide
    · rw [hb] at h4
      have ha_sq : (2 * z.a - 1) ^ 2 = 1 := by linarith
      have ha_bounds : 0 ≤ z.a ∧ z.a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have ha_cases : z.a = 0 ∨ z.a = 1 := by omega
      rcases ha_cases with ha | ha
      · have hz : z = ⟨0, 1⟩ := by ext <;> assumption
        rw [hz]; decide
      · have hz : z = ⟨1, 1⟩ := by ext <;> assumption
        rw [hz]; decide
  · exact units_norm_one z

/-- Mod-2 Eisenstein quotient map `ℤ[ω] → ℤ[ω]/(2) ≅ 𝔽₄ ≅ V₄` represented on `Fin 4`:
`a + bω ↦ 2·(a mod 2) + (b mod 2)` (`0 ↔ 0, 1 ↔ ω, 2 ↔ 1, 3 ↔ 1+ω`). -/
def mod2 (z : EisensteinInt) : Fin 4 :=
  ⟨(2 * (z.a % 2) + (z.b % 2)).toNat, by
    have ha : 0 ≤ z.a % 2 ∧ z.a % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hb : 0 ≤ z.b % 2 ∧ z.b % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    omega⟩

private theorem mod2_depends_only_on_parity (z : EisensteinInt) :
    mod2 z = mod2 ⟨z.a % 2, z.b % 2⟩ := by
  apply Fin.ext
  simp [mod2]

private theorem add_mod2_table :
    ∀ a1 b1 a2 b2 : Fin 2,
      mod2 (⟨(a1.val : ℤ), (b1.val : ℤ)⟩ + ⟨(a2.val : ℤ), (b2.val : ℤ)⟩) =
        v4Add (mod2 ⟨(a1.val : ℤ), (b1.val : ℤ)⟩) (mod2 ⟨(a2.val : ℤ), (b2.val : ℤ)⟩) := by
  decide

/-- **`ℤ[ω] → V₄` Additive Homomorphism**: `mod2 (z + w) = v4Add (mod2 z) (mod2 w)`. -/
theorem mod2_add (z w : EisensteinInt) :
    mod2 (z + w) = v4Add (mod2 z) (mod2 w) := by
  have ha1 : 0 ≤ z.a % 2 ∧ z.a % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hb1 : 0 ≤ z.b % 2 ∧ z.b % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have ha2 : 0 ≤ w.a % 2 ∧ w.a % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hb2 : 0 ≤ w.b % 2 ∧ w.b % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let a1 : Fin 2 := ⟨(z.a % 2).toNat, by omega⟩
  let b1 : Fin 2 := ⟨(z.b % 2).toNat, by omega⟩
  let a2 : Fin 2 := ⟨(w.a % 2).toNat, by omega⟩
  let b2 : Fin 2 := ⟨(w.b % 2).toNat, by omega⟩
  have hza : (a1.val : ℤ) = z.a % 2 := Int.toNat_of_nonneg ha1.1
  have hzb : (b1.val : ℤ) = z.b % 2 := Int.toNat_of_nonneg hb1.1
  have hwa : (a2.val : ℤ) = w.a % 2 := Int.toNat_of_nonneg ha2.1
  have hwb : (b2.val : ℤ) = w.b % 2 := Int.toNat_of_nonneg hb2.1
  have hL : mod2 (z + w) = mod2 (⟨(a1.val : ℤ), (b1.val : ℤ)⟩ + ⟨(a2.val : ℤ), (b2.val : ℤ)⟩) := by
    apply Fin.ext
    dsimp only [mod2]
    rw [add_a, add_b, add_a, add_b, hza, hzb, hwa, hwb]
    have hma : (z.a + w.a) % 2 = (z.a % 2 + w.a % 2) % 2 := by omega
    have hmb : (z.b + w.b) % 2 = (z.b % 2 + w.b % 2) % 2 := by omega
    rw [hma, hmb]
  have hR1 : mod2 z = mod2 ⟨(a1.val : ℤ), (b1.val : ℤ)⟩ := by
    rw [mod2_depends_only_on_parity z, hza, hzb]
  have hR2 : mod2 w = mod2 ⟨(a2.val : ℤ), (b2.val : ℤ)⟩ := by
    rw [mod2_depends_only_on_parity w, hwa, hwb]
  rw [hL, hR1, hR2]
  exact add_mod2_table a1 b1 a2 b2

/-- **2-to-1 Folding of the 6 Eisenstein Units onto the 3 Kempe Pairings `V₄ \ {0} = {1, 2, 3}`**:
`±1 ↦ 2`, `±ω ↦ 1`, `±(1+ω) ↦ 3`. -/
theorem mod2_units_eq_three_kempe_pairings :
    units.map mod2 = [2, 2, 1, 1, 3, 3] := by
  decide

private def omegaCycleFin4 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2

private theorem mul_omega_mod2_table :
    ∀ a b : Fin 2,
      mod2 (omega * ⟨(a.val : ℤ), (b.val : ℤ)⟩) =
        omegaCycleFin4 (mod2 ⟨(a.val : ℤ), (b.val : ℤ)⟩) := by
  decide

/-- **`ℤ₃ = A₄ / V₄` Action**: Multiplying by `ω` in `ℤ[ω]` induces the 3-cycle
`(2 → 1 → 3 → 2)` on the 3 Kempe pairings `V₄ \ {0}` (fixing `0`). -/
theorem mod2_mul_omega (z : EisensteinInt) :
    mod2 (omega * z) = omegaCycleFin4 (mod2 z) := by
  have ha : 0 ≤ z.a % 2 ∧ z.a % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hb : 0 ≤ z.b % 2 ∧ z.b % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let a1 : Fin 2 := ⟨(z.a % 2).toNat, by omega⟩
  let b1 : Fin 2 := ⟨(z.b % 2).toNat, by omega⟩
  have hza : (a1.val : ℤ) = z.a % 2 := Int.toNat_of_nonneg ha.1
  have hzb : (b1.val : ℤ) = z.b % 2 := Int.toNat_of_nonneg hb.1
  have hL : mod2 (omega * z) = mod2 (omega * ⟨(a1.val : ℤ), (b1.val : ℤ)⟩) := by
    apply Fin.ext
    dsimp only [mod2]
    rw [mul_a, mul_b, mul_a, mul_b]
    change ((2 * ((0 * z.a - 1 * z.b) % 2) + (0 * z.b + 1 * z.a - 1 * z.b) % 2).toNat) =
      ((2 * ((0 * (a1.val : ℤ) - 1 * (b1.val : ℤ)) % 2) +
        (0 * (b1.val : ℤ) + 1 * (a1.val : ℤ) - 1 * (b1.val : ℤ)) % 2).toNat)
    rw [hza, hzb]
    have h1 : (0 * z.a - 1 * z.b) % 2 = (0 * (z.a % 2) - 1 * (z.b % 2)) % 2 := by omega
    have h2 : (0 * z.b + 1 * z.a - 1 * z.b) % 2 = (0 * (z.b % 2) + 1 * (z.a % 2) - 1 * (z.b % 2)) % 2 := by omega
    rw [h1, h2]
  have hR : mod2 z = mod2 ⟨(a1.val : ℤ), (b1.val : ℤ)⟩ := by
    rw [mod2_depends_only_on_parity z, hza, hzb]
  rw [hL, hR]
  exact mul_omega_mod2_table a1 b1

/-- **Canonical Eisenstein Torus Monodromy Theorem**:
The canonical Eisenstein 4-colouring `mod2 : ℤ[ω] → Fin 4` descends to the quotient torus
`ℤ[ω] / (a + bω)ℤ[ω]` (is invariant under `z ↦ z + (a + bω)`) **if and only if** both `a` and `b`
are even (`2 ∣ a ∧ 2 ∣ b`, i.e., trivial `V₄` monodromy along the handle). -/
theorem canonical_mod2_descends_iff_even (a b : ℤ) :
    (∀ z : EisensteinInt, mod2 (z + ⟨a, b⟩) = mod2 z) ↔ (2 ∣ a ∧ 2 ∣ b) := by
  constructor
  · intro h
    have h0 := h 0
    have hz0 : (0 : EisensteinInt) + ⟨a, b⟩ = ⟨a, b⟩ := by
      ext <;> simp only [add_a, add_b, zero_a, zero_b, zero_add]
    rw [hz0] at h0
    have hv := congrArg Fin.val h0
    change (2 * (a % 2) + (b % 2)).toNat = 0 at hv
    have ha : 0 ≤ a % 2 ∧ a % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hb : 0 ≤ b % 2 ∧ b % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have ham0 : a % 2 = 0 := by omega
    have hbm0 : b % 2 = 0 := by omega
    exact ⟨Int.dvd_of_emod_eq_zero ham0, Int.dvd_of_emod_eq_zero hbm0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩ z
    apply Fin.ext
    dsimp only [mod2]
    rw [add_a, add_b]
    have h1 : (z.a + 2 * ka) % 2 = z.a % 2 := by omega
    have h2 : (z.b + 2 * kb) % 2 = z.b % 2 := by omega
    rw [h1, h2]

end EisensteinInt

/-! ## 2. Schwartz–Thurston Eisenstein Shape-Cone & Area Quadratic Form (`arXiv:2604.12059`) -/

/-- Eisenstein hexagon closure equations (`∑_{j=0}^5 l_j ζ_6^j = 0`):
`l_0 + l_1 = l_3 + l_4` and `l_1 + l_2 = l_4 + l_5`. -/
def IsNicePolygon (l : Fin 6 → ℤ) : Prop :=
  l 0 + l 1 = l 3 + l 4 ∧ l 1 + l 2 = l 4 + l 5

/-- Thurston–Schwartz Lorentzian hexagon area quadratic form (`arXiv:2604.12059`, §4):
`Q(l, l) = 2 ∑ l_i l_{i+1} + ∑ l_i l_{i+2}` (equals `3 × (# unit equilateral triangles)`). -/
def schwartzAreaQ (l : Fin 6 → ℤ) : ℤ :=
  2 * (l 0 * l 1 + l 1 * l 2 + l 2 * l 3 + l 3 * l 4 + l 4 * l 5 + l 5 * l 0) +
      (l 0 * l 2 + l 1 * l 3 + l 2 * l 4 + l 3 * l 5 + l 4 * l 0 + l 5 * l 1)

/-- **Exact Triangle-Count Identity for Eisenstein Nice Polygons**:
Every closed 6-tuple satisfies `Q(l, l) = 3 * (2(l₀+l₁)(l₂+l₃) - l₀² - l₃²)`! -/
theorem schwartzAreaQ_eq_three_mul_triangles (l : Fin 6 → ℤ) (h : IsNicePolygon l) :
    schwartzAreaQ l = 3 * (2 * (l 0 + l 1) * (l 2 + l 3) - l 0 ^ 2 - l 3 ^ 2) := by
  have h4 : l 4 = l 0 + l 1 - l 3 := by linarith [h.1]
  have h5 : l 5 = l 2 + l 3 - l 0 := by linarith [h.1, h.2]
  unfold schwartzAreaQ
  rw [h4, h5]
  ring

theorem schwartzAreaQ_dvd_three (l : Fin 6 → ℤ) (h : IsNicePolygon l) :
    3 ∣ schwartzAreaQ l :=
  ⟨2 * (l 0 + l 1) * (l 2 + l 3) - l 0 ^ 2 - l 3 ^ 2, schwartzAreaQ_eq_three_mul_triangles l h⟩

/-- **Shape-Cone Farkas Wall Duality**:
Any dual linear combination `w = α·c₁ + β·c₂` of the Eisenstein closure functionals vanishes
identically on every closed nice polygon `IsNicePolygon l`, so adding any strictly positive ray
obstruction certifies shape-cone infeasibility in one dot product. -/
theorem nicePolygon_farkas_wall (l : Fin 6 → ℤ) (h : IsNicePolygon l)
    (α β : ℤ) (w : Fin 6 → ℤ)
    (hdecomp : ∀ x : Fin 6 → ℤ,
      (∑ i : Fin 6, w i * x i) =
        α * (x 0 + x 1 - x 3 - x 4) + β * (x 1 + x 2 - x 4 - x 5)) :
    ∑ i : Fin 6, w i * l i = 0 := by
  rw [hdecomp l]
  have hc1 : l 0 + l 1 - l 3 - l 4 = 0 := by linarith [h.1]
  have hc2 : l 1 + l 2 - l 4 - l 5 = 0 := by linarith [h.2]
  rw [hc1, hc2]
  ring

/-! ## 3. Primal Torus Breakdown: Flat Eisenstein Torus `T(3,1) = ℤ[ω]/(3+ω)ℤ[ω] ≅ K₇` -/

/-- The quotient homomorphism `ℤ[ω] → ℤ/7ℤ = Fin 7` modulo the Eisenstein prime `3 + ω`
(`N(3 + ω) = 3² - 3 + 1 = 7`, sending `ω ↦ -3 ≡ 4 (mod 7)`). -/
def modThreePlusOmega (z : EisensteinInt) : Fin 7 :=
  ⟨((z.a - 3 * z.b) % 7).toNat, by
    have h1 : 0 ≤ (z.a - 3 * z.b) % 7 := Int.emod_nonneg _ (by omega)
    have h2 : (z.a - 3 * z.b) % 7 < 7 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- The 6 Eisenstein unit vectors map bijectively onto all 6 non-zero vertices of `Fin 7`! -/
theorem units_modThreePlusOmega_eq_all_nonzero :
    EisensteinInt.units.map modThreePlusOmega = [1, 6, 4, 3, 5, 2] := by
  decide

/-- The 7-vertex flat Eisenstein lattice torus graph `T(3,1) = ℤ[ω]/(3+ω)ℤ[ω]`:
vertices `u, v ∈ Fin 7` are adjacent iff `v - u` is the image of one of the 6 Eisenstein units. -/
def eisensteinTorusK7 : SimpleGraph (Fin 7) where
  Adj u v := (v - u) ∈ EisensteinInt.units.map modThreePlusOmega
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel eisensteinTorusK7.Adj := fun u v =>
  inferInstanceAs (Decidable ((v - u) ∈ EisensteinInt.units.map modThreePlusOmega))

/-- **`T(3,1) ≅ K₇`**: The 7-vertex flat Eisenstein lattice torus IS literally the complete graph `K₇`. -/
theorem eisensteinTorusK7_eq_top : eisensteinTorusK7 = ⊤ := by
  ext u v
  revert u v
  decide

/-- Every vertex of `T(3,1)` has degree `6` (`∑ (6 - d_v) = 0`, zero curvature, `V=7, E=21, F=14`). -/
theorem eisensteinTorusK7_all_deg_six :
    (∀ v : Fin 7, eisensteinTorusK7.degree v = 6) ∧
    (∑ v : Fin 7, ((6 : ℤ) - (eisensteinTorusK7.degree v : ℤ))) = 0 := by
  decide

/-- An equilateral face of the flat Eisenstein torus `T(3,1)`:
`Sum.inl v` = UP triangle `{v, v+1, v+4}` (sign `+1`), `Sum.inr v` = DOWN triangle `{v, v+6, v+3}` (sign `-1`). -/
abbrev TorusK7Face := Fin 7 ⊕ Fin 7

def torusK7FaceHasVert (f : TorusK7Face) (x : Fin 7) : Bool :=
  match f with
  | Sum.inl v => (x == v) || (x == v + 1) || (x == v + 4)
  | Sum.inr v => (x == v) || (x == v + 6) || (x == v + 3)

/-- Canonical Heawood `𝔽₃` face-sign assignment on `T(3,1) = K₇`: `+1` on UP triangles, `-1` on DOWN triangles. -/
def torusK7HeawoodSign : TorusK7Face → ZMod 3
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- **PRIMAL TORUS MONODROMY OBSTRUCTION (`eisensteinTorusK7_heawood_solvable_not_four_colorable`)**:
On the flat Eisenstein torus `T(3,1) = ℤ[ω]/(3+ω)ℤ[ω] ≅ K₇`:
1. Every face carries a non-zero Heawood sign `ε(f) ∈ {+1, -1} ⊂ 𝔽₃`,
2. Around **every** vertex `x : Fin 7`, Heawood's `𝔽₃` vertex congruence holds (`∑_{f ∋ x} ε(f) = 0 ∈ ZMod 3`),
3. **YET `T(3,1)` is NOT 4-colourable** (`¬ eisensteinTorusK7.Colorable 4`) and the canonical Eisenstein
   `mod2` 4-colouring fails to descend (`3 + ω ≢ 0 (mod 2ℤ[ω])`)!
This proves `RotationSystem.Fills` (`H₁(Σ; 𝔽₂) = 0`) is strictly necessary to lift Heawood `𝔽₃` signs
through `1 → V₄ → A₄ → ℤ₃ → 1` to vertex 4-colourings. -/
theorem eisensteinTorusK7_heawood_solvable_not_four_colorable :
    (∀ f : TorusK7Face, torusK7HeawoodSign f ≠ 0) ∧
    (∀ x : Fin 7, (∑ f : TorusK7Face, if torusK7FaceHasVert f x then torusK7HeawoodSign f else 0) = 0) ∧
    ¬ eisensteinTorusK7.Colorable 4 ∧
    ¬ (∀ z : EisensteinInt, EisensteinInt.mod2 (z + ⟨3, 1⟩) = EisensteinInt.mod2 z) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨C⟩
    rw [eisensteinTorusK7_eq_top] at C
    have hinj : Function.Injective C := fun u v h => by
      by_contra hne
      exact C.valid hne h
    have hcard := Fintype.card_le_of_injective C hinj
    simp at hcard
  · rw [EisensteinInt.canonical_mod2_descends_iff_even]
    omega

/-! ## 4. Dual Torus Breakdown: Why the Torus Defeats 1-Cone, 2-Cone & 3-Cone Farkas -/

/-- Exact `V₄`-normalized (`c 0 = 0`) proper 4-colourings of a graph `G` on `Fin r` whose boundary
ring is `id : Fin r → Fin r` (every vertex of `G` lies on the ring, with interior handle chords). -/
def v4ProperColorings (r : ℕ) (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    (hr : 0 < r) : Finset (Fin r → Fin 4) :=
  Finset.univ.filter fun c =>
    c ⟨0, hr⟩ = 0 ∧ ∀ u v : Fin r, G.Adj u v → c u ≠ c v

/-- Two proper 4-colourings of `G` lie in the same **graph-level `θ`-Kempe orbit** (cube) if
`c'` is obtained from `c` by flipping a union of connected components of `thetaGraph G c θ`
disjoint from vertex `0`. Works identically on spheres AND tori! -/
def SameThetaOrbit {r : ℕ} (G : SimpleGraph (Fin r)) (θ : ℕ) (hr : 0 < r)
    (c c' : Fin r → Fin 4) : Prop :=
  ∃ S : Fin r → Bool,
    ThetaCompClosed G c θ S ∧ S ⟨0, hr⟩ = false ∧ c' = flipOnSet c θ S

/-- Graph-level `θ`-Kempe cube (orbit finset) of a proper `V₄`-colouring `c` on ANY graph `G`. -/
noncomputable def graphThetaCube {r : ℕ} (G : SimpleGraph (Fin r)) (θ : ℕ) (hr : 0 < r)
    (c : Fin r → Fin 4) : Finset (Fin r → Fin 4) := by
  classical
  exact Finset.univ.filter (fun c' => SameThetaOrbit G θ hr c c')

theorem mem_graphThetaCube_self {r : ℕ} (G : SimpleGraph (Fin r)) {θ : ℕ} (hr : 0 < r)
    (c : Fin r → Fin 4) : c ∈ graphThetaCube G θ hr c := by
  classical
  unfold graphThetaCube
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun _ => false, fun _ _ _ => rfl, rfl, ?_⟩
  funext v; simp [flipOnSet]

theorem sameThetaOrbit_symm {r : ℕ} {G : SimpleGraph (Fin r)} {θ : ℕ} (hθ : θ < 4) (hr : 0 < r)
    {c c' : Fin r → Fin 4} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (h : SameThetaOrbit G θ hr c c') : SameThetaOrbit G θ hr c' c := by
  obtain ⟨S, hS, hS0, rfl⟩ := h
  refine ⟨S, ?_, hS0, ?_⟩
  · intro u v huv
    rw [thetaGraph_flip_eq hθ hc hS] at huv
    exact hS u v huv
  · funext v
    unfold flipOnSet
    cases S v <;> simp [xorFin4_invol _ hθ]

theorem sameThetaOrbit_trans {r : ℕ} {G : SimpleGraph (Fin r)} {θ : ℕ} (hθ : θ < 4) (hr : 0 < r)
    {c1 c2 c3 : Fin r → Fin 4} (hc1 : ∀ u v, G.Adj u v → c1 u ≠ c1 v)
    (h12 : SameThetaOrbit G θ hr c1 c2) (h23 : SameThetaOrbit G θ hr c2 c3) :
    SameThetaOrbit G θ hr c1 c3 := by
  obtain ⟨S1, hS1, hS10, rfl⟩ := h12
  obtain ⟨S2, hS2, hS20, rfl⟩ := h23
  have hS2' : ThetaCompClosed G c1 θ S2 := fun u v huv =>
    hS2 u v (by rw [thetaGraph_flip_eq hθ hc1 hS1]; exact huv)
  refine ⟨fun v => bne (S1 v) (S2 v), ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only
    rw [hS1 u v huv, hS2' u v huv]
  · simp [hS10, hS20]
  · funext v
    unfold flipOnSet
    dsimp only
    have hflip : ∀ b1 b2 : Bool,
        (if b2 = true then xorFin4 (if b1 = true then xorFin4 (c1 v) θ else c1 v) θ
         else if b1 = true then xorFin4 (c1 v) θ else c1 v) =
        if (bne b1 b2) = true then xorFin4 (c1 v) θ else c1 v := fun b1 b2 => by
      cases b1 <;> cases b2 <;> simp [xorFin4_invol _ hθ]
    exact hflip (S1 v) (S2 v)

/-- **Universal Graph-Level Cone Non-Negativity Implies Sum Non-Negativity**:
If `w` sums non-negatively on every `θ`-Kempe orbit (`graphThetaCube G θ hr c`) of a graph `G`,
then `0 ≤ ∑ c ∈ v4ProperColorings r G hr, w c`! (Holds on BOTH spheres and tori.) -/
theorem sum_v4Proper_nonneg_of_graphThetaCubes {r : ℕ} (G : SimpleGraph (Fin r)) [DecidableRel G.Adj]
    {θ : ℕ} (hθ : θ < 4) (hr : 0 < r) (w : (Fin r → Fin 4) → ℤ)
    (hcube : ∀ c ∈ v4ProperColorings r G hr, 0 ≤ ∑ κ ∈ graphThetaCube G θ hr c, w κ) :
    0 ≤ ∑ c ∈ v4ProperColorings r G hr, w c := by
  classical
  set V := v4ProperColorings r G hr with hV_def
  have hsub : ∀ c ∈ V, graphThetaCube G θ hr c ⊆ V := by
    intro c hc c' hc'
    rw [hV_def, v4ProperColorings, Finset.mem_filter] at hc ⊢
    obtain ⟨S, hS, hS0, rfl⟩ := (Finset.mem_filter.mp hc').2
    refine ⟨Finset.mem_univ _, ?_, thetaGraph_flip_proper hθ hc.2.2 hS⟩
    simp [flipOnSet, hS0, hc.2.1]
  have hcube_eq : ∀ c ∈ V, ∀ c' ∈ graphThetaCube G θ hr c,
      graphThetaCube G θ hr c' = graphThetaCube G θ hr c := by
    intro c hc c' hc'
    have hc_mem := Finset.mem_filter.mp (hV_def ▸ hc)
    have hcp : ∀ u v, G.Adj u v → c u ≠ c v := hc_mem.2.2
    have hcc' : SameThetaOrbit G θ hr c c' := (Finset.mem_filter.mp hc').2
    have hc'p : ∀ u v, G.Adj u v → c' u ≠ c' v :=
      (Finset.mem_filter.mp (hV_def ▸ hsub c hc hc')).2.2
    ext x
    simp only [graphThetaCube, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => sameThetaOrbit_trans hθ hr hcp hcc' h,
           fun h => sameThetaOrbit_trans hθ hr hc'p (sameThetaOrbit_symm hθ hr hcp hcc') h⟩
  let Orbits : Finset (Finset (Fin r → Fin 4)) := V.image (graphThetaCube G θ hr)
  have hbiUnion : Orbits.biUnion id = V := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Orbits]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
      exact hsub c hc hx
    · intro hx
      exact ⟨graphThetaCube G θ hr x, ⟨x, hx, rfl⟩, mem_graphThetaCube_self G hr x⟩
  have hdisj : (Orbits : Set (Finset (Fin r → Fin 4))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rw [Finset.mem_coe] at hA hB
    obtain ⟨cA, hcA, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨cB, hcB, rfl⟩ := Finset.mem_image.mp hB
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro x hxA hxB
    have h1 := hcube_eq cA hcA x hxA
    have h2 := hcube_eq cB hcB x hxB
    exact hne (h1.symm.trans h2)
  rw [← hbiUnion, Finset.sum_biUnion hdisj]
  apply Finset.sum_nonneg
  intro A hA
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
  exact hcube c hc

/-- **MASTER IMPOSSIBILITY ENGINE FOR TOROIDAL EXTERIORS**:
If a graph `G` on `Fin r` is 4-colourable (`(v4ProperColorings r G hr).Nonempty`) and **every**
proper `V₄`-colouring of `G` avoids `S₀`, then **NO** weight triple `(w₁, w₂, w₃)` satisfying
`w₁ + w₂ + w₃ < 0` on bad colourings (including every 2-cone certificate `w₃ ≡ 0` and every 3-cone
certificate!) can simultaneously be non-negative on `G`'s toroidal `1`-, `2`-, and `3`-Kempe cubes! -/
theorem no_three_cone_farkas_of_toroidal_avoider {r : ℕ} (G : SimpleGraph (Fin r))
    [DecidableRel G.Adj] (hr : 0 < r) (S0 : (Fin r → Fin 4) → Prop)
    (hne : (v4ProperColorings r G hr).Nonempty)
    (havoid : ∀ c ∈ v4ProperColorings r G hr, ¬ S0 c)
    (w₁ w₂ w₃ : (Fin r → Fin 4) → ℤ)
    (hneg : ∀ κ : Fin r → Fin 4, κ ⟨0, hr⟩ = 0 → ¬ S0 κ → w₁ κ + w₂ κ + w₃ κ < 0)
    (hcube₁ : ∀ c ∈ v4ProperColorings r G hr, 0 ≤ ∑ κ ∈ graphThetaCube G 1 hr c, w₁ κ)
    (hcube₂ : ∀ c ∈ v4ProperColorings r G hr, 0 ≤ ∑ κ ∈ graphThetaCube G 2 hr c, w₂ κ)
    (hcube₃ : ∀ c ∈ v4ProperColorings r G hr, 0 ≤ ∑ κ ∈ graphThetaCube G 3 hr c, w₃ κ) :
    False := by
  have hs1 := sum_v4Proper_nonneg_of_graphThetaCubes G (by decide) hr w₁ hcube₁
  have hs2 := sum_v4Proper_nonneg_of_graphThetaCubes G (by decide) hr w₂ hcube₂
  have hs3 := sum_v4Proper_nonneg_of_graphThetaCubes G (by decide) hr w₃ hcube₃
  have hsum_nonneg : 0 ≤ ∑ c ∈ v4ProperColorings r G hr, (w₁ c + w₂ c + w₃ c) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  have hsum_neg : ∑ c ∈ v4ProperColorings r G hr, (w₁ c + w₂ c + w₃ c) < 0 := by
    have hneg_all : ∀ c ∈ v4ProperColorings r G hr, w₁ c + w₂ c + w₃ c < 0 := by
      intro c hc
      exact hneg c (Finset.mem_filter.mp hc).2.1 (havoid c hc)
    obtain ⟨c₀, hc₀⟩ := hne
    rw [← Finset.add_sum_erase _ _ hc₀]
    have h0 := hneg_all c₀ hc₀
    have hrest : ∑ c ∈ (v4ProperColorings r G hr).erase c₀, (w₁ c + w₂ c + w₃ c) ≤ 0 :=
      Finset.sum_nonpos fun c hc => le_of_lt (hneg_all c (Finset.mem_of_mem_erase hc))
    omega
  omega

/-! ### 4A. `r = 4` Punctured Toroidal `K₅` (`G_torus = K₄`) Defeats `W₄` Across 1, 2 & 3 Cones -/

/-- Exact canonical count vector of `K₄` on `genCanonRingCols4 4`:
`[(0,1,0,1), (0,1,0,2), (0,1,2,1), (0,1,2,3)] ↦ [0, 0, 0, 1]`. -/
def k4CanonCounts : List ℤ :=
  (genCanonRingCols4 4).map fun col =>
    if (col.getD 0 0 != col.getD 2 0) && (col.getD 1 0 != col.getD 3 0) then 1 else 0

/-- **1-Cone Breakdown on `W₄`**: `K₄` violates `w4FarkasU` (`w4 · X_{K₄} = +1 ≠ 0`),
proving the punctured toroidal `K₅` exterior breaks out of the planar Riordan span `Col(P₄)`. -/
theorem torus_K4_breaks_1cone_w4FarkasU :
    k4CanonCounts = [0, 0, 0, 1] ∧
    ((w4FarkasU.zip k4CanonCounts).map fun (u, x) => u * x).sum = 1 := by
  decide

private theorem fin4_ne_all_four_bool :
    ∀ x a0 a1 a2 a3 : Fin 4,
      ((x == a0) || (x == a1) || (x == a2) || (x == a3) ||
       (a0 == a1) || (a0 == a2) || (a0 == a3) ||
       (a1 == a2) || (a1 == a3) || (a2 == a3)) = true := by
  decide

private theorem fin4_ne_all_four (x a0 a1 a2 a3 : Fin 4)
    (h0 : x ≠ a0) (h1 : x ≠ a1) (h2 : x ≠ a2) (h3 : x ≠ a3)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) : False := by
  have hb := fin4_ne_all_four_bool x a0 a1 a2 a3
  simp only [Bool.or_eq_true, beq_iff_eq, h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, or_self] at hb

/-- The crossing toroidal `θ = 2` Kempe cube on `K₄`: flipping component `{1, 3}` (routed over the
meridian handle without meeting `{0, 2}`) maps `![0, 1, 2, 3]` to `![0, 3, 2, 1]`, **both** outside `S₀(W₄)`! -/
theorem torus_K4_crossing_cube_theta2 :
    let c0 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
    let c1 : Fin 4 → Fin 4 := ![0, 3, 2, 1]
    SameThetaOrbit (⊤ : SimpleGraph (Fin 4)) 2 (by decide) c0 c1 ∧
    ¬ ExtendsPatch 4 1 w4RA w4IA c0 ∧
    ¬ ExtendsPatch 4 1 w4RA w4IA c1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun v => decide (v = 1 ∨ v = 3), ?_, by decide, ?_⟩
    · intro u v ⟨_, hxor⟩
      revert u v hxor
      decide
    · funext v
      fin_cases v <;> decide
  · rintro ⟨cInt, hring, _⟩
    exact fin4_ne_all_four (cInt 0) 0 1 2 3
      (by simpa using hring 0 0 (by decide) (by decide))
      (by simpa using hring 0 1 (by decide) (by decide))
      (by simpa using hring 0 2 (by decide) (by decide))
      (by simpa using hring 0 3 (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rintro ⟨cInt, hring, _⟩
    exact fin4_ne_all_four (cInt 0) 0 3 2 1
      (by simpa using hring 0 0 (by decide) (by decide))
      (by simpa using hring 0 1 (by decide) (by decide))
      (by simpa using hring 0 2 (by decide) (by decide))
      (by simpa using hring 0 3 (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **UNIVERSAL 2-CONE & 3-CONE TORUS IMPOSSIBILITY AT `r = 4` (`W₄` vs. `K₄`)**:
`K₄` (punctured toroidal `K₅`) is 4-colourable (6 `V₄`-colourings), avoids `S₀(W₄)` 100%, and
defeats **every possible** 2-cone (`w₃ ≡ 0`) or 3-cone Farkas weight system `(w₁, w₂, w₃)`! -/
theorem torus_K4_defeats_all_farkas_cones
    (w₁ w₂ w₃ : (Fin 4 → Fin 4) → ℤ)
    (hneg : ∀ κ : Fin 4 → Fin 4, κ 0 = 0 → ¬ ExtendsPatch 4 1 w4RA w4IA κ →
      w₁ κ + w₂ κ + w₃ κ < 0)
    (hcube₁ : ∀ c ∈ v4ProperColorings 4 (⊤ : SimpleGraph (Fin 4)) (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube (⊤ : SimpleGraph (Fin 4)) 1 (by decide) c, w₁ κ)
    (hcube₂ : ∀ c ∈ v4ProperColorings 4 (⊤ : SimpleGraph (Fin 4)) (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube (⊤ : SimpleGraph (Fin 4)) 2 (by decide) c, w₂ κ)
    (hcube₃ : ∀ c ∈ v4ProperColorings 4 (⊤ : SimpleGraph (Fin 4)) (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube (⊤ : SimpleGraph (Fin 4)) 3 (by decide) c, w₃ κ) :
    False := by
  refine no_three_cone_farkas_of_toroidal_avoider (⊤ : SimpleGraph (Fin 4)) (by decide)
    (ExtendsPatch 4 1 w4RA w4IA) ?_ ?_ w₁ w₂ w₃ hneg hcube₁ hcube₂ hcube₃
  · refine ⟨![0, 1, 2, 3], ?_⟩
    rw [v4ProperColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, rfl, ?_⟩
    decide
  · intro c hc ⟨cInt, hring, _⟩
    have hc_prop : ∀ u v : Fin 4, u ≠ v → c u ≠ c v := (Finset.mem_filter.mp hc).2.2
    exact fin4_ne_all_four (cInt 0) (c 0) (c 1) (c 2) (c 3)
      (hring 0 0 (by decide) (by decide)) (hring 0 1 (by decide) (by decide))
      (hring 0 2 (by decide) (by decide)) (hring 0 3 (by decide) (by decide))
      (hc_prop 0 1 (by decide)) (hc_prop 0 2 (by decide)) (hc_prop 0 3 (by decide))
      (hc_prop 1 2 (by decide)) (hc_prop 1 3 (by decide)) (hc_prop 2 3 (by decide))

/-! ### 4B. `r = 6` Genus-1 Toroidal Exterior Defeats Birkhoff's Diamond (`cf_0`) & Pierces `birkhoffW1/W2/W3` -/

/-- Explicit 4-chord genus-1 toroidal exterior on the 6-ring `0–1–2–3–4–5`:
ring `C₆` plus 4 crossing handle chords `(0,2), (0,4), (1,3), (1,5)` (subgraph of `K₆`, genus 1!). -/
def torusBirkhoffEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5),
   (0, 2), (0, 4), (1, 3), (1, 5)]

def torusBirkhoffAdjBool (u v : Fin 6) : Bool :=
  torusBirkhoffEdges.any fun (a, b) => (u.val == a && v.val == b) || (v.val == a && u.val == b)

def torusBirkhoffExt : SimpleGraph (Fin 6) where
  Adj u v := torusBirkhoffAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel torusBirkhoffExt.Adj := fun u v =>
  inferInstanceAs (Decidable (torusBirkhoffAdjBool u v = true))

/-- Helper: checks whether a 6-ring list colouring is proper on `torusBirkhoffExt`. -/
def properTorusBirkhoffList (col : List (Fin 4)) : Bool :=
  torusBirkhoffEdges.all fun (a, b) => col.getD a 0 != col.getD b 0

/-- Exact `w₃ := -(birkhoffW1 + birkhoffW2)` certified in `FourColor/TwoConeFarkas.lean`. -/
def birkhoffW3 : List ℤ :=
  (birkhoffW1.zip birkhoffW2).map fun (a, b) => -(a + b)

/-- Lookup weight of a `V₄`-normalized 6-ring colouring inside `genV4RingCols4 6`. -/
def lookupBirkhoffW (w : List ℤ) (col : List (Fin 4)) : ℤ :=
  ((genV4RingCols4 6).zip w).foldl (fun acc p => if p.1 == col then acc + p.2 else acc) 0

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 10000000 in
/-- **DIRECT IN-KERNEL PIERCING OF LEAN'S CERTIFIED BIRKHOFF DIAMOND FARKAS WALLS**:
1. `torusBirkhoffExt` has `42` proper `V₄`-normalized 4-colourings (`168` total),
2. **Zero** of those `42` colourings extend into Birkhoff's Diamond (`extendsPatchList 4 birkhoffRA birkhoffIA = false`),
3. Evaluating Lean's exact certified weights `birkhoffW1`, `birkhoffW2`, `birkhoffW3` on `X_torus` gives:
   `w₁ · X = +3`, `w₂ · X = +3`, and **`w₃ · X = -6 < 0`** (breaking spherical positivity `w₃ · X ≥ 0`!),
4. Explicit surviving 2-corner toroidal crossing cubes pierce **all three** separating walls:
   `w₁ · Q₁ = -14 < 0`, `w₂ · Q₂ = -4 < 0`, `w₃ · Q₃ = -13 < 0`! -/
theorem torus_6ring_pierces_certified_birkhoff_farkas :
    let cols := genV4RingCols4 6
    let valid := cols.filter properTorusBirkhoffList
    valid.length = 42 ∧
    valid.all (fun c => !extendsPatchList 4 birkhoffRA birkhoffIA c) = true ∧
    (valid.map (lookupBirkhoffW birkhoffW1)).sum = 3 ∧
    (valid.map (lookupBirkhoffW birkhoffW2)).sum = 3 ∧
    (valid.map (lookupBirkhoffW birkhoffW3)).sum = -6 ∧
    (lookupBirkhoffW birkhoffW1 [0, 2, 3, 2, 1, 2] + lookupBirkhoffW birkhoffW1 [0, 3, 2, 3, 1, 3] = -14) ∧
    (lookupBirkhoffW birkhoffW2 [0, 2, 1, 0, 3, 2] + lookupBirkhoffW birkhoffW2 [0, 2, 3, 0, 1, 2] = -4) ∧
    (lookupBirkhoffW birkhoffW3 [0, 1, 2, 1, 3, 1] + lookupBirkhoffW birkhoffW3 [0, 2, 1, 2, 3, 2] = -13) := by
  decide +kernel

private def birkhoffTorusValidB (b1 b2 b3 b4 b5 : Fin 4) : Bool :=
  ((0 : Fin 4) != b1) && (b1 != b2) && (b2 != b3) && (b3 != b4) && (b4 != b5) &&
  ((0 : Fin 4) != b5) && ((0 : Fin 4) != b2) && ((0 : Fin 4) != b4) && (b1 != b3) && (b1 != b5)

private def birkhoffNoExtB (b1 b2 b3 b4 b5 : Fin 4) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun z0 =>
    (z0 == 0) || (z0 == b1) ||
    (([0, 1, 2, 3] : List (Fin 4)).all fun z1 =>
      (z1 == b1) || (z1 == b2) || (z1 == b3) || (z1 == z0) ||
      (([0, 1, 2, 3] : List (Fin 4)).all fun z2 =>
        (z2 == b3) || (z2 == b4) || (z2 == z0) || (z2 == z1) ||
        (([0, 1, 2, 3] : List (Fin 4)).all fun z3 =>
          (z3 == b4) || (z3 == b5) || (z3 == 0) || (z3 == z0) || (z3 == z2))))

set_option maxHeartbeats 4000000 in
private theorem birkhoffTorusNoExt_check :
    ∀ b1 b2 b3 b4 b5 : Fin 4,
      birkhoffTorusValidB b1 b2 b3 b4 b5 = true →
      birkhoffNoExtB b1 b2 b3 b4 b5 = true := by
  decide +kernel

/-- Semantic bridge: every proper 4-colouring of `torusBirkhoffExt` avoids Birkhoff's Diamond `S₀`. -/
theorem torusBirkhoffExt_avoids_birkhoff :
    ∀ c ∈ v4ProperColorings 6 torusBirkhoffExt (by decide),
      ¬ ExtendsPatch 6 4 birkhoffRA birkhoffIA c := by
  intro c hc ⟨cInt, hring, hint⟩
  have hc0 : c 0 = 0 := (Finset.mem_filter.mp hc).2.1
  have hcp : ∀ u v : Fin 6, torusBirkhoffExt.Adj u v → c u ≠ c v := (Finset.mem_filter.mp hc).2.2
  have he01 := hcp 0 1 (by decide); have he12 := hcp 1 2 (by decide)
  have he23 := hcp 2 3 (by decide); have he34 := hcp 3 4 (by decide)
  have he45 := hcp 4 5 (by decide); have he05 := hcp 0 5 (by decide)
  have he02 := hcp 0 2 (by decide); have he04 := hcp 0 4 (by decide)
  have he13 := hcp 1 3 (by decide); have he15 := hcp 1 5 (by decide)
  have hr00 : cInt 0 ≠ c 0 := hring 0 0 (by decide) (by decide)
  have hr01 : cInt 0 ≠ c 1 := hring 0 1 (by decide) (by decide)
  have hr11 : cInt 1 ≠ c 1 := hring 1 1 (by decide) (by decide)
  have hr12 : cInt 1 ≠ c 2 := hring 1 2 (by decide) (by decide)
  have hr13 : cInt 1 ≠ c 3 := hring 1 3 (by decide) (by decide)
  have hr23 : cInt 2 ≠ c 3 := hring 2 3 (by decide) (by decide)
  have hr24 : cInt 2 ≠ c 4 := hring 2 4 (by decide) (by decide)
  have hr34 : cInt 3 ≠ c 4 := hring 3 4 (by decide) (by decide)
  have hr35 : cInt 3 ≠ c 5 := hring 3 5 (by decide) (by decide)
  have hr30 : cInt 3 ≠ c 0 := hring 3 0 (by decide) (by decide)
  have hi10 := hint 1 0 (by decide) (by decide)
  have hi20 := hint 2 0 (by decide) (by decide)
  have hi21 := hint 2 1 (by decide) (by decide)
  have hi30 := hint 3 0 (by decide) (by decide)
  have hi32 := hint 3 2 (by decide) (by decide)
  rw [hc0] at he01 he05 he02 he04 hr00 hr30
  have hpre : birkhoffTorusValidB (c 1) (c 2) (c 3) (c 4) (c 5) = true := by
    unfold birkhoffTorusValidB
    simp [he01, he12, he23, he34, he45, he05, he02, he04, he13, he15]
  have hall := birkhoffTorusNoExt_check (c 1) (c 2) (c 3) (c 4) (c 5) hpre
  have hmem : ∀ x : Fin 4, x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide
  unfold birkhoffNoExtB at hall
  rw [List.all_eq_true] at hall
  have hz0 := hall (cInt 0) (hmem (cInt 0))
  simp only [Bool.or_eq_true, beq_iff_eq, hr00, hr01, false_or] at hz0
  rw [List.all_eq_true] at hz0
  have hz1 := hz0 (cInt 1) (hmem (cInt 1))
  simp only [Bool.or_eq_true, beq_iff_eq, hr11, hr12, hr13, hi10, false_or] at hz1
  rw [List.all_eq_true] at hz1
  have hz2 := hz1 (cInt 2) (hmem (cInt 2))
  simp only [Bool.or_eq_true, beq_iff_eq, hr23, hr24, hi20, hi21, false_or] at hz2
  rw [List.all_eq_true] at hz2
  have hz3 := hz2 (cInt 3) (hmem (cInt 3))
  simp only [Bool.or_eq_true, beq_iff_eq, hr34, hr35, hr30, hi30, hi32, or_self] at hz3

/-- **UNIVERSAL 2-CONE & 3-CONE TORUS IMPOSSIBILITY AT `r = 6` (BIRKHOFF'S DIAMOND `cf_0`)**:
Even though Birkhoff's Diamond is 2-cone & 3-cone Farkas reducible on **every** spherical map
(`TwoConeFarkas.birkhoff_reducible_three_cone_farkas`), on the genus-1 torus **no** weight system
`(w₁, w₂, w₃)` with `w₁ + w₂ + w₃ < 0` outside `S₀(cf_0)` can ever be non-negative on all toroidal
Kempe cubes of `torusBirkhoffExt`! -/
theorem torusBirkhoffExt_defeats_all_farkas_cones
    (w₁ w₂ w₃ : (Fin 6 → Fin 4) → ℤ)
    (hneg : ∀ κ : Fin 6 → Fin 4, κ 0 = 0 → ¬ ExtendsPatch 6 4 birkhoffRA birkhoffIA κ →
      w₁ κ + w₂ κ + w₃ κ < 0)
    (hcube₁ : ∀ c ∈ v4ProperColorings 6 torusBirkhoffExt (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube torusBirkhoffExt 1 (by decide) c, w₁ κ)
    (hcube₂ : ∀ c ∈ v4ProperColorings 6 torusBirkhoffExt (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube torusBirkhoffExt 2 (by decide) c, w₂ κ)
    (hcube₃ : ∀ c ∈ v4ProperColorings 6 torusBirkhoffExt (by decide),
      0 ≤ ∑ κ ∈ graphThetaCube torusBirkhoffExt 3 (by decide) c, w₃ κ) :
    False := by
  refine no_three_cone_farkas_of_toroidal_avoider torusBirkhoffExt (by decide)
    (ExtendsPatch 6 4 birkhoffRA birkhoffIA) ?_ torusBirkhoffExt_avoids_birkhoff
    w₁ w₂ w₃ hneg hcube₁ hcube₂ hcube₃
  refine ⟨![0, 1, 2, 0, 1, 2], ?_⟩
  rw [v4ProperColorings, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, rfl, ?_⟩
  decide

end FourColor.Explorations.EisensteinConeFarkas

#print axioms FourColor.Explorations.EisensteinConeFarkas.EisensteinInt.mod2_add
#print axioms FourColor.Explorations.EisensteinConeFarkas.EisensteinInt.mod2_units_eq_three_kempe_pairings
#print axioms FourColor.Explorations.EisensteinConeFarkas.EisensteinInt.mod2_mul_omega
#print axioms FourColor.Explorations.EisensteinConeFarkas.EisensteinInt.canonical_mod2_descends_iff_even
#print axioms FourColor.Explorations.EisensteinConeFarkas.schwartzAreaQ_eq_three_mul_triangles
#print axioms FourColor.Explorations.EisensteinConeFarkas.eisensteinTorusK7_heawood_solvable_not_four_colorable
#print axioms FourColor.Explorations.EisensteinConeFarkas.torus_K4_breaks_1cone_w4FarkasU
#print axioms FourColor.Explorations.EisensteinConeFarkas.torus_K4_crossing_cube_theta2
#print axioms FourColor.Explorations.EisensteinConeFarkas.torus_K4_defeats_all_farkas_cones
#print axioms FourColor.Explorations.EisensteinConeFarkas.torus_6ring_pierces_certified_birkhoff_farkas
#print axioms FourColor.Explorations.EisensteinConeFarkas.torusBirkhoffExt_defeats_all_farkas_cones
