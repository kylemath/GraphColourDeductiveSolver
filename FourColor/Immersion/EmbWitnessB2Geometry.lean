import Window2BallChords
import EmbWitnessPure

/-!
# EmbWitnessB2Geometry: 2-Ball Code Injectivity, `Z`-Cycle Adjacency & Outer-Slot Disjointness

Proves the geometric foundation bridging `EmbWitnessPure` codes to `Window2BallRigidity` /
`Window2BallChords` on any `ClaimGlue.Internally6` spherical triangulation `T' : SphericalMap n`:

1. `hostB2` and `ValidB2Code`, with full injectivity **`hostB2_inj`** across all valid codes in
   `{0} ∪ [1..d] ∪ [1+d..2d] ∪ [1+2d..1+5d) ∪ [1000..1000+2d)`.
2. **`b2_nbr_of_shared_apex`** and **`b2_nbr_of_priv_fan`**: using `fan_ne_center`,
   `fan_ne_oneRing`, `fan_injective_across_sectors`, and `fan_chord_characterization`, characterizes
   every `ValidB2Code` neighbor of any 2-ring vertex `s_i` or `p_{i, j}`.
3. Exact `Z = buildZPure d link` structure: `Z.Nodup`, validity of every entry, and exact `Nx`
   triangle formulas for `(Z[(t + M - 1) % M], Z[t])` and `(Z[t], Z[(t + 1) % M])` at every
   `2`-ring center `Z[t]` (`1 + d ≤ Z[t] < 1 + 5 * d`).

Zero `sorry`, zero custom axioms.
-/

noncomputable section

namespace SimpleGraph.SphericalMap

/-- True degree in `T'` of the 2-ring vertex referenced by variable code `vc` (`100+i` or `200+q`)
around starting dart `D0`. -/
def b2VarDeg {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (vc : ℕ) : ℕ :=
  let d := T'.graph.degree D0.fst
  if 100 ≤ vc ∧ vc < 200 then
    let i := vc - 100
    T'.graph.degree (Window2BallRigidity.rotW T' D0 ((i + 1) % d) 2)
  else
    let q := vc - 200
    let i := q / 3
    let k :=
      if q % 3 = 0 then 3
      else if q % 3 = 1 then 4
      else T'.graph.degree (Window2BallRigidity.oneRing T' D0 i) - 3
    T'.graph.degree (Window2BallRigidity.rotW T' D0 i k)

end SimpleGraph.SphericalMap

namespace EmbWitnessB2Geometry

open SimpleGraph SimpleGraph.SphericalMap RotationSystem
open SphericalTriangulation
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure

variable {n : ℕ}

/-! ## 0. Surjectivity of `oneRing` onto `neighborFinset` -/

/-- Every neighbor `y` of `D.fst` in `T'` appears as `oneRing T' D j` for some `j < deg(D.fst)`. -/
theorem exists_oneRing_of_adj (T' : SphericalMap n) (D : T'.Dart) {y : Fin n}
    (hadj : T'.Adj D.fst y) :
    ∃ j < T'.graph.degree D.fst, y = oneRing T' D j := by
  classical
  set d := T'.graph.degree D.fst
  let img := (Finset.range d).image (oneRing T' D)
  have hsub : img ⊆ T'.graph.neighborFinset D.fst := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact (T'.graph.mem_neighborFinset D.fst _).mpr (oneRing_adj_center T' D j)
  have hinj : Set.InjOn (oneRing T' D) ↑(Finset.range d) := by
    intro i hi j hj heq
    exact oneRing_inj T' D (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
  have hcard : img.card = (T'.graph.neighborFinset D.fst).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, T'.graph.card_neighborFinset_eq_degree]
  have heq_set : img = T'.graph.neighborFinset D.fst :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hy_mem : y ∈ img := by
    rw [heq_set]
    exact (T'.graph.mem_neighborFinset D.fst y).mpr hadj
  obtain ⟨j, hj, hy⟩ := Finset.mem_image.mp hy_mem
  exact ⟨j, Finset.mem_range.mp hj, hy.symm⟩

/-! ## 1. `hostB2`, `ValidB2Code`, and Full Injectivity `hostB2_inj` -/

/-- Fan index in sector `i` for private code offset `r ∈ {0, 1, 2}` (`1 + 2*d + 3*i + r`). -/
def privFanIdx (T' : SphericalMap n) (D0 : T'.Dart) (i r : ℕ) : ℕ :=
  if r = 0 then 3
  else if r = 1 then 4
  else T'.graph.degree (oneRing T' D0 i) - 3

/-- Maps any formal `B_2` vertex code (`< 2000`) to its concrete vertex in `T'`. -/
def hostB2 (T' : SphericalMap n) (D0 : T'.Dart) (fv : ℕ) : Fin n :=
  if fv = 0 then D0.fst
  else if 1 ≤ fv ∧ fv ≤ T'.graph.degree D0.fst then
    oneRing T' D0 (fv - 1)
  else if 1 + T'.graph.degree D0.fst ≤ fv ∧ fv < 1 + 2 * T'.graph.degree D0.fst then
    rotW T' D0 ((fv - 1 - T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst) 2
  else if 1 + 2 * T'.graph.degree D0.fst ≤ fv ∧ fv < 1 + 5 * T'.graph.degree D0.fst then
    let q := fv - 1 - 2 * T'.graph.degree D0.fst
    rotW T' D0 (q / 3) (privFanIdx T' D0 (q / 3) (q % 3))
  else if 1000 ≤ fv ∧ fv < 1000 + 2 * T'.graph.degree D0.fst then
    let o := fv - 1000
    let i := o / 2
    rotW T' D0 i (if o % 2 = 0 then 4 else T'.graph.degree (oneRing T' D0 i) - 4)
  else
    D0.fst

theorem hostB2_zero (T' : SphericalMap n) (D0 : T'.Dart) :
    hostB2 T' D0 0 = D0.fst := by simp [hostB2]

theorem hostB2_oneRing (T' : SphericalMap n) (D0 : T'.Dart) {fv : ℕ}
    (hlo : 1 ≤ fv) (hhi : fv ≤ T'.graph.degree D0.fst) :
    hostB2 T' D0 fv = oneRing T' D0 (fv - 1) := by
  unfold hostB2; split_ifs <;> omega

theorem hostB2_shared (T' : SphericalMap n) (D0 : T'.Dart) {i : ℕ}
    (hi : i < T'.graph.degree D0.fst) :
    hostB2 T' D0 (1 + T'.graph.degree D0.fst + i) =
      rotW T' D0 ((i + 1) % T'.graph.degree D0.fst) 2 := by
  unfold hostB2
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem hostB2_priv (T' : SphericalMap n) (D0 : T'.Dart) {i r : ℕ}
    (hi : i < T'.graph.degree D0.fst) (hr : r < 3) :
    hostB2 T' D0 (1 + 2 * T'.graph.degree D0.fst + 3 * i + r) =
      rotW T' D0 i (privFanIdx T' D0 i r) := by
  have hq : (1 + 2 * T'.graph.degree D0.fst + 3 * i + r - 1 - 2 * T'.graph.degree D0.fst) / 3 = i := by omega
  have hrm : (1 + 2 * T'.graph.degree D0.fst + 3 * i + r - 1 - 2 * T'.graph.degree D0.fst) % 3 = r := by omega
  unfold hostB2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  change rotW T' D0 ((1 + 2 * T'.graph.degree D0.fst + 3 * i + r - 1 - 2 * T'.graph.degree D0.fst) / 3) _ = _
  rw [hq, hrm]

theorem hostB2_aux1000 (T' : SphericalMap n) (D0 : T'.Dart) (hd150 : T'.graph.degree D0.fst ≤ 150)
    {i s : ℕ} (hi : i < T'.graph.degree D0.fst) (hs : s < 2) :
    hostB2 T' D0 (1000 + 2 * i + s) =
      rotW T' D0 i (if s = 0 then 4 else T'.graph.degree (oneRing T' D0 i) - 4) := by
  have ho : (1000 + 2 * i + s - 1000) / 2 = i := by omega
  have hm : (1000 + 2 * i + s - 1000) % 2 = s := by omega
  unfold hostB2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩]
  change rotW T' D0 ((1000 + 2 * i + s - 1000) / 2) _ = _
  rw [ho, hm]

/-- Predicate characterizing valid formal `B_2(v₀)` vertex codes at `(T', D0)` (`d ≤ 150` so
`1 + 5 * d < 1000`). -/
def ValidB2Code (T' : SphericalMap n) (D0 : T'.Dart) (fv : ℕ) : Prop :=
  T'.graph.degree D0.fst ≤ 150 ∧
  (fv = 0 ∨
   (1 ≤ fv ∧ fv ≤ T'.graph.degree D0.fst) ∨
   (1 + T'.graph.degree D0.fst ≤ fv ∧ fv < 1 + 2 * T'.graph.degree D0.fst) ∨
   (1 + 2 * T'.graph.degree D0.fst ≤ fv ∧ fv < 1 + 5 * T'.graph.degree D0.fst ∧
     (if T'.graph.degree (oneRing T' D0 ((fv - 1 - 2 * T'.graph.degree D0.fst) / 3)) ≤ 8 then
        (fv - 1 - 2 * T'.graph.degree D0.fst) % 3 + 5 <
          T'.graph.degree (oneRing T' D0 ((fv - 1 - 2 * T'.graph.degree D0.fst) / 3))
      else
        (fv - 1 - 2 * T'.graph.degree D0.fst) % 3 = 0 ∨
        (fv - 1 - 2 * T'.graph.degree D0.fst) % 3 = 2)) ∨
   (1000 ≤ fv ∧ fv < 1000 + 2 * T'.graph.degree D0.fst ∧
     9 ≤ T'.graph.degree (oneRing T' D0 ((fv - 1000) / 2))))

/-- Every valid 2-ring code (`fv ≥ 1 + d`) maps to `rotW T' D0 c k` with `c < d` and
`2 ≤ k ≤ deg(w_c) - 2`; moreover, `fv ≥ 1 + 2 * d` strictly satisfies `3 ≤ k ≤ deg(w_c) - 3`! -/
theorem hostB2_as_rotW {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    {fv : ℕ} (hV : ValidB2Code T' D0 fv) (h2 : 1 + T'.graph.degree D0.fst ≤ fv) :
    ∃ c k, c < T'.graph.degree D0.fst ∧
      2 ≤ k ∧ k + 2 ≤ T'.graph.degree (oneRing T' D0 c) ∧
      hostB2 T' D0 fv = rotW T' D0 c k ∧
      (1 + 2 * T'.graph.degree D0.fst ≤ fv →
        3 ≤ k ∧ k + 3 ≤ T'.graph.degree (oneRing T' D0 c)) := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  obtain ⟨hd150, hcases⟩ := hV
  rcases hcases with rfl | ⟨_, _⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi, hpriv⟩ | ⟨hlo, hhi, h9⟩
  · omega
  · omega
  · set i := fv - 1 - d
    have hi : i < d := by omega
    have hfv : fv = 1 + d + i := by omega
    set c := (i + 1) % d
    have hc : c < d := Nat.mod_lt _ (by omega)
    have hgc : 5 ≤ T'.graph.degree (oneRing T' D0 c) := hI6.minDeg _
    refine ⟨c, 2, hc, by omega, by omega, ?_, fun _ => by omega⟩
    rw [hfv]; exact hostB2_shared T' D0 hi
  · set q := fv - 1 - 2 * d with hq_def
    set i := q / 3 with hi_def
    set r := q % 3 with hr_def
    have hi : i < d := by omega
    have hr : r < 3 := by omega
    have hfv : fv = 1 + 2 * d + 3 * i + r := by omega
    set gi := T'.graph.degree (oneRing T' D0 i)
    have hgi5 : 5 ≤ gi := hI6.minDeg _
    set k := privFanIdx T' D0 i r
    have hk_bounds : 3 ≤ k ∧ k + 3 ≤ gi := by
      unfold k privFanIdx
      by_cases hle8 : gi ≤ 8
      · simp only [hle8, ite_true] at hpriv
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr_eq | hr_eq | hr_eq <;>
          simp [hr_eq] at hpriv ⊢ <;> omega
      · simp only [hle8, ite_false] at hpriv
        rcases hpriv with hr_eq | hr_eq <;> simp [hr_eq] <;> omega
    refine ⟨i, k, hi, by omega, by omega, ?_, fun _ => hk_bounds⟩
    rw [hfv]; exact hostB2_priv T' D0 hi hr
  · set o := fv - 1000 with ho_def
    set i := o / 2 with hi_def
    set s := o % 2 with hs_def
    have hi : i < d := by omega
    have hs : s < 2 := by omega
    have hfv : fv = 1000 + 2 * i + s := by omega
    set gi := T'.graph.degree (oneRing T' D0 i)
    set k := if s = 0 then 4 else gi - 4
    have hk_bounds : 3 ≤ k ∧ k + 3 ≤ gi := by
      unfold k
      by_cases ho : s = 0 <;> simp [ho] <;> omega
    refine ⟨i, k, hi, by omega, by omega, ?_, fun _ => hk_bounds⟩
    rw [hfv]; exact hostB2_aux1000 T' D0 hd150 hi hs

private theorem priv_code_eq_of_sector_idx {T' : SphericalMap n} (D0 : T'.Dart)
    {fv1 fv2 c k : ℕ} (hV1 : ValidB2Code T' D0 fv1) (hV2 : ValidB2Code T' D0 fv2)
    (_h1 : 1 + 2 * T'.graph.degree D0.fst ≤ fv1)
    (_h2 : 1 + 2 * T'.graph.degree D0.fst ≤ fv2)
    (hc1 : (if fv1 < 1000 then (fv1 - 1 - 2 * T'.graph.degree D0.fst) / 3 else (fv1 - 1000) / 2) = c)
    (hc2 : (if fv2 < 1000 then (fv2 - 1 - 2 * T'.graph.degree D0.fst) / 3 else (fv2 - 1000) / 2) = c)
    (hk1 : (if fv1 < 1000 then privFanIdx T' D0 c ((fv1 - 1 - 2 * T'.graph.degree D0.fst) % 3)
            else if (fv1 - 1000) % 2 = 0 then 4 else T'.graph.degree (oneRing T' D0 c) - 4) = k)
    (hk2 : (if fv2 < 1000 then privFanIdx T' D0 c ((fv2 - 1 - 2 * T'.graph.degree D0.fst) % 3)
            else if (fv2 - 1000) % 2 = 0 then 4 else T'.graph.degree (oneRing T' D0 c) - 4) = k) :
    fv1 = fv2 := by
  set d := T'.graph.degree D0.fst
  obtain ⟨hd150, hc_1⟩ := hV1
  obtain ⟨_, hc_2⟩ := hV2
  have hkeq_raw := hk1.trans hk2.symm
  rcases hc_1 with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hlo1, hhi1, hp1⟩ | ⟨hlo1, hhi1, h9_1⟩
  · omega
  · omega
  · omega
  · have hlt1 : fv1 < 1000 := by omega
    simp only [hlt1, ite_true] at hc1 hkeq_raw
    rw [hc1] at hp1
    rcases hc_2 with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hlo2, hhi2, hp2⟩ | ⟨hlo2, hhi2, h9_2⟩
    · omega
    · omega
    · omega
    · have hlt2 : fv2 < 1000 := by omega
      simp only [hlt2, ite_true] at hc2 hkeq_raw
      rw [hc2] at hp2
      set gc := T'.graph.degree (oneRing T' D0 c)
      set r1 := (fv1 - 1 - 2 * d) % 3 with hr1_def
      set r2 := (fv2 - 1 - 2 * d) % 3 with hr2_def
      unfold privFanIdx at hkeq_raw
      by_cases hle8 : gc ≤ 8
      · simp only [hle8, ite_true] at hp1 hp2
        rcases (show r1 = 0 ∨ r1 = 1 ∨ r1 = 2 by omega) with hr1 | hr1 | hr1 <;>
          rcases (show r2 = 0 ∨ r2 = 1 ∨ r2 = 2 by omega) with hr2 | hr2 | hr2 <;>
          simp [hr1, hr2] at hkeq_raw hp1 hp2 <;> omega
      · simp only [hle8, ite_false] at hp1 hp2
        rcases hp1 with hr1 | hr1 <;> rcases hp2 with hr2 | hr2 <;>
          simp [hr1, hr2] at hkeq_raw <;> omega
    · have hlt2 : ¬ fv2 < 1000 := by omega
      simp only [hlt2, ite_false] at hc2 hkeq_raw
      rw [hc2] at h9_2
      set gc := T'.graph.degree (oneRing T' D0 c)
      have hnot8 : ¬ gc ≤ 8 := by omega
      simp only [hnot8, ite_false] at hp1
      set r1 := (fv1 - 1 - 2 * d) % 3 with hr1_def
      set s2 := (fv2 - 1000) % 2 with hs2_def
      unfold privFanIdx at hkeq_raw
      rcases hp1 with hr1 | hr1 <;> by_cases hs2 : s2 = 0 <;>
        simp [hr1, hs2] at hkeq_raw <;> omega
  · have hlt1 : ¬ fv1 < 1000 := by omega
    simp only [hlt1, ite_false] at hc1 hkeq_raw
    rw [hc1] at h9_1
    rcases hc_2 with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hlo2, hhi2, hp2⟩ | ⟨hlo2, hhi2, h9_2⟩
    · omega
    · omega
    · omega
    · have hlt2 : fv2 < 1000 := by omega
      simp only [hlt2, ite_true] at hc2 hkeq_raw
      rw [hc2] at hp2
      set gc := T'.graph.degree (oneRing T' D0 c)
      have hnot8 : ¬ gc ≤ 8 := by omega
      simp only [hnot8, ite_false] at hp2
      set s1 := (fv1 - 1000) % 2 with hs1_def
      set r2 := (fv2 - 1 - 2 * d) % 3 with hr2_def
      unfold privFanIdx at hkeq_raw
      rcases hp2 with hr2 | hr2 <;> by_cases hs1 : s1 = 0 <;>
        simp [hr2, hs1] at hkeq_raw <;> omega
    · have hlt2 : ¬ fv2 < 1000 := by omega
      simp only [hlt2, ite_false] at hc2 hkeq_raw
      set s1 := (fv1 - 1000) % 2 with hs1_def
      set s2 := (fv2 - 1000) % 2 with hs2_def
      by_cases hs1 : s1 = 0 <;> by_cases hs2 : s2 = 0 <;>
        simp [hs1, hs2] at hkeq_raw <;> omega

/-- **Master `B_2` Code Injectivity Theorem**:
In any `Internally6` triangulation `T'`, `hostB2 T' D0` is strictly injective on all valid
`B_2` codes (`ValidB2Code T' D0`). -/
theorem hostB2_inj {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    {fv1 fv2 : ℕ} (hV1 : ValidB2Code T' D0 fv1) (hV2 : ValidB2Code T' D0 fv2)
    (heq : hostB2 T' D0 fv1 = hostB2 T' D0 fv2) : fv1 = fv2 := by
  have htri := hI6.triangulated
  have hns := hI6.noSep
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  have h0_eval : hostB2 T' D0 0 = D0.fst := hostB2_zero T' D0
  have h1_eval : ∀ x, 1 ≤ x → x ≤ d → hostB2 T' D0 x = oneRing T' D0 (x - 1) :=
    fun _ hlo hhi => hostB2_oneRing T' D0 hlo hhi
  by_cases z1 : fv1 = 0
  · subst z1
    rw [h0_eval] at heq
    by_cases z2 : fv2 = 0
    · exact z2.symm
    by_cases r2 : 1 ≤ fv2 ∧ fv2 ≤ d
    · rw [h1_eval fv2 r2.1 r2.2] at heq
      exact absurd heq.symm (oneRing_ne_center T' D0 _)
    · have hge2 : 1 + d ≤ fv2 := by
        obtain ⟨_, hc⟩ := hV2; rcases hc with h | h | h | h | h <;> omega
      obtain ⟨c2, k2, _, hlo2, hhi2, hrw2, _⟩ := hostB2_as_rotW hI6 D0 hV2 hge2
      rw [hrw2] at heq
      exact absurd heq.symm (fan_ne_center T' D0 c2 k2 (by omega) (by omega))
  by_cases z2 : fv2 = 0
  · subst z2
    rw [h0_eval] at heq
    by_cases r1 : 1 ≤ fv1 ∧ fv1 ≤ d
    · rw [h1_eval fv1 r1.1 r1.2] at heq
      exact absurd heq (oneRing_ne_center T' D0 _)
    · have hge1 : 1 + d ≤ fv1 := by
        obtain ⟨_, hc⟩ := hV1; rcases hc with h | h | h | h | h <;> omega
      obtain ⟨c1, k1, _, hlo1, hhi1, hrw1, _⟩ := hostB2_as_rotW hI6 D0 hV1 hge1
      rw [hrw1] at heq
      exact absurd heq (fan_ne_center T' D0 c1 k1 (by omega) (by omega))
  by_cases r1 : 1 ≤ fv1 ∧ fv1 ≤ d
  · rw [h1_eval fv1 r1.1 r1.2] at heq
    by_cases r2 : 1 ≤ fv2 ∧ fv2 ≤ d
    · rw [h1_eval fv2 r2.1 r2.2] at heq
      have := oneRing_inj T' D0 (by omega) (by omega) heq
      omega
    · have hge2 : 1 + d ≤ fv2 := by
        obtain ⟨_, hc⟩ := hV2; rcases hc with h | h | h | h | h <;> omega
      obtain ⟨c2, k2, hc2, hlo2, hhi2, hrw2, _⟩ := hostB2_as_rotW hI6 D0 hV2 hge2
      rw [hrw2] at heq
      exact absurd heq.symm (fan_ne_oneRing htri hns D0 hc2 (by omega) hlo2 hhi2)
  by_cases r2 : 1 ≤ fv2 ∧ fv2 ≤ d
  · rw [h1_eval fv2 r2.1 r2.2] at heq
    have hge1 : 1 + d ≤ fv1 := by
      obtain ⟨_, hc⟩ := hV1; rcases hc with h | h | h | h | h <;> omega
    obtain ⟨c1, k1, hc1, hlo1, hhi1, hrw1, _⟩ := hostB2_as_rotW hI6 D0 hV1 hge1
    rw [hrw1] at heq
    exact absurd heq (fan_ne_oneRing htri hns D0 hc1 (by omega) hlo1 hhi1)
  have hge1 : 1 + d ≤ fv1 := by
    obtain ⟨_, hc⟩ := hV1; rcases hc with h | h | h | h | h <;> omega
  have hge2 : 1 + d ≤ fv2 := by
    obtain ⟨_, hc⟩ := hV2; rcases hc with h | h | h | h | h <;> omega
  by_cases s1 : fv1 < 1 + 2 * d <;> by_cases s2 : fv2 < 1 + 2 * d
  · set i1 := fv1 - 1 - d
    set i2 := fv2 - 1 - d
    set c1 := (i1 + 1) % d
    set c2 := (i2 + 1) % d
    have hc1 : c1 < d := Nat.mod_lt _ (by omega)
    have hc2 : c2 < d := Nat.mod_lt _ (by omega)
    have hgc1 : 5 ≤ T'.graph.degree (oneRing T' D0 c1) := hI6.minDeg _
    have hgc2 : 5 ≤ T'.graph.degree (oneRing T' D0 c2) := hI6.minDeg _
    have he1 : hostB2 T' D0 fv1 = rotW T' D0 c1 2 := by
      rw [show fv1 = 1 + d + i1 by omega]; exact hostB2_shared T' D0 (by omega)
    have he2 : hostB2 T' D0 fv2 = rotW T' D0 c2 2 := by
      rw [show fv2 = 1 + d + i2 by omega]; exact hostB2_shared T' D0 (by omega)
    rw [he1, he2] at heq
    rcases fan_injective_across_sectors hI6 D0 hc1 hc2 (by omega) (by omega) (by omega) (by omega) heq with
      ⟨hc_eq, _⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, hk2_eq, _⟩
    · have hi1_eq : i1 = i2 := by
        have hm1 := mod_succ_pred (by omega : 0 < d) i1
        have hm2 := mod_succ_pred (by omega : 0 < d) i2
        change (c1 + d - 1) % d = i1 % d at hm1
        change (c2 + d - 1) % d = i2 % d at hm2
        rw [hc_eq] at hm1
        have := hm1.symm.trans hm2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this
      omega
    · omega
    · omega
  · set i1 := fv1 - 1 - d
    set c1 := (i1 + 1) % d
    have hc1 : c1 < d := Nat.mod_lt _ (by omega)
    have hgc1 : 5 ≤ T'.graph.degree (oneRing T' D0 c1) := hI6.minDeg _
    have he1 : hostB2 T' D0 fv1 = rotW T' D0 c1 2 := by
      rw [show fv1 = 1 + d + i1 by omega]; exact hostB2_shared T' D0 (by omega)
    obtain ⟨c2, k2, hc2, hlo2, hhi2, hrw2, hp2⟩ := hostB2_as_rotW hI6 D0 hV2 hge2
    obtain ⟨hk2_3, hk2_hi3⟩ := hp2 (by omega)
    rw [he1, hrw2] at heq
    rcases fan_injective_across_sectors hI6 D0 hc1 hc2 (by omega) (by omega) hlo2 hhi2 heq with
      ⟨_, hk_eq⟩ | ⟨_, _, hk2_eq⟩ | ⟨_, hk2_eq, _⟩ <;> omega
  · set i2 := fv2 - 1 - d
    set c2 := (i2 + 1) % d
    have hc2 : c2 < d := Nat.mod_lt _ (by omega)
    have hgc2 : 5 ≤ T'.graph.degree (oneRing T' D0 c2) := hI6.minDeg _
    have he2 : hostB2 T' D0 fv2 = rotW T' D0 c2 2 := by
      rw [show fv2 = 1 + d + i2 by omega]; exact hostB2_shared T' D0 (by omega)
    obtain ⟨c1, k1, hc1, hlo1, hhi1, hrw1, hp1⟩ := hostB2_as_rotW hI6 D0 hV1 hge1
    obtain ⟨hk1_3, hk1_hi3⟩ := hp1 (by omega)
    rw [hrw1, he2] at heq
    rcases fan_injective_across_sectors hI6 D0 hc1 hc2 hlo1 hhi1 (by omega) (by omega) heq with
      ⟨_, hk_eq⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, _, hk1_eq⟩ <;> omega
  · have hp1_ge : 1 + 2 * d ≤ fv1 := by omega
    have hp2_ge : 1 + 2 * d ≤ fv2 := by omega
    have h_unfold : ∀ fv, ValidB2Code T' D0 fv → 1 + 2 * d ≤ fv →
        ∃ c k,
          c = (if fv < 1000 then (fv - 1 - 2 * d) / 3 else (fv - 1000) / 2) ∧
          k = (if fv < 1000 then privFanIdx T' D0 c ((fv - 1 - 2 * d) % 3)
               else if (fv - 1000) % 2 = 0 then 4 else T'.graph.degree (oneRing T' D0 c) - 4) ∧
          c < d ∧ 3 ≤ k ∧ k + 3 ≤ T'.graph.degree (oneRing T' D0 c) ∧
          hostB2 T' D0 fv = rotW T' D0 c k := by
      intro fv hVf hgef
      obtain ⟨hd150, hcf⟩ := hVf
      rcases hcf with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hlof, hhif, hpf⟩ | ⟨hlof, hhif, h9f⟩
      · omega
      · omega
      · omega
      · have hlt1000 : fv < 1000 := by omega
        set q := fv - 1 - 2 * d with hq_def
        set ic := q / 3 with hic_def
        set rc := q % 3 with hrc_def
        have hi : ic < d := by omega
        have hrc : rc < 3 := by omega
        set gic := T'.graph.degree (oneRing T' D0 ic)
        have hgi5 : 5 ≤ gic := hI6.minDeg _
        have hkb : 3 ≤ privFanIdx T' D0 ic rc ∧ privFanIdx T' D0 ic rc + 3 ≤ gic := by
          unfold privFanIdx
          by_cases hle8 : gic ≤ 8
          · simp only [hle8, ite_true] at hpf
            rcases (show rc = 0 ∨ rc = 1 ∨ rc = 2 by omega) with r | r | r <;>
              simp [r] at hpf ⊢ <;> omega
          · simp only [hle8, ite_false] at hpf
            rcases hpf with r | r <;> simp [r] <;> omega
        refine ⟨ic, privFanIdx T' D0 ic rc, by simp [hlt1000], by simp [hlt1000],
          hi, hkb.1, hkb.2, ?_⟩
        have hfv_eq : fv = 1 + 2 * d + 3 * ic + rc := by omega
        exact (congrArg (hostB2 T' D0) hfv_eq).trans (hostB2_priv T' D0 hi hrc)
      · have hnot1000 : ¬ fv < 1000 := by omega
        set o := fv - 1000 with ho_def
        set ic := o / 2 with hic_def
        set sc := o % 2 with hsc_def
        have hi : ic < d := by omega
        have hsc : sc < 2 := by omega
        set gic := T'.graph.degree (oneRing T' D0 ic)
        have hkb : 3 ≤ (if sc = 0 then 4 else gic - 4) ∧ (if sc = 0 then 4 else gic - 4) + 3 ≤ gic := by
          by_cases ho : sc = 0 <;> simp [ho] <;> omega
        refine ⟨ic, if sc = 0 then 4 else gic - 4, by simp [hnot1000], by simp [hnot1000, sc, gic],
          hi, hkb.1, hkb.2, ?_⟩
        have hfv_eq : fv = 1000 + 2 * ic + sc := by omega
        exact (congrArg (hostB2 T' D0) hfv_eq).trans (hostB2_aux1000 T' D0 hd150 hi hsc)
    obtain ⟨c1, k1, hc1_eq, hk1_eq, hc1, hk1_lo, hk1_hi, hrw1⟩ := h_unfold fv1 hV1 hp1_ge
    obtain ⟨c2, k2, hc2_eq, hk2_eq, hc2, hk2_lo, hk2_hi, hrw2⟩ := h_unfold fv2 hV2 hp2_ge
    rw [hrw1, hrw2] at heq
    rcases fan_injective_across_sectors hI6 D0 hc1 hc2 (by omega) (by omega) (by omega) (by omega) heq with
      ⟨hc_eq, hk_eq⟩ | ⟨_, hk1_3, _⟩ | ⟨_, _, hk1_3⟩
    · subst hc_eq; subst hk_eq
      exact priv_code_eq_of_sector_idx D0 hV1 hV2 hp1_ge hp2_ge hc1_eq.symm hc2_eq.symm hk1_eq.symm hk2_eq.symm
    · omega
    · omega

/-! ## 2. Exact `B_2` Neighbor Characterizations Around `s_i` and `p_{i, j}` -/

theorem b2_nbr_of_shared_apex {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    {i fv : ℕ} (hi : i < T'.graph.degree D0.fst) (hV : ValidB2Code T' D0 fv)
    (hadj : T'.Adj (rotW T' D0 ((i + 1) % T'.graph.degree D0.fst) 2) (hostB2 T' D0 fv)) :
    let d := T'.graph.degree D0.fst
    let i1 := (i + 1) % d
    let y := hostB2 T' D0 fv
    y = oneRing T' D0 i1 ∨
    y = oneRing T' D0 i ∨
    y = rotW T' D0 i (T'.graph.degree (oneRing T' D0 i) - 3) ∨
    y = rotW T' D0 i1 3 := by
  have htri := hI6.triangulated
  have hns := hI6.noSep
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set i1 := (i + 1) % d
  have hi1 : i1 < d := Nat.mod_lt _ (by omega)
  set gi := T'.graph.degree (oneRing T' D0 i)
  set gi1 := T'.graph.degree (oneRing T' D0 i1)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  have hgi15 : 5 ≤ gi1 := hI6.minDeg _
  set s := rotW T' D0 i1 2
  by_cases z : fv = 0
  · subst z
    exfalso
    have hy : hostB2 T' D0 0 = D0.fst := by simp [hostB2]
    rw [hy] at hadj
    obtain ⟨j, hj, hs_eq⟩ := exists_oneRing_of_adj T' D0 hadj.symm
    exact fan_ne_oneRing htri hns D0 hi1 hj (by omega) (by omega) hs_eq
  by_cases r : 1 ≤ fv ∧ fv ≤ d
  · set j := fv - 1
    have hj : j < d := by omega
    have hy : hostB2 T' D0 fv = oneRing T' D0 j := by
      unfold hostB2
      rw [if_neg z, if_pos r]
    rw [hy] at hadj ⊢
    obtain ⟨k2, hk2, hs_rot⟩ := exists_oneRing_of_adj T' (dartW T' D0 j) hadj.symm
    change k2 < T'.graph.degree (oneRing T' D0 j) at hk2
    change s = rotW T' D0 j k2 at hs_rot
    have hgj5 : 5 ≤ T'.graph.degree (oneRing T' D0 j) := hI6.minDeg _
    by_cases hk2_0 : k2 = 0
    · subst hk2_0
      rw [rotW_zero] at hs_rot
      exact absurd hs_rot (fan_ne_center T' D0 i1 2 (by omega) (by omega))
    by_cases hk2_1 : k2 = 1
    · subst hk2_1
      rw [rotW_one htri D0 j (by omega)] at hs_rot
      exact absurd hs_rot (fan_ne_oneRing htri hns D0 hi1 (Nat.mod_lt _ (by omega)) (by omega) (by omega))
    by_cases hk2_last : k2 = T'.graph.degree (oneRing T' D0 j) - 1
    · subst hk2_last
      rw [rotW_last htri D0 j (by omega)] at hs_rot
      exact absurd hs_rot (fan_ne_oneRing htri hns D0 hi1 (Nat.mod_lt _ (by omega)) (by omega) (by omega))
    · rcases fan_injective_across_sectors hI6 D0 hi1 hj (by omega) (by omega) (by omega) (by omega) hs_rot with
        ⟨hj_eq, _⟩ | ⟨_, hk1_eq, _⟩ | ⟨hi1_eq, _, _⟩
      · exact Or.inl (congrArg (oneRing T' D0) hj_eq.symm)
      · omega
      · have hj_eq_i : j = i := by
          have hm1 := mod_succ_pred (by omega : 0 < d) i
          have hm2 := mod_succ_pred (by omega : 0 < d) j
          change (i1 + d - 1) % d = i % d at hm1
          rw [hi1_eq] at hm1
          have := hm1.symm.trans hm2
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
          exact this.symm
        exact Or.inr (Or.inl (congrArg (oneRing T' D0) hj_eq_i))
  · have hge : 1 + d ≤ fv := by
      obtain ⟨_, hc⟩ := hV; rcases hc with h | h | h | h | h <;> omega
    obtain ⟨c2, k2, hc2, hlo2, hhi2, hrw2, _⟩ := hostB2_as_rotW hI6 D0 hV hge
    rw [hrw2] at hadj ⊢
    obtain ⟨c, kc, hc, hkc_lo, hkc_hi, hpair⟩ :=
      fan_chord_characterization hI6 D0 hi1 hc2 (by omega) (by omega) hlo2 hhi2 hadj
    rcases hpair with ⟨hs_c, hy_c⟩ | ⟨hy_c, hs_c⟩
    · rcases fan_injective_across_sectors hI6 D0 hi1 hc (by omega) (by omega) hkc_lo (by omega) hs_c with
        ⟨rfl, hk_eq⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, hk_eq, _⟩
      · right; right; right
        rw [hy_c, ← hk_eq]
      · omega
      · omega
    · rcases fan_injective_across_sectors hI6 D0 hi1 hc (by omega) (by omega) (by omega) (by omega) hs_c with
        ⟨_, hk_eq⟩ | ⟨_, hk1_eq, _⟩ | ⟨hi1_eq, hk_eq, _⟩
      · omega
      · omega
      · have hc_eq_i : c = i := by
          have hm1 := mod_succ_pred (by omega : 0 < d) i
          have hm2 := mod_succ_pred (by omega : 0 < d) c
          change (i1 + d - 1) % d = i % d at hm1
          rw [hi1_eq] at hm1
          have := hm1.symm.trans hm2
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hc] at this
          exact this.symm
        subst hc_eq_i
        right; right; left
        rw [hy_c, show kc = gi - 3 by omega]

theorem b2_nbr_of_priv_fan {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    {i k1 fv : ℕ} (hi : i < T'.graph.degree D0.fst)
    (hk1_lo : 3 ≤ k1) (hk1_hi : k1 + 3 ≤ T'.graph.degree (oneRing T' D0 i))
    (hV : ValidB2Code T' D0 fv)
    (hadj : T'.Adj (rotW T' D0 i k1) (hostB2 T' D0 fv)) :
    let y := hostB2 T' D0 fv
    y = oneRing T' D0 i ∨
    y = rotW T' D0 i (k1 - 1) ∨
    y = rotW T' D0 i (k1 + 1) := by
  have htri := hI6.triangulated
  have hns := hI6.noSep
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set p := rotW T' D0 i k1
  by_cases z : fv = 0
  · subst z
    exfalso
    have hy : hostB2 T' D0 0 = D0.fst := by simp [hostB2]
    rw [hy] at hadj
    obtain ⟨j, hj, hp_eq⟩ := exists_oneRing_of_adj T' D0 hadj.symm
    exact fan_ne_oneRing htri hns D0 hi hj (by omega) (by omega) hp_eq
  by_cases r : 1 ≤ fv ∧ fv ≤ d
  · set j := fv - 1
    have hj : j < d := by omega
    have hy : hostB2 T' D0 fv = oneRing T' D0 j := by
      unfold hostB2
      rw [if_neg z, if_pos r]
    rw [hy] at hadj ⊢
    obtain ⟨k2, hk2, hp_rot⟩ := exists_oneRing_of_adj T' (dartW T' D0 j) hadj.symm
    change k2 < T'.graph.degree (oneRing T' D0 j) at hk2
    change p = rotW T' D0 j k2 at hp_rot
    have hgj5 : 5 ≤ T'.graph.degree (oneRing T' D0 j) := hI6.minDeg _
    by_cases hk2_0 : k2 = 0
    · subst hk2_0; rw [rotW_zero] at hp_rot
      exact absurd hp_rot (fan_ne_center T' D0 i k1 (by omega) (by omega))
    by_cases hk2_1 : k2 = 1
    · subst hk2_1; rw [rotW_one htri D0 j (by omega)] at hp_rot
      exact absurd hp_rot (fan_ne_oneRing htri hns D0 hi (Nat.mod_lt _ (by omega)) (by omega) (by omega))
    by_cases hk2_last : k2 = T'.graph.degree (oneRing T' D0 j) - 1
    · subst hk2_last; rw [rotW_last htri D0 j (by omega)] at hp_rot
      exact absurd hp_rot (fan_ne_oneRing htri hns D0 hi (Nat.mod_lt _ (by omega)) (by omega) (by omega))
    · rcases fan_injective_across_sectors hI6 D0 hi hj (by omega) (by omega) (by omega) (by omega) hp_rot with
        ⟨rfl, _⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, _, hk1_eq⟩
      · exact Or.inl rfl
      · omega
      · omega
  · have hge : 1 + d ≤ fv := by
      obtain ⟨_, hc⟩ := hV; rcases hc with h | h | h | h | h <;> omega
    obtain ⟨c2, k2, hc2, hlo2, hhi2, hrw2, _⟩ := hostB2_as_rotW hI6 D0 hV hge
    rw [hrw2] at hadj ⊢
    obtain ⟨c, kc, hc, hkc_lo, hkc_hi, hpair⟩ :=
      fan_chord_characterization hI6 D0 hi hc2 (by omega) (by omega) hlo2 hhi2 hadj
    rcases hpair with ⟨hp_c, hy_c⟩ | ⟨hy_c, hp_c⟩
    · rcases fan_injective_across_sectors hI6 D0 hi hc (by omega) (by omega) hkc_lo (by omega) hp_c with
        ⟨rfl, rfl⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, _, hk1_eq⟩
      · exact Or.inr (Or.inr hy_c)
      · omega
      · omega
    · rcases fan_injective_across_sectors hI6 D0 hi hc (by omega) (by omega) (by omega) (by omega) hp_c with
        ⟨rfl, hk_eq⟩ | ⟨_, hk1_eq, _⟩ | ⟨_, _, hk1_eq⟩
      · right; left
        rw [hy_c, show kc = k1 - 1 by omega]
      · omega
      · omega

/-! ## 3. Structure & Consecutive `Nx` Adjacency of `Z = buildZPure d link` -/

/-- Recovers the unique sector `i < d` of any code produced by `buildZSector d i L`. -/
def sectorOfZCode (d fv : ℕ) : ℕ :=
  if fv < 1 + 2 * d then fv - 1 - d
  else if fv < 1000 then (fv - 1 - 2 * d) / 3
  else (fv - 1000) / 2

theorem buildZSector_length_pos (d i L : ℕ) : 0 < (buildZSector d i L).length := by
  unfold buildZSector
  split <;> simp

theorem buildZSector_sector (d i L : ℕ) (hd : d ≤ 150) (hi : i < d) (hL : L ≤ 9)
    {fv : ℕ} (hmem : fv ∈ buildZSector d i L) : sectorOfZCode d fv = i := by
  unfold buildZSector at hmem
  by_cases h9 : (L == 9) = true
  · rw [if_pos h9] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      unfold sectorOfZCode <;> split_ifs <;> omega
  · rw [if_neg h9] at hmem
    simp only [beq_iff_eq] at h9
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with ⟨j0, hj0, rfl⟩ | rfl
    · unfold sectorOfZCode; split_ifs <;> omega
    · unfold sectorOfZCode; split_ifs <;> omega

theorem buildZSector_nodup (d i L : ℕ) (hd : 5 ≤ d) (hd150 : d ≤ 150) (hi : i < d) (_hL : L ≤ 9) :
    (buildZSector d i L).Nodup := by
  unfold buildZSector
  by_cases h9 : (L == 9) = true
  · rw [if_pos h9]
    simp [List.nodup_cons]
    omega
  · rw [if_neg h9]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · exact List.Nodup.map
        (fun a b (hab : 1 + 2 * d + 3 * i + a = 1 + 2 * d + 3 * i + b) => by omega)
        List.nodup_range
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_singleton] at hy
      obtain ⟨j0, _, rfl⟩ := hx
      subst hy
      omega

theorem buildZSector_valid {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {i : ℕ} (hi : i < T'.graph.degree D0.fst)
    {fv : ℕ} (hmem : fv ∈ buildZSector (T'.graph.degree D0.fst) i
      (min (T'.graph.degree (oneRing T' D0 i)) 9)) :
    ValidB2Code T' D0 fv := by
  set d := T'.graph.degree D0.fst
  set gi := T'.graph.degree (oneRing T' D0 i)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  set L := min gi 9
  unfold buildZSector at hmem
  by_cases h9 : (L == 9) = true
  · rw [if_pos h9] at hmem
    simp only [beq_iff_eq] at h9
    have hgi9 : 9 ≤ gi := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩
      have hq : (1 + 2 * d + 3 * i - 1 - 2 * d) / 3 = i := by omega
      have hr : (1 + 2 * d + 3 * i - 1 - 2 * d) % 3 = 0 := by omega
      rw [hq, hr, if_neg (by omega)]; exact Or.inl rfl
    · refine ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))⟩
      have ho : (1000 + 2 * i - 1000) / 2 = i := by omega
      rwa [ho]
    · refine ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)))⟩
      have ho : (1000 + 2 * i + 1 - 1000) / 2 = i := by omega
      rwa [ho]
    · refine ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩
      have hq : (1 + 2 * d + 3 * i + 2 - 1 - 2 * d) / 3 = i := by omega
      have hr : (1 + 2 * d + 3 * i + 2 - 1 - 2 * d) % 3 = 2 := by omega
      rw [hq, hr, if_neg (by omega)]; exact Or.inr rfl
    · exact ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  · rw [if_neg h9] at hmem
    simp only [beq_iff_eq] at h9
    have hgi8 : gi ≤ 8 := by omega
    have hL_eq : L = gi := by omega
    rw [hL_eq] at hmem
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with ⟨j0, hj0, rfl⟩ | rfl
    · refine ⟨hd150, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))⟩
      have hq : (1 + 2 * d + 3 * i + j0 - 1 - 2 * d) / 3 = i := by omega
      have hr : (1 + 2 * d + 3 * i + j0 - 1 - 2 * d) % 3 = j0 := by omega
      rw [hq, hr, if_pos hgi8]; omega
    · exact ⟨hd150, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩

/-- Prefix length helper for `(List.range k).flatMap S`. -/
def prefLen (S : ℕ → List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).flatMap S).length

theorem prefLen_zero (S : ℕ → List ℕ) : prefLen S 0 = 0 := rfl

theorem prefLen_succ (S : ℕ → List ℕ) (i : ℕ) :
    prefLen S (i + 1) = prefLen S i + (S i).length := by
  simp [prefLen, List.range_succ, List.flatMap_append]

theorem prefLen_mono (S : ℕ → List ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefLen S a ≤ prefLen S b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b' ih =>
    by_cases h : a ≤ b'
    · exact le_trans (ih h) (by rw [prefLen_succ]; omega)
    · have ha : a = b' + 1 := by omega
      subst ha; exact le_rfl

theorem flatMap_range_getD (S : ℕ → List ℕ) :
    ∀ (d i pos : ℕ), i < d → pos < (S i).length →
      ((List.range d).flatMap S).getD (prefLen S i + pos) 999999 = (S i).getD pos 999999
  | 0, _, _, hi, _ => by omega
  | d' + 1, i, pos, hi, hpos => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hid : i < d'
    · have hlt : prefLen S i + pos < ((List.range d').flatMap S).length := by
        change prefLen S i + pos < prefLen S d'
        have hm := prefLen_mono S (show i + 1 ≤ d' by omega)
        rw [prefLen_succ] at hm
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact flatMap_range_getD S d' i pos hid hpos
    · have heq : i = d' := by omega
      subst heq
      have hlen : ((List.range i).flatMap S).length = prefLen S i := rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, List.flatMap_singleton, ← List.getD_eq_getElem?_getD]

theorem flatMap_range_nodup (S : ℕ → List ℕ) (sec : ℕ → ℕ) (d : ℕ)
    (hnd : ∀ i < d, (S i).Nodup)
    (hsec : ∀ i < d, ∀ x ∈ S i, sec x = i) :
    ((List.range d).flatMap S).Nodup := by
  induction d with
  | zero => simp
  | succ d' ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih (fun i hi => hnd i (by omega)) (fun i hi => hsec i (by omega)),
      hnd d' (by omega), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have s1 := hsec i (by omega) x hxi
    have s2 := hsec d' (by omega) y hy
    rw [hxy] at s1
    omega

theorem getD_eq_getElem_nat (xs : List ℕ) (t : ℕ) (ht : t < xs.length) :
    xs.getD t 999999 = xs[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

theorem nodup_getD_inj {xs : List ℕ} (hnd : xs.Nodup) {a b : ℕ}
    (ha : a < xs.length) (hb : b < xs.length)
    (heq : xs.getD a 999999 = xs.getD b 999999) : a = b := by
  rw [getD_eq_getElem_nat xs a ha, getD_eq_getElem_nat xs b hb] at heq
  exact (hnd.getElem_inj_iff (hi := ha) (hj := hb)).mp heq

theorem findIdxPure_mem {xs : List ℕ} {target t : ℕ}
    (h : findIdxPure xs target = some t) :
    t < xs.length ∧ xs.getD t 999999 = target := by
  unfold findIdxPure at h
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [List.mem_range] at hm
  simp only [beq_iff_eq] at hs
  exact ⟨hm, hs⟩

theorem flatMap_succ_idx (S : ℕ → List ℕ) {d i pos : ℕ}
    (hlen : ∀ j < d, 0 < (S j).length)
    (hi : i < d) (hpos : pos < (S i).length) :
    let M := prefLen S d
    let t := prefLen S i + pos
    t < M ∧
    (if pos + 1 < (S i).length then
      (t + 1) % M = prefLen S i + (pos + 1)
    else
      (t + 1) % M = prefLen S ((i + 1) % d)) := by
  set M := prefLen S d
  set t := prefLen S i + pos
  have hM_ge : prefLen S (i + 1) ≤ M := prefLen_mono S (by omega)
  rw [prefLen_succ] at hM_ge
  have ht_lt : t < M := by omega
  refine ⟨ht_lt, ?_⟩
  by_cases hp1 : pos + 1 < (S i).length
  · rw [if_pos hp1]
    have hlt2 : t + 1 < M := by omega
    rw [Nat.mod_eq_of_lt hlt2]; omega
  · rw [if_neg hp1]
    have ht1_eq : t + 1 = prefLen S (i + 1) := by rw [prefLen_succ]; omega
    rw [ht1_eq]
    by_cases hi1 : i + 1 < d
    · rw [Nat.mod_eq_of_lt hi1]
      have h_next : prefLen S (i + 1) < M := by
        have hm := prefLen_mono S (show i + 2 ≤ d by omega)
        rw [prefLen_succ] at hm
        have := hlen (i + 1) hi1
        omega
      exact Nat.mod_eq_of_lt h_next
    · have hid : i + 1 = d := by omega
      have hM_def : M = prefLen S d := rfl
      rw [hid, ← hM_def, Nat.mod_self, Nat.mod_self, prefLen_zero]

theorem flatMap_succ_getD (S : ℕ → List ℕ) {d i pos : ℕ}
    (hlen : ∀ j < d, 0 < (S j).length)
    (hi : i < d) (hpos : pos < (S i).length) :
    let Z := (List.range d).flatMap S
    let M := Z.length
    let t := prefLen S i + pos
    Z.getD ((t + 1) % M) 999999 =
      if pos + 1 < (S i).length then (S i).getD (pos + 1) 999999
      else (S ((i + 1) % d)).getD 0 999999 := by
  have hidx := (flatMap_succ_idx S hlen hi hpos).2
  dsimp only at hidx ⊢
  have hM_eq : ((List.range d).flatMap S).length = prefLen S d := rfl
  rw [hM_eq]
  by_cases hp1 : pos + 1 < (S i).length
  · rw [if_pos hp1] at hidx ⊢
    rw [hidx]
    exact flatMap_range_getD S d i (pos + 1) hi hp1
  · rw [if_neg hp1] at hidx ⊢
    rw [hidx, ← Nat.add_zero (prefLen S ((i + 1) % d))]
    have hi1 : (i + 1) % d < d := Nat.mod_lt _ (by omega)
    exact flatMap_range_getD S d ((i + 1) % d) 0 hi1 (hlen _ hi1)

theorem flatMap_pred_getD (S : ℕ → List ℕ) {d i pos : ℕ}
    (hlen : ∀ j < d, 0 < (S j).length)
    (hi : i < d) (hpos : pos < (S i).length) :
    let Z := (List.range d).flatMap S
    let M := Z.length
    let t := prefLen S i + pos
    Z.getD ((t + M - 1) % M) 999999 =
      if 0 < pos then (S i).getD (pos - 1) 999999
      else
        let ip := (i + d - 1) % d
        (S ip).getD ((S ip).length - 1) 999999 := by
  dsimp only
  set Z := (List.range d).flatMap S
  set M := Z.length
  set t := prefLen S i + pos
  have hM_def : M = prefLen S d := rfl
  have ⟨ht_lt, _⟩ := flatMap_succ_idx S hlen hi hpos
  rw [← hM_def] at ht_lt
  by_cases hp0 : 0 < pos
  · rw [if_pos hp0]
    have hpred : (t + M - 1) % M = prefLen S i + (pos - 1) := by
      rw [show t + M - 1 = (t - 1) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t - 1 < M)]
      omega
    rw [hpred]
    exact flatMap_range_getD S d i (pos - 1) hi (by omega)
  · rw [if_neg hp0]
    have hpos0 : pos = 0 := by omega
    set ip := (i + d - 1) % d
    have hip : ip < d := Nat.mod_lt _ (by omega)
    have hlip : 0 < (S ip).length := hlen ip hip
    let tp := prefLen S ip + ((S ip).length - 1)
    have htp_pair := flatMap_succ_idx S hlen hip (show (S ip).length - 1 < (S ip).length by omega)
    have htp_lt : tp < M := by rw [hM_def]; exact htp_pair.1
    have htp_succ : (tp + 1) % M = prefLen S ((ip + 1) % d) := by
      have hs := htp_pair.2
      change (if (S ip).length - 1 + 1 < (S ip).length then _ else (tp + 1) % prefLen S d = _) at hs
      rw [if_neg (by omega), ← hM_def] at hs
      exact hs
    have hip1 : (ip + 1) % d = i := by
      rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
    rw [hip1] at htp_succ
    have ht_eq : t = (tp + 1) % M := by
      change prefLen S i + pos = _
      rw [hpos0, Nat.add_zero, htp_succ]
    have hpred_tp : (t + M - 1) % M = tp := by
      rw [ht_eq, mod_succ_pred (by omega) tp, Nat.mod_eq_of_lt htp_lt]
    change Z.getD ((t + M - 1) % M) 999999 = _
    rw [hpred_tp]
    exact flatMap_range_getD S d ip ((S ip).length - 1) hip (by omega)

/-- First and last `hostB2` evaluation of `buildZSector d i L` (`L = min deg(w_i) 9`). -/
private theorem buildZSector_first_last {T' : SphericalMap n} (hI6 : Internally6 T')
    (D0 : T'.Dart) (_hd150 : T'.graph.degree D0.fst ≤ 150)
    {i : ℕ} (hi : i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let gi := T'.graph.degree (oneRing T' D0 i)
    let Si := buildZSector d i (min gi 9)
    hostB2 T' D0 (Si.getD 0 999999) = rotW T' D0 i 3 ∧
    hostB2 T' D0 (Si.getD (Si.length - 1) 999999) = rotW T' D0 ((i + 1) % d) 2 := by
  have htri := hI6.triangulated
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set gi := T'.graph.degree (oneRing T' D0 i)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  set L := min gi 9
  have hev_sh : hostB2 T' D0 (1 + d + i) = rotW T' D0 ((i + 1) % d) 2 := hostB2_shared T' D0 hi
  have hev_p0 : hostB2 T' D0 (1 + 2 * d + 3 * i) = rotW T' D0 i 3 := by
    have h := hostB2_priv T' D0 hi (r := 0) (by omega)
    simpa [privFanIdx] using h
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 by omega) with hL | hL | hL | hL | hL
  · have hgi_eq : gi = 5 := by omega
    have hSi : buildZSector d i L = [1 + d + i] := by simp [buildZSector, hL]
    dsimp only; rw [hSi]
    simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
    refine ⟨?_, hev_sh⟩
    rw [hev_sh, rotW_shared_apex htri D0 i (by omega) (by omega), show gi - 2 = 3 by omega]
  · have hSi : buildZSector d i L = [1 + 2 * d + 3 * i, 1 + d + i] := by
      simp [buildZSector, hL, List.range_succ]
    dsimp only; rw [hSi]
    exact ⟨hev_p0, hev_sh⟩
  · have hSi : buildZSector d i L = [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + d + i] := by
      simp [buildZSector, hL, List.range_succ]
    dsimp only; rw [hSi]
    exact ⟨hev_p0, hev_sh⟩
  · have hSi : buildZSector d i L =
        [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
      simp [buildZSector, hL, List.range_succ]
    dsimp only; rw [hSi]
    exact ⟨hev_p0, hev_sh⟩
  · have hSi : buildZSector d i L =
        [1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
      simp [buildZSector, hL]
    dsimp only; rw [hSi]
    exact ⟨hev_p0, hev_sh⟩

theorem buildZPure_props {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
    let Z := buildZPure d link
    Z.Nodup ∧ (∀ x ∈ Z, ValidB2Code T' D0 x) := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
  have hlink_getD : ∀ i < d, link.getD i 0 = min (T'.graph.degree (oneRing T' D0 i)) 9 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
  let S : ℕ → List ℕ := fun i => buildZSector d i (link.getD i 0)
  have hZ_eq : buildZPure d link = (List.range d).flatMap S := rfl
  dsimp only; rw [hZ_eq]
  refine ⟨?_, ?_⟩
  · apply flatMap_range_nodup S (sectorOfZCode d) d
    · intro i hi
      have hSi : S i = buildZSector d i (min (T'.graph.degree (oneRing T' D0 i)) 9) :=
        congrArg (buildZSector d i) (hlink_getD i hi)
      rw [hSi]
      exact buildZSector_nodup d i _ hd5 hd150 hi (Nat.min_le_right _ 9)
    · intro i hi x hx
      have hSi : S i = buildZSector d i (min (T'.graph.degree (oneRing T' D0 i)) 9) :=
        congrArg (buildZSector d i) (hlink_getD i hi)
      rw [hSi] at hx
      exact buildZSector_sector d i _ hd150 hi (Nat.min_le_right _ 9) hx
  · intro x hx
    simp only [List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hSi : S i = buildZSector d i (min (T'.graph.degree (oneRing T' D0 i)) 9) :=
      congrArg (buildZSector d i) (hlink_getD i hi)
    rw [hSi] at hxi
    exact buildZSector_valid hI6 D0 hd150 hi hxi

theorem findIdxPure_shared_neighbors {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {hv t : ℕ}
    (hlo : 1 + T'.graph.degree D0.fst ≤ hv) (hhi : hv < 1 + 2 * T'.graph.degree D0.fst)
    (hf : findIdxPure (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9))
      hv = some t) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
    let Z := buildZPure d link
    let M := Z.length
    let i := hv - 1 - d
    t < M ∧
    ValidB2Code T' D0 hv ∧
    ValidB2Code T' D0 (Z.getD ((t + M - 1) % M) 999999) ∧
    ValidB2Code T' D0 (Z.getD ((t + 1) % M) 999999) ∧
    hostB2 T' D0 (Z.getD ((t + M - 1) % M) 999999) =
      rotW T' D0 i (T'.graph.degree (oneRing T' D0 i) - 3) ∧
    hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) =
      rotW T' D0 ((i + 1) % d) 3 := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
  set Z := buildZPure d link
  set M := Z.length
  set i := hv - 1 - d
  have hi : i < d := by omega
  have hhv_eq : hv = 1 + d + i := by omega
  obtain ⟨hZ_nd, hZ_val⟩ := buildZPure_props hI6 D0 hd150
  obtain ⟨ht_lt, hZt⟩ := findIdxPure_mem hf
  have hlink_getD : ∀ j < d, link.getD j 0 = min (T'.graph.degree (oneRing T' D0 j)) 9 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
  let S : ℕ → List ℕ := fun j => buildZSector d j (link.getD j 0)
  have hlen : ∀ j < d, 0 < (S j).length := fun j _ => buildZSector_length_pos d j _
  have hSi_eq : S i = buildZSector d i (min (T'.graph.degree (oneRing T' D0 i)) 9) :=
    congrArg (buildZSector d i) (hlink_getD i hi)
  set gi := T'.graph.degree (oneRing T' D0 i)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  set L := min gi 9
  have hlast_val : (S i).getD ((S i).length - 1) 999999 = hv := by
    rw [hSi_eq, hhv_eq]
    rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 by omega) with hL | hL | hL | hL | hL <;>
      simp [buildZSector, hL, List.range_succ]
  have ht_pos : prefLen S i + ((S i).length - 1) < M :=
    (flatMap_succ_idx S hlen hi (by have := hlen i hi; omega)).1
  have hZ_at_pos : Z.getD (prefLen S i + ((S i).length - 1)) 999999 = hv :=
    (flatMap_range_getD S d i ((S i).length - 1) hi (by have := hlen i hi; omega)).trans hlast_val
  have ht_eq : t = prefLen S i + ((S i).length - 1) :=
    nodup_getD_inj hZ_nd ht_lt ht_pos (hZt.trans hZ_at_pos.symm)
  have hM_pos : 0 < M := by omega
  have hmem_at : ∀ u < M, Z.getD u 999999 ∈ Z := by
    intro u hu
    rw [getD_eq_getElem_nat Z u hu]
    exact List.getElem_mem hu
  have hev_p1 : hostB2 T' D0 (1 + 2 * d + 3 * i + 1) = rotW T' D0 i 4 := by
    simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 1) (by omega)
  have hev_p2 : hostB2 T' D0 (1 + 2 * d + 3 * i + 2) = rotW T' D0 i (gi - 3) := by
    simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 2) (by omega)
  dsimp only
  refine ⟨ht_lt, hZ_val hv (hZt ▸ hmem_at t ht_lt),
    hZ_val _ (hmem_at _ (Nat.mod_lt _ hM_pos)),
    hZ_val _ (hmem_at _ (Nat.mod_lt _ hM_pos)), ?_, ?_⟩
  · have hpred := flatMap_pred_getD S hlen hi (show (S i).length - 1 < (S i).length by have := hlen i hi; omega)
    dsimp only at hpred
    change Z.getD ((prefLen S i + ((S i).length - 1) + M - 1) % M) 999999 = _ at hpred
    rw [← ht_eq] at hpred
    rw [hpred]
    rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 by omega) with hL | hL | hL | hL | hL
    · have hgi_eq : gi = 5 := by omega
      have hlen1 : (S i).length = 1 := by rw [hSi_eq]; simp [buildZSector, hL]
      rw [hlen1, if_neg (by omega)]
      set ip := (i + d - 1) % d
      have hip : ip < d := Nat.mod_lt _ (by omega)
      have hSip : S ip = buildZSector d ip (min (T'.graph.degree (oneRing T' D0 ip)) 9) :=
        congrArg (buildZSector d ip) (hlink_getD ip hip)
      rw [hSip]
      have hfl := (buildZSector_first_last hI6 D0 hd150 hip).2
      rw [hfl]
      have hip1 : (ip + 1) % d = i := by
        rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
      rw [hip1, show gi - 3 = 2 by omega]
    · have hgi_eq : gi = 6 := by omega
      have hlen2 : (S i).length = 2 := by rw [hSi_eq]; simp [buildZSector, hL]
      rw [hlen2, if_pos (by omega), show 2 - 1 - 1 = 0 by omega, hSi_eq]
      have hf0 := (buildZSector_first_last hI6 D0 hd150 hi).1
      rw [hf0, show gi - 3 = 3 by omega]
    · have hgi_eq : gi = 7 := by omega
      have hSi_val : S i = [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + d + i] := by
        rw [hSi_eq]; simp [buildZSector, hL, List.range_succ]
      rw [hSi_val]
      exact hev_p1.trans (by rw [show gi - 3 = 4 by omega])
    · have hSi_val : S i =
          [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
        rw [hSi_eq]; simp [buildZSector, hL, List.range_succ]
      rw [hSi_val]
      exact hev_p2
    · have hSi_val : S i =
          [1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
        rw [hSi_eq]; simp [buildZSector, hL]
      rw [hSi_val]
      exact hev_p2
  · have hsucc := flatMap_succ_getD S hlen hi (show (S i).length - 1 < (S i).length by have := hlen i hi; omega)
    dsimp only at hsucc
    change Z.getD ((prefLen S i + ((S i).length - 1) + 1) % M) 999999 = _ at hsucc
    rw [← ht_eq, if_neg (by omega)] at hsucc
    rw [hsucc]
    set i1 := (i + 1) % d
    have hi1 : i1 < d := Nat.mod_lt _ (by omega)
    have hSi1 : S i1 = buildZSector d i1 (min (T'.graph.degree (oneRing T' D0 i1)) 9) :=
      congrArg (buildZSector d i1) (hlink_getD i1 hi1)
    rw [hSi1]
    exact (buildZSector_first_last hI6 D0 hd150 hi1).1

theorem findIdxPure_priv_neighbors {T' : SphericalMap n} (hI6 : Internally6 T') (D0 : T'.Dart)
    (hd150 : T'.graph.degree D0.fst ≤ 150) {hv t : ℕ}
    (hlo : 1 + 2 * T'.graph.degree D0.fst ≤ hv) (hhi : hv < 1 + 5 * T'.graph.degree D0.fst)
    (hf : findIdxPure (buildZPure (T'.graph.degree D0.fst)
      ((List.range (T'.graph.degree D0.fst)).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9))
      hv = some t) :
    let d := T'.graph.degree D0.fst
    let link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
    let Z := buildZPure d link
    let M := Z.length
    let q := hv - 1 - 2 * d
    let i := q / 3
    let k := privFanIdx T' D0 i (q % 3)
    t < M ∧
    3 ≤ k ∧ k + 3 ≤ T'.graph.degree (oneRing T' D0 i) ∧
    ValidB2Code T' D0 hv ∧
    ValidB2Code T' D0 (Z.getD ((t + M - 1) % M) 999999) ∧
    ValidB2Code T' D0 (Z.getD ((t + 1) % M) 999999) ∧
    hostB2 T' D0 (Z.getD ((t + M - 1) % M) 999999) = rotW T' D0 i (k - 1) ∧
    hostB2 T' D0 (Z.getD ((t + 1) % M) 999999) = rotW T' D0 i (k + 1) := by
  have htri := hI6.triangulated
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set link := (List.range d).map fun i => min (T'.graph.degree (oneRing T' D0 i)) 9
  set Z := buildZPure d link
  set M := Z.length
  set q := hv - 1 - 2 * d with hq_def
  set i := q / 3 with hi_def
  set r := q % 3 with hr_def
  have hi : i < d := by omega
  obtain ⟨hZ_nd, hZ_val⟩ := buildZPure_props hI6 D0 hd150
  obtain ⟨ht_lt, hZt⟩ := findIdxPure_mem hf
  have hM_pos : 0 < M := by omega
  have hmem_at : ∀ u < M, Z.getD u 999999 ∈ Z := by
    intro u hu
    rw [getD_eq_getElem_nat Z u hu]
    exact List.getElem_mem hu
  have hV_hv : ValidB2Code T' D0 hv := hZ_val hv (hZt ▸ hmem_at t ht_lt)
  have hlink_getD : ∀ j < d, link.getD j 0 = min (T'.graph.degree (oneRing T' D0 j)) 9 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
  let S : ℕ → List ℕ := fun j => buildZSector d j (link.getD j 0)
  have hlen : ∀ j < d, 0 < (S j).length := fun j _ => buildZSector_length_pos d j _
  have hSi_eq : S i = buildZSector d i (min (T'.graph.degree (oneRing T' D0 i)) 9) :=
    congrArg (buildZSector d i) (hlink_getD i hi)
  set gi := T'.graph.degree (oneRing T' D0 i)
  have hgi5 : 5 ≤ gi := hI6.minDeg _
  set L := min gi 9
  have hhv_mem_Si : hv ∈ S i := by
    have hmemZ : hv ∈ (List.range d).flatMap S := hZt ▸ hmem_at t ht_lt
    simp only [List.mem_flatMap, List.mem_range] at hmemZ
    obtain ⟨j, hj, hxj⟩ := hmemZ
    have hSj : S j = buildZSector d j (min (T'.graph.degree (oneRing T' D0 j)) 9) :=
      congrArg (buildZSector d j) (hlink_getD j hj)
    have hxj' : hv ∈ buildZSector d j (min (T'.graph.degree (oneRing T' D0 j)) 9) := hSj ▸ hxj
    have hsj : sectorOfZCode d hv = j :=
      buildZSector_sector d j _ hd150 hj (Nat.min_le_right _ 9) hxj'
    have hsi : sectorOfZCode d hv = i := by
      unfold sectorOfZCode; rw [if_neg (by omega), if_pos (by omega)]
    exact (hsj.symm.trans hsi) ▸ hxj
  have hev_p0 : hostB2 T' D0 (1 + 2 * d + 3 * i) = rotW T' D0 i 3 := by
    simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 0) (by omega)
  have hev_p1 : hostB2 T' D0 (1 + 2 * d + 3 * i + 1) = rotW T' D0 i 4 := by
    simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 1) (by omega)
  have hev_p2 : hostB2 T' D0 (1 + 2 * d + 3 * i + 2) = rotW T' D0 i (gi - 3) := by
    simpa [privFanIdx] using hostB2_priv T' D0 hi (r := 2) (by omega)
  have hev_si : hostB2 T' D0 (1 + d + i) = rotW T' D0 i (gi - 2) :=
    (hostB2_shared T' D0 hi).trans (rotW_shared_apex htri D0 i (by omega) (by omega))
  have hev_prev0 : hostB2 T' D0
      ((S ((i + d - 1) % d)).getD ((S ((i + d - 1) % d)).length - 1) 999999) = rotW T' D0 i 2 := by
    set ip := (i + d - 1) % d
    have hip : ip < d := Nat.mod_lt _ (by omega)
    have hSip : S ip = buildZSector d ip (min (T'.graph.degree (oneRing T' D0 ip)) 9) :=
      congrArg (buildZSector d ip) (hlink_getD ip hip)
    rw [hSip]
    have hfl := (buildZSector_first_last hI6 D0 hd150 hip).2
    rw [hfl]
    have hip1 : (ip + 1) % d = i := by
      rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
    rw [hip1]
  have hk_bounds : 3 ≤ privFanIdx T' D0 i r ∧ privFanIdx T' D0 i r + 3 ≤ gi := by
    obtain ⟨_, hcases⟩ := hV_hv
    rcases hcases with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, hpf⟩ | ⟨_, _, _⟩
    · omega
    · omega
    · omega
    · change (if gi ≤ 8 then r + 5 < gi else r = 0 ∨ r = 2) at hpf
      unfold privFanIdx
      by_cases hle8 : gi ≤ 8
      · simp only [hle8, ite_true] at hpf
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr_eq | hr_eq | hr_eq <;>
          simp [hr_eq] at hpf ⊢ <;> omega
      · simp only [hle8, ite_false] at hpf
        rcases hpf with hr_eq | hr_eq <;> simp [hr_eq] <;> omega
    · omega
  refine ⟨ht_lt, hk_bounds.1, hk_bounds.2, hV_hv,
    hZ_val _ (hmem_at _ (Nat.mod_lt _ hM_pos)),
    hZ_val _ (hmem_at _ (Nat.mod_lt _ hM_pos)), ?_⟩
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 by omega) with hL | hL | hL | hL | hL
  · rw [hSi_eq] at hhv_mem_Si
    simp [buildZSector, hL] at hhv_mem_Si
    omega
  · have hgi_eq : gi = 6 := by omega
    have hSi_val : S i = [1 + 2 * d + 3 * i, 1 + d + i] := by
      rw [hSi_eq]; simp [buildZSector, hL, List.range_succ]
    rw [hSi_val] at hhv_mem_Si
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhv_mem_Si
    rcases hhv_mem_Si with hhv0 | hhv1
    · have hr0 : r = 0 := by omega
      have hk3 : privFanIdx T' D0 i r = 3 := by simp [privFanIdx, hr0]
      have hpos : (S i).getD 0 999999 = hv := by rw [hSi_val, ← hhv0]; rfl
      have hlen2 : 0 < (S i).length := by rw [hSi_val]; simp
      have ht_eq : t = prefLen S i + 0 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi hlen2).1
          (hZt.trans ((flatMap_range_getD S d i 0 hi hlen2).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi hlen2
      have hsc := flatMap_succ_getD S hlen hi hlen2
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 0 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 0 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 0 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_neg (by omega), hev_prev0, hsc, if_pos hlt2, hk3, hSi_val]
      exact ⟨rfl, hev_si.trans (by rw [show gi - 2 = 4 by omega])⟩
    · omega
  · have hgi_eq : gi = 7 := by omega
    have hSi_val : S i = [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + d + i] := by
      rw [hSi_eq]; simp [buildZSector, hL, List.range_succ]
    rw [hSi_val] at hhv_mem_Si
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhv_mem_Si
    rcases hhv_mem_Si with hhv0 | hhv1 | hhv2
    · have hr0 : r = 0 := by omega
      have hk3 : privFanIdx T' D0 i r = 3 := by simp [privFanIdx, hr0]
      have h0lt : 0 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 0 999999 = hv := by rw [hSi_val, ← hhv0]; rfl
      have ht_eq : t = prefLen S i + 0 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h0lt).1
          (hZt.trans ((flatMap_range_getD S d i 0 hi h0lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h0lt
      have hsc := flatMap_succ_getD S hlen hi h0lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 0 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 0 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 0 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_neg (by omega), hev_prev0, hsc, if_pos hlt2, hk3, hSi_val]
      exact ⟨rfl, hev_p1⟩
    · have hr1 : r = 1 := by omega
      have hk4 : privFanIdx T' D0 i r = 4 := by simp [privFanIdx, hr1]
      have h1lt : 1 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 1 999999 = hv := by rw [hSi_val, ← hhv1]; rfl
      have ht_eq : t = prefLen S i + 1 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h1lt).1
          (hZt.trans ((flatMap_range_getD S d i 1 hi h1lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h1lt
      have hsc := flatMap_succ_getD S hlen hi h1lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 1 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 1 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 1 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_pos (by omega), hsc, if_pos hlt2, hk4, hSi_val]
      exact ⟨hev_p0, hev_si.trans (by rw [show gi - 2 = 5 by omega])⟩
    · omega
  · have hgi_eq : gi = 8 := by omega
    have hSi_val : S i =
        [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
      rw [hSi_eq]; simp [buildZSector, hL, List.range_succ]
    rw [hSi_val] at hhv_mem_Si
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhv_mem_Si
    rcases hhv_mem_Si with hhv0 | hhv1 | hhv2 | hhv3
    · have hr0 : r = 0 := by omega
      have hk3 : privFanIdx T' D0 i r = 3 := by simp [privFanIdx, hr0]
      have h0lt : 0 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 0 999999 = hv := by rw [hSi_val, ← hhv0]; rfl
      have ht_eq : t = prefLen S i + 0 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h0lt).1
          (hZt.trans ((flatMap_range_getD S d i 0 hi h0lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h0lt
      have hsc := flatMap_succ_getD S hlen hi h0lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 0 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 0 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 0 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_neg (by omega), hev_prev0, hsc, if_pos hlt2, hk3, hSi_val]
      exact ⟨rfl, hev_p1⟩
    · have hr1 : r = 1 := by omega
      have hk4 : privFanIdx T' D0 i r = 4 := by simp [privFanIdx, hr1]
      have h1lt : 1 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 1 999999 = hv := by rw [hSi_val, ← hhv1]; rfl
      have ht_eq : t = prefLen S i + 1 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h1lt).1
          (hZt.trans ((flatMap_range_getD S d i 1 hi h1lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h1lt
      have hsc := flatMap_succ_getD S hlen hi h1lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 1 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 1 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 1 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_pos (by omega), hsc, if_pos hlt2, hk4, hSi_val]
      exact ⟨hev_p0, hev_p2.trans (by rw [show gi - 3 = 5 by omega])⟩
    · have hr2 : r = 2 := by omega
      have hk5 : privFanIdx T' D0 i r = 5 := by simp [privFanIdx, hr2]; omega
      have h2lt : 2 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 2 999999 = hv := by rw [hSi_val, ← hhv2]; rfl
      have ht_eq : t = prefLen S i + 2 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h2lt).1
          (hZt.trans ((flatMap_range_getD S d i 2 hi h2lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h2lt
      have hsc := flatMap_succ_getD S hlen hi h2lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 2 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 2 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 2 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_pos (by omega), hsc, if_pos hlt2, hk5, hSi_val]
      exact ⟨hev_p1, hev_si.trans (by rw [show gi - 2 = 6 by omega])⟩
    · omega
  · have hgi9 : 9 ≤ gi := by omega
    have hSi_val : S i =
        [1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i] := by
      rw [hSi_eq]; simp [buildZSector, hL]
    rw [hSi_val] at hhv_mem_Si
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhv_mem_Si
    rcases hhv_mem_Si with hhv0 | hhv1 | hhv2 | hhv3 | hhv4
    · have hr0 : r = 0 := by omega
      have hk3 : privFanIdx T' D0 i r = 3 := by simp [privFanIdx, hr0]
      have h0lt : 0 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 0 999999 = hv := by rw [hSi_val, ← hhv0]; rfl
      have ht_eq : t = prefLen S i + 0 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h0lt).1
          (hZt.trans ((flatMap_range_getD S d i 0 hi h0lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h0lt
      have hsc := flatMap_succ_getD S hlen hi h0lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 0 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 0 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 0 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_neg (by omega), hev_prev0, hsc, if_pos hlt2, hk3, hSi_val]
      refine ⟨rfl, ?_⟩
      change hostB2 T' D0 (1000 + 2 * i + 0) = rotW T' D0 i 4
      rw [hostB2_aux1000 T' D0 hd150 hi (s := 0) (by omega), if_pos rfl]
    · omega
    · omega
    · have hr2 : r = 2 := by omega
      have hk_gi3 : privFanIdx T' D0 i r = gi - 3 := by simp [privFanIdx, hr2, gi]
      have h3lt : 3 < (S i).length := by rw [hSi_val]; simp
      have hpos : (S i).getD 3 999999 = hv := by rw [hSi_val, ← hhv3]; rfl
      have ht_eq : t = prefLen S i + 3 :=
        nodup_getD_inj hZ_nd ht_lt (flatMap_succ_idx S hlen hi h3lt).1
          (hZt.trans ((flatMap_range_getD S d i 3 hi h3lt).trans hpos).symm)
      have hpr := flatMap_pred_getD S hlen hi h3lt
      have hsc := flatMap_succ_getD S hlen hi h3lt
      dsimp only at hpr hsc
      change Z.getD ((prefLen S i + 3 + M - 1) % M) 999999 = _ at hpr
      change Z.getD ((prefLen S i + 3 + 1) % M) 999999 = _ at hsc
      rw [← ht_eq] at hpr hsc
      have hlt2 : 3 + 1 < (S i).length := by rw [hSi_val]; simp
      rw [hpr, if_pos (by omega), hsc, if_pos hlt2, hk_gi3, hSi_val]
      refine ⟨?_, hev_si.trans (by rw [show gi - 2 = gi - 3 + 1 by omega])⟩
      change hostB2 T' D0 (1000 + 2 * i + 1) = rotW T' D0 i (gi - 3 - 1)
      rw [hostB2_aux1000 T' D0 hd150 hi (s := 1) (by omega), if_neg (by omega),
        show gi - 4 = gi - 3 - 1 by omega]
    · omega

end EmbWitnessB2Geometry
end

#print axioms EmbWitnessB2Geometry.hostB2_inj
#print axioms EmbWitnessB2Geometry.b2_nbr_of_shared_apex
#print axioms EmbWitnessB2Geometry.b2_nbr_of_priv_fan
#print axioms EmbWitnessB2Geometry.findIdxPure_shared_neighbors
#print axioms EmbWitnessB2Geometry.findIdxPure_priv_neighbors
