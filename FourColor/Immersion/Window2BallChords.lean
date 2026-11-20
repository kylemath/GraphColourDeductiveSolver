import Window2BallRigidity

/-!
# Window2BallChords: Exact 5-Cycle Induced-Chord Rigidity on the 2-Ring of `Internally6` Maps

Proves **Theorem 2.4 (`fan_chord_characterization`)**:
In any `Internally6` spherical triangulation `T : SphericalMap n`, two 2-ring fan vertices
`z₁ = rotW T D0 i k₁` (`2 ≤ k₁ ≤ deg(w_i) - 2`) and `z₂ = rotW T D0 j k₂` (`2 ≤ k₂ ≤ deg(w_j) - 2`)
are adjacent in `T` **if and only if** they appear as consecutive fan entries `(kc, kc + 1)`
(`2 ≤ kc`, `kc + 3 ≤ deg(w_c)`) in some 1-ring sector `c < d` (which uniformly covers both
intra-sector fan edges and degree-5 1-ring bridges `s_i ~ s_{i+1}`).
-/

noncomputable section

namespace Window2BallRigidity

open SimpleGraph SimpleGraph.SphericalMap RotationSystem
open SphericalTriangulation
open SimpleGraph.SphericalMap.ClaimGlue (Internally6 NoShortSepCycle)

variable {n : ℕ}

/-- `(x + 1 + 1) % d = ((x + 1) % d + 1) % d` when `1 < d`. -/
theorem add_two_mod_step {d : ℕ} (hd : 1 < d) (x : ℕ) :
    (x + 2) % d = ((x + 1) % d + 1) % d := by
  rw [show x + 2 = (x + 1) + 1 by omega, Nat.add_mod (x + 1) 1 d, Nat.mod_eq_of_lt hd]

theorem add_two_mod_ne_self {d x : ℕ} (hd : 3 ≤ d) (hx : x < d) : (x + 2) % d ≠ x := by
  by_cases hx2 : x + 2 < d
  · rw [Nat.mod_eq_of_lt hx2]; omega
  · have hm : (x + 2) % d = x + 2 - d := by
      conv_lhs => rw [show x + 2 = (x + 2 - d) + d by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]; omega

/-- A 5-cycle given by five vertices. -/
def cyc5 (a b d e f : Fin n) : ℕ → Fin n :=
  fun t => ![a, b, d, e, f] ⟨t % 5, Nat.mod_lt _ (by decide)⟩

/-- Consecutive entries in `rotW T D0 i` are adjacent in `T`. -/
theorem fan_step_adj {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i k : ℕ) :
    T.Adj (rotW T D0 i k) (rotW T D0 i (k + 1)) :=
  nx_adj_left (nx_tri htri (rotW_nx T D0 i k)).2

/-- Intra-sector chord exclusion: if `2 ≤ a, b ≤ deg(w_c) - 2` and `T.Adj (rotW c a) (rotW c b)`,
then `b = a + 1` or `a = b + 1`. -/
theorem fan_same_sector_chord {T : SphericalMap n} (htri : T.Triangulated) (hns : NoSep T)
    (D0 : T.Dart) {c a b : ℕ}
    (_ha_lo : 2 ≤ a) (ha_hi : a + 2 ≤ T.graph.degree (oneRing T D0 c))
    (_hb_lo : 2 ≤ b) (hb_hi : b + 2 ≤ T.graph.degree (oneRing T D0 c))
    (hadj : T.Adj (rotW T D0 c a) (rotW T D0 c b)) :
    (b = a + 1 ∧ a + 3 ≤ T.graph.degree (oneRing T D0 c)) ∨
    (a = b + 1 ∧ b + 3 ≤ T.graph.degree (oneRing T D0 c)) := by
  have hd_eq : T.graph.degree (dartW T D0 c).fst = T.graph.degree (oneRing T D0 c) := rfl
  rcases oneRing_no_chord htri hns (dartW T D0 c) (i := a) (j := b)
      (by rw [hd_eq]; omega) (by rw [hd_eq]; omega) hadj with h | h
  · rw [hd_eq, Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inl ⟨h, by omega⟩
  · rw [hd_eq, Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inr ⟨h, by omega⟩

/-- Helper: build `BothSides` contradiction on a 4-cycle `ρ4` from two opposite-side vertices on edge `0`. -/
theorem sep4_contra {T : SphericalMap n} (hNS : NoShortSepCycle T) {ρ4 : ℕ → Fin n}
    (hC4 : Cyc T 4 ρ4) {u1 u2 y1 y2 : Fin n}
    (hu1_off : ¬ OnCyc 4 ρ4 u1) (hu2_off : ¬ OnCyc 4 ρ4 u2)
    (hnx1 : Nx T (ρ4 0) (ρ4 1) u1) (hnx2 : Nx T (ρ4 1) (ρ4 0) u2)
    (ha1 : T.Adj u1 y1) (ha2 : T.Adj u2 y2) : False := by
  classical
  obtain ⟨c, hc⟩ := exists_cycPotential' hC4
  obtain ⟨b, hs1, hs2⟩ := apex_sides hC4 hc 0 hnx1 hnx2 hu1_off hu2_off
  have zb : ∀ b' : ZMod 2, b' = b ∨ b' = b + 1 := by
    intro b'; generalize b = x; revert b' x; decide
  refine hNS 4 ρ4 c hC4 (by omega) hc ?_ (fun h => by omega)
  rcases zb 0 with h0 | h0 <;> rcases zb 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) (by decide)
  · exact ⟨⟨_, _, hu1_off, h0 ▸ hs1, ha1⟩, ⟨_, _, hu2_off, h1 ▸ hs2, ha2⟩⟩
  · exact ⟨⟨_, _, hu2_off, h0 ▸ hs2, ha2⟩, ⟨_, _, hu1_off, h1 ▸ hs1, ha1⟩⟩
  · exact absurd (h0.trans h1.symm) (by decide)

/-- Helper: build `BothSides2` contradiction on a 5-cycle `ρ5` when `u1 ~ v1` (`u1 ≠ v1`) are off `ρ5`
on `u1`'s side of edge `0`, and `u2 ~ v2` (`u2 ≠ v2`) are off `ρ5` on `u2`'s side of edge `0`. -/
theorem sep5_contra {T : SphericalMap n} (hNS : NoShortSepCycle T) {ρ5 : ℕ → Fin n}
    (hC5 : Cyc T 5 ρ5) {u1 v1 u2 v2 : Fin n}
    (hne1 : u1 ≠ v1) (hu1_off : ¬ OnCyc 5 ρ5 u1) (hv1_off : ¬ OnCyc 5 ρ5 v1) (hadj1 : T.Adj u1 v1)
    (hne2 : u2 ≠ v2) (hu2_off : ¬ OnCyc 5 ρ5 u2) (hv2_off : ¬ OnCyc 5 ρ5 v2) (hadj2 : T.Adj u2 v2)
    (hnx1 : Nx T (ρ5 0) (ρ5 1) u1) (hnx2 : Nx T (ρ5 1) (ρ5 0) u2) : False := by
  classical
  obtain ⟨c, hc⟩ := exists_cycPotential' hC5
  obtain ⟨b, hs1, hs2⟩ := apex_sides hC5 hc 0 hnx1 hnx2 hu1_off hu2_off
  have hsv1 : OnSide T c b v1 := side_step_cyc hC5 hc hu1_off hv1_off hadj1 hs1
  have hsv2 : OnSide T c (b + 1) v2 := side_step_cyc hC5 hc hu2_off hv2_off hadj2 hs2
  have zb : ∀ b' : ZMod 2, b' = b ∨ b' = b + 1 := by
    intro b'; generalize b = x; revert b' x; decide
  have hBS2 : BothSides2 T 5 ρ5 c := by
    intro b'
    rcases zb b' with rfl | rfl
    · exact ⟨u1, v1, v1, u1, hne1, hu1_off, hs1, hadj1, hv1_off, hsv1, hadj1.symm⟩
    · exact ⟨u2, v2, v2, u2, hne2, hu2_off, hs2, hadj2, hv2_off, hsv2, hadj2.symm⟩
  exact hNS 5 ρ5 c hC5 (by omega) hc hBS2.both (fun _ => hBS2)

/-- Helper: find a second vertex off `ρ5 = cyc5 v₀ w_i z₁ z₂ w_j` adjacent to `oneRing cMid`,
OR prove `{z₁, z₂}` is a degree-5 bridge at `cMid = (i + 1) % d`! -/
private theorem side_partner_or_deg5_bridge {T : SphericalMap n} (hI6 : Internally6 T)
    (D0 : T.Dart) {i j k1 k2 : ℕ}
    (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (hk1_lo : 2 ≤ k1) (hk1_hi : k1 + 2 ≤ T.graph.degree (oneRing T D0 i))
    (hk2_lo : 2 ≤ k2) (hk2_hi : k2 + 2 ≤ T.graph.degree (oneRing T D0 j))
    (hij : i ≠ j) (_hj1 : j ≠ (i + 1) % T.graph.degree D0.fst)
    (_hi1 : i ≠ (j + 1) % T.graph.degree D0.fst) :
    (∃ c kc, c < T.graph.degree D0.fst ∧ 2 ≤ kc ∧ kc + 3 ≤ T.graph.degree (oneRing T D0 c) ∧
      ((rotW T D0 i k1 = rotW T D0 c kc ∧ rotW T D0 j k2 = rotW T D0 c (kc + 1)) ∨
       (rotW T D0 j k2 = rotW T D0 c kc ∧ rotW T D0 i k1 = rotW T D0 c (kc + 1)))) ∨
    (∃ v, oneRing T D0 ((i + 1) % T.graph.degree D0.fst) ≠ v ∧
      ¬ OnCyc 5 (cyc5 D0.fst (oneRing T D0 i) (rotW T D0 i k1) (rotW T D0 j k2) (oneRing T D0 j)) v ∧
      T.Adj (oneRing T D0 ((i + 1) % T.graph.degree D0.fst)) v) := by
  have htri := hI6.triangulated
  have hns := hI6.noSep
  set d := T.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  set cMid := (i + 1) % d
  have hcMid_lt : cMid < d := Nat.mod_lt _ (by omega)
  set gc := T.graph.degree (oneRing T D0 cMid)
  have hgc5 : 5 ≤ gc := hI6.minDeg (oneRing T D0 cMid)
  let ρ5 := cyc5 D0.fst (oneRing T D0 i) (rotW T D0 i k1) (rotW T D0 j k2) (oneRing T D0 j)
  have use_fan : ∀ ku, 2 ≤ ku → ku + 2 ≤ gc →
      rotW T D0 cMid ku ≠ rotW T D0 i k1 → rotW T D0 cMid ku ≠ rotW T D0 j k2 →
      ∃ v, oneRing T D0 cMid ≠ v ∧ ¬ OnCyc 5 ρ5 v ∧ T.Adj (oneRing T D0 cMid) v := by
    intro ku hlo hhi hnz1 hnz2
    refine ⟨rotW T D0 cMid ku,
      (fan_ne_oneRing htri hns D0 hcMid_lt hcMid_lt hlo hhi).symm, ?_,
      rotW_adj T D0 cMid ku⟩
    rintro ⟨t, ht, hte⟩
    unfold ρ5 cyc5 at hte
    simp only [Nat.mod_eq_of_lt ht] at hte
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact fan_ne_center T D0 cMid ku (by omega) (by omega) hte.symm
    · exact fan_ne_oneRing htri hns D0 hcMid_lt hi hlo hhi hte.symm
    · exact hnz1 hte.symm
    · exact hnz2 hte.symm
    · exact fan_ne_oneRing htri hns D0 hcMid_lt hj hlo hhi hte.symm
  by_cases hj2 : j = (cMid + 1) % d
  · by_cases hs1 : rotW T D0 cMid 2 = rotW T D0 i k1 ∨ rotW T D0 cMid 2 = rotW T D0 j k2
    · by_cases hs2 : rotW T D0 cMid (gc - 2) = rotW T D0 i k1 ∨ rotW T D0 cMid (gc - 2) = rotW T D0 j k2
      · have h2_ne_z2 : rotW T D0 cMid 2 ≠ rotW T D0 j k2 := by
          intro he
          rcases fan_injective_across_sectors hI6 D0 hcMid_lt hj (by omega) (by omega)
              hk2_lo hk2_hi he with ⟨heq_c, _⟩ | ⟨_, hk_eq, _⟩ | ⟨hc_eq, _, _⟩
          · exact absurd (heq_c ▸ hj2) (ne_mod_succ (by omega) hcMid_lt)
          · omega
          · have hloop : (cMid + 2) % d = cMid := by
              rw [add_two_mod_step (by omega) cMid, ← hj2, ← hc_eq]
            exact add_two_mod_ne_self (by omega) hcMid_lt hloop
        have hlast_ne_z1 : rotW T D0 cMid (gc - 2) ≠ rotW T D0 i k1 := by
          intro he
          rcases fan_injective_across_sectors hI6 D0 hcMid_lt hi (by omega) (by omega)
              hk1_lo hk1_hi he with ⟨heq_c, _⟩ | ⟨hi_eq, _, _⟩ | ⟨_, _, hk_eq⟩
          · exact ne_mod_succ (by omega) hi heq_c.symm
          · exact hij (hi_eq.trans hj2.symm)
          · omega
        have hz1_eq : rotW T D0 i k1 = rotW T D0 cMid 2 := by
          rcases hs1 with h | h
          · exact h.symm
          · exact absurd h h2_ne_z2
        have hz2_eq : rotW T D0 j k2 = rotW T D0 cMid (gc - 2) := by
          rcases hs2 with h | h
          · exact absurd h hlast_ne_z1
          · exact h.symm
        by_cases hgc_eq5 : gc = 5
        · left
          refine ⟨cMid, 2, hcMid_lt, by omega, by omega, Or.inl ⟨hz1_eq, ?_⟩⟩
          rw [hz2_eq, show gc - 2 = 3 by omega]
        · right
          refine use_fan 3 (by omega) (by omega) ?_ ?_
          · rw [hz1_eq]; intro he; have := rotW_inj T D0 cMid (by omega) (by omega) he; omega
          · rw [hz2_eq]; intro he; have := rotW_inj T D0 cMid (by omega) (by omega) he; omega
      · push Not at hs2
        exact Or.inr (use_fan (gc - 2) (by omega) (by omega) hs2.1 hs2.2)
    · push Not at hs1
      exact Or.inr (use_fan 2 (by omega) (by omega) hs1.1 hs1.2)
  · right
    set c2 := (cMid + 1) % d
    have hc2_lt : c2 < d := Nat.mod_lt _ (by omega)
    have h_ne_i : c2 ≠ i := by
      intro he
      have hloop : (i + 2) % d = i := by
        rw [add_two_mod_step (by omega) i]; exact he
      exact add_two_mod_ne_self (by omega) hi hloop
    refine ⟨oneRing T D0 c2, ?_, ?_, ?_⟩
    · intro he
      exact ne_mod_succ (by omega) hcMid_lt (oneRing_inj T D0 hcMid_lt hc2_lt he)
    · rintro ⟨t, ht, hte⟩
      unfold cyc5 at hte
      simp only [Nat.mod_eq_of_lt ht] at hte
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact oneRing_ne_center T D0 c2 hte.symm
      · exact h_ne_i (oneRing_inj T D0 hc2_lt hi hte.symm)
      · exact fan_ne_oneRing htri hns D0 hi hc2_lt hk1_lo hk1_hi hte
      · exact fan_ne_oneRing htri hns D0 hj hc2_lt hk2_lo hk2_hi hte
      · exact hj2 (oneRing_inj T D0 hj hc2_lt hte)
    · rw [show oneRing T D0 c2 = oneRing T D0 (cMid + 1) from oneRing_mod T D0 (cMid + 1)]
      exact oneRing_step_adj htri D0 cMid

/-- Helper: verify `Cyc T 4 (cyc4 a b c d)` from the 4 edges and 6 pairwise inequalities. -/
private theorem mk_cyc4 {T : SphericalMap n} {a b c d : Fin n}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hda : T.Adj d a)
    (hne01 : a ≠ b) (hne02 : a ≠ c) (hne03 : a ≠ d)
    (hne12 : b ≠ c) (hne13 : b ≠ d) (hne23 : c ≠ d) :
    Cyc T 4 (cyc4 a b c d) := by
  refine ⟨by omega, fun t => by unfold cyc4; congr 2; simp [Nat.add_mod_right],
    fun t => ?_, fun s t hs ht e => ?_⟩
  · unfold cyc4
    rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h
    · have h' : (t + 1) % 4 = 1 := by omega
      simp only [h, h']; exact hab
    · have h' : (t + 1) % 4 = 2 := by omega
      simp only [h, h']; exact hbc
    · have h' : (t + 1) % 4 = 3 := by omega
      simp only [h, h']; exact hcd
    · have h' : (t + 1) % 4 = 0 := by omega
      simp only [h, h']; exact hda
  · unfold cyc4 at e
    simp only [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at e
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp_all

/-- Helper: verify `Cyc T 5 (cyc5 a b c d f)` from the 5 edges and 10 pairwise inequalities. -/
private theorem mk_cyc5 {T : SphericalMap n} {a b c d f : Fin n}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) (hdf : T.Adj d f) (hfa : T.Adj f a)
    (hne01 : a ≠ b) (hne02 : a ≠ c) (hne03 : a ≠ d) (hne04 : a ≠ f)
    (hne12 : b ≠ c) (hne13 : b ≠ d) (hne14 : b ≠ f)
    (hne23 : c ≠ d) (hne24 : c ≠ f) (hne34 : d ≠ f) :
    Cyc T 5 (cyc5 a b c d f) := by
  refine ⟨by omega, fun t => by unfold cyc5; congr 2; simp [Nat.add_mod_right],
    fun t => ?_, fun s t hs ht e => ?_⟩
  · unfold cyc5
    rcases (show t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 by omega) with
      h | h | h | h | h
    · have h' : (t + 1) % 5 = 1 := by omega
      simp only [h, h']; exact hab
    · have h' : (t + 1) % 5 = 2 := by omega
      simp only [h, h']; exact hbc
    · have h' : (t + 1) % 5 = 3 := by omega
      simp only [h, h']; exact hcd
    · have h' : (t + 1) % 5 = 4 := by omega
      simp only [h, h']; exact hdf
    · have h' : (t + 1) % 5 = 0 := by omega
      simp only [h, h']; exact hfa
  · unfold cyc5 at e
    simp only [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at e
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all

/-- **Theorem 2.4 (`fan_chord_characterization`)**:
In any `Internally6` triangulation `T`, two 2-ring fan vertices `z₁ = rotW T D0 i k₁` and
`z₂ = rotW T D0 j k₂` (`2 ≤ k₁ ≤ deg(w_i) - 2`, `2 ≤ k₂ ≤ deg(w_j) - 2`) are adjacent in `T`
iff they appear consecutively `(kc, kc + 1)` in `rotW T D0 c` for some sector `c < deg(v₀)`. -/
theorem fan_chord_characterization {T : SphericalMap n} (hI6 : Internally6 T)
    (D0 : T.Dart) {i j k1 k2 : ℕ}
    (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (hk1_lo : 2 ≤ k1) (hk1_hi : k1 + 2 ≤ T.graph.degree (oneRing T D0 i))
    (hk2_lo : 2 ≤ k2) (hk2_hi : k2 + 2 ≤ T.graph.degree (oneRing T D0 j))
    (hadj : T.Adj (rotW T D0 i k1) (rotW T D0 j k2)) :
    ∃ c kc, c < T.graph.degree D0.fst ∧ 2 ≤ kc ∧ kc + 3 ≤ T.graph.degree (oneRing T D0 c) ∧
      ((rotW T D0 i k1 = rotW T D0 c kc ∧ rotW T D0 j k2 = rotW T D0 c (kc + 1)) ∨
       (rotW T D0 j k2 = rotW T D0 c kc ∧ rotW T D0 i k1 = rotW T D0 c (kc + 1))) := by
  classical
  have htri := hI6.triangulated
  have hns := hI6.noSep
  have hNS := hI6.noShortSep
  set d := T.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  have hz12_ne : rotW T D0 i k1 ≠ rotW T D0 j k2 := hadj.ne
  by_cases hij : i = j
  · subst hij
    rcases fan_same_sector_chord htri hns D0 hk1_lo hk1_hi hk2_lo hk2_hi hadj with
      ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · exact ⟨i, k1, hi, hk1_lo, h3, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, k2, hi, hk2_lo, h3, Or.inr ⟨rfl, rfl⟩⟩
  by_cases hj1 : j = (i + 1) % d
  · set s_i := rotW T D0 i (T.graph.degree (oneRing T D0 i) - 2)
    have hsi_eq_j2 : rotW T D0 j 2 = s_i := by
      rw [hj1]; exact rotW_shared_apex htri D0 i (by omega) (by omega)
    by_cases hz1_si : rotW T D0 i k1 = s_i
    · have hadj' : T.Adj (rotW T D0 j 2) (rotW T D0 j k2) := by
        rwa [hsi_eq_j2, ← hz1_si]
      rcases fan_same_sector_chord htri hns D0 (by omega)
          (by have := hI6.minDeg (oneRing T D0 j); omega) hk2_lo hk2_hi hadj' with ⟨hk, h3⟩ | ⟨hk, h3⟩
      · exact ⟨j, 2, hj, by omega, h3, Or.inl ⟨hz1_si.trans hsi_eq_j2.symm, congrArg (rotW T D0 j) hk⟩⟩
      · omega
    by_cases hz2_si : rotW T D0 j k2 = s_i
    · have hadj' : T.Adj (rotW T D0 i k1) s_i := by rwa [← hz2_si]
      rcases fan_same_sector_chord htri hns D0 hk1_lo hk1_hi (by omega) (by omega) hadj' with
        ⟨hk, h3⟩ | ⟨hk, h3⟩
      · exact ⟨i, k1, hi, hk1_lo, h3, Or.inl ⟨rfl, hz2_si.trans (congrArg (rotW T D0 i) hk)⟩⟩
      · omega
    · exfalso
      let ρ4 : ℕ → Fin n := cyc4 (oneRing T D0 i) (oneRing T D0 j) (rotW T D0 j k2) (rotW T D0 i k1)
      have hne_ij : oneRing T D0 i ≠ oneRing T D0 j := fun e => hij (oneRing_inj T D0 hi hj e)
      have hC4 : Cyc T 4 ρ4 := mk_cyc4
        (by rw [hj1, oneRing_mod]; exact oneRing_step_adj htri D0 i)
        (rotW_adj T D0 j k2) hadj.symm (rotW_adj T D0 i k1).symm
        hne_ij
        (fan_ne_oneRing htri hns D0 hj hi hk2_lo hk2_hi).symm
        (fan_ne_oneRing htri hns D0 hi hi hk1_lo hk1_hi).symm
        (fan_ne_oneRing htri hns D0 hj hj hk2_lo hk2_hi).symm
        (fan_ne_oneRing htri hns D0 hi hj hk1_lo hk1_hi).symm
        hz12_ne.symm
      have hv0_off : ¬ OnCyc 4 ρ4 D0.fst := by
        rintro ⟨t, ht, hte⟩
        unfold ρ4 cyc4 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
        · exact oneRing_ne_center T D0 i hte
        · exact oneRing_ne_center T D0 j hte
        · exact fan_ne_center T D0 j k2 (by omega) (by omega) hte
        · exact fan_ne_center T D0 i k1 (by omega) (by omega) hte
      have hsi_off : ¬ OnCyc 4 ρ4 s_i := by
        rintro ⟨t, ht, hte⟩
        unfold ρ4 cyc4 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
        · exact fan_ne_oneRing htri hns D0 hi hi (by omega) (by omega) hte.symm
        · exact fan_ne_oneRing htri hns D0 hi hj (by omega) (by omega) hte.symm
        · exact hz2_si hte
        · exact hz1_si hte
      have hnx1 : Nx T (ρ4 0) (ρ4 1) D0.fst := by
        show Nx T (oneRing T D0 i) (oneRing T D0 j) D0.fst
        rw [hj1, oneRing_mod]; exact oneRing_nx_fwd htri D0 i
      have hnx2 : Nx T (ρ4 1) (ρ4 0) s_i := by
        show Nx T (oneRing T D0 j) (oneRing T D0 i) s_i
        have h1_j : rotW T D0 j 1 = oneRing T D0 i := by
          rw [hj1, rotW_one htri D0 ((i + 1) % d) (by omega)]
          change oneRing T D0 (((i + 1) % d + d - 1) % d) = _
          rw [mod_succ_pred (by omega) i, oneRing_mod]
        have := rotW_nx T D0 j 1
        rwa [h1_j, hsi_eq_j2] at this
      exact sep4_contra hNS hC4 hv0_off hsi_off hnx1 hnx2
        (oneRing_adj_center T D0 i) (rotW_adj T D0 i _).symm
  by_cases hi1 : i = (j + 1) % d
  · set s_j := rotW T D0 j (T.graph.degree (oneRing T D0 j) - 2)
    have hsj_eq_i2 : rotW T D0 i 2 = s_j := by
      rw [hi1]; exact rotW_shared_apex htri D0 j (by omega) (by omega)
    by_cases hz2_sj : rotW T D0 j k2 = s_j
    · have hadj' : T.Adj (rotW T D0 i 2) (rotW T D0 i k1) := by
        rw [hsj_eq_i2, ← hz2_sj]; exact hadj.symm
      rcases fan_same_sector_chord htri hns D0 (by omega)
          (by have := hI6.minDeg (oneRing T D0 i); omega) hk1_lo hk1_hi hadj' with ⟨hk, h3⟩ | ⟨hk, h3⟩
      · exact ⟨i, 2, hi, by omega, h3, Or.inr ⟨hz2_sj.trans hsj_eq_i2.symm, congrArg (rotW T D0 i) hk⟩⟩
      · omega
    by_cases hz1_sj : rotW T D0 i k1 = s_j
    · have hadj' : T.Adj (rotW T D0 j k2) s_j := by rw [← hz1_sj]; exact hadj.symm
      rcases fan_same_sector_chord htri hns D0 hk2_lo hk2_hi (by omega) (by omega) hadj' with
        ⟨hk, h3⟩ | ⟨hk, h3⟩
      · exact ⟨j, k2, hj, hk2_lo, h3, Or.inr ⟨rfl, hz1_sj.trans (congrArg (rotW T D0 j) hk)⟩⟩
      · omega
    · exfalso
      let ρ4 : ℕ → Fin n := cyc4 (oneRing T D0 j) (oneRing T D0 i) (rotW T D0 i k1) (rotW T D0 j k2)
      have hne_ji : oneRing T D0 j ≠ oneRing T D0 i := fun e => hij (oneRing_inj T D0 hi hj e.symm)
      have hC4 : Cyc T 4 ρ4 := mk_cyc4
        (by rw [hi1, oneRing_mod]; exact oneRing_step_adj htri D0 j)
        (rotW_adj T D0 i k1) hadj (rotW_adj T D0 j k2).symm
        hne_ji
        (fan_ne_oneRing htri hns D0 hi hj hk1_lo hk1_hi).symm
        (fan_ne_oneRing htri hns D0 hj hj hk2_lo hk2_hi).symm
        (fan_ne_oneRing htri hns D0 hi hi hk1_lo hk1_hi).symm
        (fan_ne_oneRing htri hns D0 hj hi hk2_lo hk2_hi).symm
        hz12_ne
      have hv0_off : ¬ OnCyc 4 ρ4 D0.fst := by
        rintro ⟨t, ht, hte⟩
        unfold ρ4 cyc4 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
        · exact oneRing_ne_center T D0 j hte
        · exact oneRing_ne_center T D0 i hte
        · exact fan_ne_center T D0 i k1 (by omega) (by omega) hte
        · exact fan_ne_center T D0 j k2 (by omega) (by omega) hte
      have hsj_off : ¬ OnCyc 4 ρ4 s_j := by
        rintro ⟨t, ht, hte⟩
        unfold ρ4 cyc4 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
        · exact fan_ne_oneRing htri hns D0 hj hj (by omega) (by omega) hte.symm
        · exact fan_ne_oneRing htri hns D0 hj hi (by omega) (by omega) hte.symm
        · exact hz1_sj hte
        · exact hz2_sj hte
      have hnx1 : Nx T (ρ4 0) (ρ4 1) D0.fst := by
        show Nx T (oneRing T D0 j) (oneRing T D0 i) D0.fst
        rw [hi1, oneRing_mod]; exact oneRing_nx_fwd htri D0 j
      have hnx2 : Nx T (ρ4 1) (ρ4 0) s_j := by
        show Nx T (oneRing T D0 i) (oneRing T D0 j) s_j
        have h1_i : rotW T D0 i 1 = oneRing T D0 j := by
          rw [hi1, rotW_one htri D0 ((j + 1) % d) (by omega)]
          change oneRing T D0 (((j + 1) % d + d - 1) % d) = _
          rw [mod_succ_pred (by omega) j, oneRing_mod]
        have := rotW_nx T D0 i 1
        rwa [h1_i, hsj_eq_i2] at this
      exact sep4_contra hNS hC4 hv0_off hsj_off hnx1 hnx2
        (oneRing_adj_center T D0 j) (rotW_adj T D0 j _).symm
  · -- Non-consecutive sectors: 5-cycle `[v₀, w_i, z₁, z₂, w_j]`!
    rcases side_partner_or_deg5_bridge hI6 D0 hi hj hk1_lo hk1_hi hk2_lo hk2_hi hij hj1 hi1 with
      hBridge | ⟨vNext, hneNext, hvNext_off, hadjNext⟩
    · exact hBridge
    rcases side_partner_or_deg5_bridge hI6 D0 hj hi hk2_lo hk2_hi hk1_lo hk1_hi (Ne.symm hij) hi1 hj1 with
      ⟨c, kc, hc, hlo, hhi, hpair⟩ | ⟨vJNext, hneJNext, hvJNext_off_ji, hadjJNext⟩
    · exact ⟨c, kc, hc, hlo, hhi, Or.symm hpair⟩
    exfalso
    let ρ5 : ℕ → Fin n := cyc5 D0.fst (oneRing T D0 i) (rotW T D0 i k1) (rotW T D0 j k2) (oneRing T D0 j)
    have hne_ij : oneRing T D0 i ≠ oneRing T D0 j := fun e => hij (oneRing_inj T D0 hi hj e)
    have hC5 : Cyc T 5 ρ5 := mk_cyc5
      (oneRing_adj_center T D0 i) (rotW_adj T D0 i k1) hadj
      (rotW_adj T D0 j k2).symm (oneRing_adj_center T D0 j).symm
      (oneRing_ne_center T D0 i).symm
      (fan_ne_center T D0 i k1 (by omega) (by omega)).symm
      (fan_ne_center T D0 j k2 (by omega) (by omega)).symm
      (oneRing_ne_center T D0 j).symm
      (fan_ne_oneRing htri hns D0 hi hi hk1_lo hk1_hi).symm
      (fan_ne_oneRing htri hns D0 hj hi hk2_lo hk2_hi).symm
      hne_ij
      hz12_ne
      (fan_ne_oneRing htri hns D0 hi hj hk1_lo hk1_hi)
      (fan_ne_oneRing htri hns D0 hj hj hk2_lo hk2_hi)
    have hwNext_off : ¬ OnCyc 5 ρ5 (oneRing T D0 ((i + 1) % d)) := by
      rintro ⟨t, ht, hte⟩
      unfold ρ5 cyc5 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact oneRing_ne_center T D0 _ hte.symm
      · exact ne_mod_succ (by omega) hi (oneRing_inj T D0 hi (Nat.mod_lt _ (by omega)) hte)
      · exact fan_ne_oneRing htri hns D0 hi (Nat.mod_lt _ (by omega)) hk1_lo hk1_hi hte
      · exact fan_ne_oneRing htri hns D0 hj (Nat.mod_lt _ (by omega)) hk2_lo hk2_hi hte
      · exact hj1 (oneRing_inj T D0 hj (Nat.mod_lt _ (by omega)) hte)
    have hwPrev_off : ¬ OnCyc 5 ρ5 (oneRing T D0 ((i + d - 1) % d)) := by
      rintro ⟨t, ht, hte⟩
      unfold ρ5 cyc5 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
      have hip_lt : (i + d - 1) % d < d := Nat.mod_lt _ (by omega)
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact oneRing_ne_center T D0 _ hte.symm
      · exact ne_mod_pred (by omega) hi (oneRing_inj T D0 hi hip_lt hte)
      · exact fan_ne_oneRing htri hns D0 hi hip_lt hk1_lo hk1_hi hte
      · exact fan_ne_oneRing htri hns D0 hj hip_lt hk2_lo hk2_hi hte
      · have hj_eq := oneRing_inj T D0 hj hip_lt hte
        apply hi1
        rw [hj_eq, mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
    have hnx1 : Nx T (ρ5 0) (ρ5 1) (oneRing T D0 ((i + 1) % d)) := by
      show Nx T D0.fst (oneRing T D0 i) (oneRing T D0 ((i + 1) % T.graph.degree D0.fst))
      rw [oneRing_mod]; exact oneRing_nx T D0 i
    have hnx2 : Nx T (ρ5 1) (ρ5 0) (oneRing T D0 ((i + d - 1) % d)) := by
      show Nx T (oneRing T D0 i) D0.fst
        (oneRing T D0 ((i + T.graph.degree D0.fst - 1) % T.graph.degree D0.fst))
      rw [← rotW_one htri D0 i (by omega), ← rotW_zero T D0 i]
      exact rotW_nx T D0 i 0
    by_cases hprev2 : (j + 1) % d = (i + d - 1) % d
    · have hvJNext_off : ¬ OnCyc 5 ρ5 vJNext := by
        rintro ⟨t, ht, hte⟩
        apply hvJNext_off_ji
        unfold ρ5 cyc5 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, hte⟩
        · exact ⟨4, by omega, hte⟩
        · exact ⟨3, by omega, hte⟩
        · exact ⟨2, by omega, hte⟩
        · exact ⟨1, by omega, hte⟩
      change oneRing T D0 ((j + 1) % d) ≠ vJNext at hneJNext
      change T.Adj (oneRing T D0 ((j + 1) % d)) vJNext at hadjJNext
      rw [hprev2] at hneJNext hadjJNext
      exact sep5_contra hNS hC5 hneNext hwNext_off hvNext_off hadjNext
        hneJNext hwPrev_off hvJNext_off hadjJNext hnx1 hnx2
    · set ip := (i + d - 1) % d
      set ip2 := (ip + d - 1) % d
      have hip_lt : ip < d := Nat.mod_lt _ (by omega)
      have hip2_lt : ip2 < d := Nat.mod_lt _ (by omega)
      have hip2_succ : (ip2 + 1) % d = ip := by
        rw [mod_pred_succ (by omega) ip, Nat.mod_eq_of_lt hip_lt]
      have hwPrev_ne2 : oneRing T D0 ip ≠ oneRing T D0 ip2 := by
        intro he
        exact ne_mod_pred (by omega) hip_lt (oneRing_inj T D0 hip_lt hip2_lt he)
      have hwPrev2_off : ¬ OnCyc 5 ρ5 (oneRing T D0 ip2) := by
        rintro ⟨t, ht, hte⟩
        unfold ρ5 cyc5 at hte; simp only [Nat.mod_eq_of_lt ht] at hte
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact oneRing_ne_center T D0 _ hte.symm
        · have hi_eq := oneRing_inj T D0 hi hip2_lt hte
          have h2 : (ip + 1) % d = i := by rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
          have hloop : (ip2 + 2) % d = ip2 := by
            rw [add_two_mod_step (by omega) ip2, hip2_succ, h2, hi_eq]
          exact add_two_mod_ne_self (by omega) hip2_lt hloop
        · exact fan_ne_oneRing htri hns D0 hi hip2_lt hk1_lo hk1_hi hte
        · exact fan_ne_oneRing htri hns D0 hj hip2_lt hk2_lo hk2_hi hte
        · have hj_eq := oneRing_inj T D0 hj hip2_lt hte
          apply hprev2
          rw [hj_eq, hip2_succ]
      have hadjPrev : T.Adj (oneRing T D0 ip) (oneRing T D0 ip2) := by
        have := oneRing_step_adj htri D0 ip2
        rw [← oneRing_mod T D0 (ip2 + 1), hip2_succ] at this
        exact this.symm
      exact sep5_contra hNS hC5 hneNext hwNext_off hvNext_off hadjNext
        hwPrev_ne2 hwPrev_off hwPrev2_off hadjPrev hnx1 hnx2

end Window2BallRigidity
end

#print axioms Window2BallRigidity.fan_chord_characterization
