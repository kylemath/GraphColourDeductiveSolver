import TangleCore

/-!
# Window2BallRigidity: Exact 2-Ball Injectivity & Induced-Chord Rigidity in `Internally6` Maps

Proves the local-to-global 2-ball immersion foundation (Job 26 step (iii) / `B8` `inj.py`) for any
internally 6-connected spherical triangulation `T : SphericalMap n` (`ClaimGlue.Internally6 T`):

1. **1-Ring Rigidity (`oneRing`)**: Around any vertex `v₀` of degree `d ≥ 5`, the 1-ring cycle
   `w₀, …, w_{d-1}` read off `T.rotation.next` has pairwise distinct vertices `≠ v₀` and zero
   chords (`T.Adj w_i w_j → j = (i + 1) % d ∨ i = (j + 1) % d`).
2. **2-Ring Fan Disjointness & Injectivity (`rotW`)**: For every `i < d` and interior fan index
   `2 ≤ k ≤ deg(w_i) - 2`, `rotW T D0 i k` is distinct from `v₀`, distinct from all `w_j`, and
   injective across all sectors `(i, k)` up to the unique shared facial apex
   `rotW T D0 ((i + 1) % d) 2 = rotW T D0 i (deg(w_i) - 2)` on edge `(w_i, w_{i+1})`.
3. **2-Ring Induced-Chord Rigidity (`fan_chord_characterization`)**: Two distinct 2-ring vertices
   `z₁, z₂` are adjacent in `T` only if they are consecutive in the same `w_i`-fan, or across a
   degree-5 1-ring bridge (`deg(w_{i+1}) = 5` where `s_i` and `s_{i+1}` are consecutive in `w_{i+1}`).
-/

noncomputable section

namespace Window2BallRigidity

open SimpleGraph SimpleGraph.SphericalMap RotationSystem
open SphericalTriangulation
open SimpleGraph.SphericalMap.ClaimGlue (Internally6 NoShortSepCycle)

variable {n : ℕ}

/-! ## 0. Modular Arithmetic Helpers -/

theorem mod_succ_pred {d : ℕ} (hd : 0 < d) (i : ℕ) :
    ((i + 1) % d + d - 1) % d = i % d := by
  have hi := Nat.mod_lt i hd
  by_cases h : i % d + 1 < d
  · have hm : (i + 1) % d = i % d + 1 := by
      rcases (show d = 1 ∨ 1 < d by omega) with rfl | hd2
      · omega
      · rw [Nat.add_mod, Nat.mod_eq_of_lt hd2, Nat.mod_eq_of_lt h]
    rw [hm, show i % d + 1 + d - 1 = i % d + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmax : i % d + 1 = d := by omega
    have hm : (i + 1) % d = 0 := by
      rcases (show d = 1 ∨ 1 < d by omega) with rfl | hd2
      · exact Nat.mod_one _
      · rw [Nat.add_mod, Nat.mod_eq_of_lt hd2, hmax, Nat.mod_self]
    rw [hm, show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    omega

theorem mod_pred_succ {d : ℕ} (hd : 0 < d) (i : ℕ) :
    ((i + d - 1) % d + 1) % d = i % d := by
  have hi := Nat.mod_lt i hd
  have h1 : (i + d - 1) % d = (i % d + d - 1) % d := by
    conv_lhs => rw [← Nat.mod_add_div i d]
    have he : i % d + d * (i / d) + d - 1 = (i % d + d - 1) + d * (i / d) := by omega
    rw [he, Nat.add_mul_mod_self_left]
  rw [h1]
  by_cases h0 : i % d = 0
  · have hm : (i % d + d - 1) % d = d - 1 := by
      rw [h0, show 0 + d - 1 = d - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, show d - 1 + 1 = d by omega, Nat.mod_self, h0]
  · have hm : (i % d + d - 1) % d = i % d - 1 := by
      rw [show i % d + d - 1 = (i % d - 1) + d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, show i % d - 1 + 1 = i % d by omega, Nat.mod_eq_of_lt hi]

theorem ne_mod_succ {d i : ℕ} (hd : 1 < d) (hi : i < d) : i ≠ (i + 1) % d := by
  by_cases h : i + 1 < d
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i + 1 = d by omega, Nat.mod_self]; omega

theorem ne_mod_pred {d i : ℕ} (hd : 1 < d) (hi : i < d) : i ≠ (i + d - 1) % d := by
  intro heq
  have h := congrArg (fun x => (x + 1) % d) heq
  change (i + 1) % d = ((i + d - 1) % d + 1) % d at h
  rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi] at h
  exact ne_mod_succ hd hi h.symm

/-! ## 1. 1-Ring Geometry (`oneRing`) -/

/-- Period and injectivity of `M.rotation.next` around `D.fst`. -/
theorem orbitN {M : SphericalMap n} {v : Fin n} {d : ℕ} (hv : M.graph.degree v = d)
    (D : M.Dart) (hd : D.fst = v) :
    (⇑M.rotation.next)^[d] D = D ∧
    (∀ i j : ℕ, i < d → j < d →
      (⇑M.rotation.next)^[i] D = (⇑M.rotation.next)^[j] D → i = j) := by
  classical
  subst hd
  let R := M.rotation
  let σ := R.neighborRotation D.fst
  let w : M.graph.neighborSet D.fst := ⟨D.snd, D.adj⟩
  have hdw : M.graph.dartOfNeighborSet D.fst w = D := rfl
  have hsemi : Function.Semiconj (M.graph.dartOfNeighborSet D.fst) σ R.next :=
    R.neighbor_rotation_dart D.fst
  have hit : ∀ k, (⇑R.next)^[k] D = M.graph.dartOfNeighborSet D.fst (σ^[k] w) := fun k => by
    have := hsemi.iterate_right k w
    rw [hdw] at this
    exact this.symm
  have hp : Function.minimalPeriod σ w = d := by
    rw [R.neighbor_period_eq_degree, hv]
  refine ⟨?_, ?_⟩
  · rw [hit, ← hp, Function.iterate_minimalPeriod, hdw]
  · intro i j hi hj hij
    rw [hit, hit] at hij
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [hp]; exact hi) (by rw [hp]; exact hj)
      (M.graph.dartOfNeighborSet_injective _ hij)

theorem iterate_period_mul {α : Type*} {f : α → α} {d : ℕ} {x : α} (hp : f^[d] x = x) :
    ∀ q : ℕ, f^[d * q] x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, Function.iterate_add_apply, hp, iterate_period_mul hp q]

theorem iterate_mod_period {α : Type*} {f : α → α} {d : ℕ} {x : α} (hp : f^[d] x = x) (k : ℕ) :
    f^[k % d] x = f^[k] x := by
  conv_rhs => rw [← Nat.mod_add_div k d]
  rw [Function.iterate_add_apply, iterate_period_mul hp]

/-- The `i`-th 1-ring neighbor around `D0.fst` (`d = T.graph.degree D0.fst`). -/
def oneRing (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) : Fin n :=
  ((⇑T.rotation.next)^[i % T.graph.degree D0.fst] D0).snd

theorem oneRing_eq_iter (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    oneRing T D0 i = ((⇑T.rotation.next)^[i] D0).snd := by
  obtain ⟨hp, _⟩ := orbitN (v := D0.fst) (d := T.graph.degree D0.fst) rfl D0 rfl
  simp only [oneRing, iterate_mod_period hp]

theorem oneRing_per (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    oneRing T D0 (i + T.graph.degree D0.fst) = oneRing T D0 i := by
  simp [oneRing, Nat.add_mod_right]

theorem oneRing_mod (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    oneRing T D0 (i % T.graph.degree D0.fst) = oneRing T D0 i := by
  simp [oneRing]

theorem oneRing_adj_center (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    T.Adj D0.fst (oneRing T D0 i) := by
  rw [oneRing_eq_iter]
  have h := ((⇑T.rotation.next)^[i] D0).adj
  rwa [iterate_next_fst T i D0] at h

theorem oneRing_ne_center (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    oneRing T D0 i ≠ D0.fst :=
  (oneRing_adj_center T D0 i).ne.symm

theorem oneRing_dart_iter (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    (⇑T.rotation.next)^[i] D0 = ⟨(D0.fst, oneRing T D0 i), oneRing_adj_center T D0 i⟩ := by
  apply Dart.ext; apply Prod.ext
  · exact iterate_next_fst T i D0
  · exact (oneRing_eq_iter T D0 i).symm

theorem oneRing_nx (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    Nx T D0.fst (oneRing T D0 i) (oneRing T D0 (i + 1)) := by
  refine ⟨oneRing_adj_center T D0 i, ?_⟩
  rw [← oneRing_dart_iter T D0 i, ← Function.iterate_succ_apply' (⇑T.rotation.next) i]
  exact (oneRing_eq_iter T D0 (i + 1)).symm

theorem oneRing_inj (T : SphericalMap n) (D0 : T.Dart) {i j : ℕ}
    (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (heq : oneRing T D0 i = oneRing T D0 j) : i = j := by
  obtain ⟨_, hinj⟩ := orbitN (v := D0.fst) (d := T.graph.degree D0.fst) rfl D0 rfl
  apply hinj i j hi hj
  rw [oneRing_dart_iter, oneRing_dart_iter]
  apply Dart.ext; apply Prod.ext
  · rfl
  · exact heq

theorem oneRing_nx_fwd {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ) :
    Nx T (oneRing T D0 i) (oneRing T D0 (i + 1)) D0.fst :=
  (nx_tri htri (oneRing_nx T D0 i)).2

theorem oneRing_nx_bwd {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ) :
    Nx T (oneRing T D0 (i + 1)) D0.fst (oneRing T D0 i) :=
  (nx_tri htri (oneRing_nx T D0 i)).1

theorem oneRing_step_adj {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ) :
    T.Adj (oneRing T D0 i) (oneRing T D0 (i + 1)) :=
  nx_adj_left (oneRing_nx_fwd htri D0 i)

/-- **1-Ring Chord Exclusion**: in a `NoSep` triangulation, two 1-ring neighbors `w_i, w_j`
are adjacent iff they are consecutive modulo `d = deg(v₀)`. -/
theorem oneRing_no_chord {T : SphericalMap n} (htri : T.Triangulated) (hns : NoSep T)
    (D0 : T.Dart) {i j : ℕ} (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (hadj : T.Adj (oneRing T D0 i) (oneRing T D0 j)) :
    j = (i + 1) % T.graph.degree D0.fst ∨ i = (j + 1) % T.graph.degree D0.fst := by
  have hd : 0 < T.graph.degree D0.fst := by omega
  rcases hns D0.fst (oneRing T D0 i) (oneRing T D0 j)
    (oneRing_adj_center T D0 i) hadj (oneRing_adj_center T D0 j).symm with h | h
  · have hn : Nx T D0.fst (oneRing T D0 j) (oneRing T D0 i) := (nx_tri htri h).2
    have heq := nx_func hn (oneRing_nx T D0 j)
    rw [← oneRing_mod T D0 (j + 1)] at heq
    exact Or.inr (oneRing_inj T D0 hi (Nat.mod_lt _ hd) heq)
  · have heq := nx_func h (oneRing_nx T D0 i)
    rw [← oneRing_mod T D0 (i + 1)] at heq
    exact Or.inl (oneRing_inj T D0 hj (Nat.mod_lt _ hd) heq)

/-! ## 2. 2-Ring Fan Geometry (`rotW`) Around Each 1-Ring Vertex `w_i` -/

/-- Anchor dart `(w_i, v₀)` at the `i`-th 1-ring vertex `w_i`. -/
def dartW (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) : T.Dart :=
  ⟨(oneRing T D0 i, D0.fst), (oneRing_adj_center T D0 i).symm⟩

/-- `k`-th neighbor in the rotation of `T` around `w_i = oneRing T D0 i`, anchored at `v₀` (`k = 0`). -/
def rotW (T : SphericalMap n) (D0 : T.Dart) (i k : ℕ) : Fin n :=
  oneRing T (dartW T D0 i) k

theorem rotW_zero (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) :
    rotW T D0 i 0 = D0.fst := by
  simp [rotW, oneRing, dartW]

theorem rotW_adj (T : SphericalMap n) (D0 : T.Dart) (i k : ℕ) :
    T.Adj (oneRing T D0 i) (rotW T D0 i k) :=
  oneRing_adj_center T (dartW T D0 i) k

theorem rotW_nx (T : SphericalMap n) (D0 : T.Dart) (i k : ℕ) :
    Nx T (oneRing T D0 i) (rotW T D0 i k) (rotW T D0 i (k + 1)) :=
  oneRing_nx T (dartW T D0 i) k

theorem rotW_inj (T : SphericalMap n) (D0 : T.Dart) (i : ℕ) {k1 k2 : ℕ}
    (h1 : k1 < T.graph.degree (oneRing T D0 i))
    (h2 : k2 < T.graph.degree (oneRing T D0 i))
    (heq : rotW T D0 i k1 = rotW T D0 i k2) : k1 = k2 :=
  oneRing_inj T (dartW T D0 i) h1 h2 heq

theorem rotW_one {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ)
    (hd : 0 < T.graph.degree D0.fst) :
    rotW T D0 i 1 = oneRing T D0 ((i + T.graph.degree D0.fst - 1) % T.graph.degree D0.fst) := by
  set d := T.graph.degree D0.fst
  set ip := (i + d - 1) % d
  have hip1 : oneRing T D0 (ip + 1) = oneRing T D0 i := by
    rw [← oneRing_mod T D0 (ip + 1), ← oneRing_mod T D0 i]
    congr 1
    exact mod_pred_succ hd i
  have hnx : Nx T (oneRing T D0 i) D0.fst (oneRing T D0 ip) := by
    have := oneRing_nx_bwd htri D0 ip
    rwa [hip1] at this
  have hnx0 : Nx T (oneRing T D0 i) D0.fst (rotW T D0 i 1) := by
    have := rotW_nx T D0 i 0
    rwa [rotW_zero] at this
  exact nx_func hnx0 hnx

theorem rotW_last {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ)
    (hgi : 2 ≤ T.graph.degree (oneRing T D0 i)) :
    rotW T D0 i (T.graph.degree (oneRing T D0 i) - 1) =
      oneRing T D0 ((i + 1) % T.graph.degree D0.fst) := by
  set gi := T.graph.degree (oneRing T D0 i)
  have hnx1 : Nx T (oneRing T D0 i) (rotW T D0 i (gi - 1)) D0.fst := by
    have h := rotW_nx T D0 i (gi - 1)
    have hwrap : rotW T D0 i (gi - 1 + 1) = D0.fst := by
      rw [show gi - 1 + 1 = 0 + gi by omega]
      have hp := oneRing_per T (dartW T D0 i) 0
      change rotW T D0 i (0 + T.graph.degree (dartW T D0 i).fst) = _ at hp
      exact hp.trans (rotW_zero T D0 i)
    rwa [hwrap] at h
  have hnx2 : Nx T (oneRing T D0 i) (oneRing T D0 ((i + 1) % T.graph.degree D0.fst)) D0.fst := by
    rw [oneRing_mod]
    exact oneRing_nx_fwd htri D0 i
  exact nx_inj hnx1 hnx2

/-- Shared 2-ring apex consistency: `rotW` slot `2` at `w_{(i+1)%d}` equals slot `deg(w_i) - 2` at `w_i`. -/
theorem rotW_shared_apex {T : SphericalMap n} (htri : T.Triangulated) (D0 : T.Dart) (i : ℕ)
    (hd : 0 < T.graph.degree D0.fst)
    (hgi : 3 ≤ T.graph.degree (oneRing T D0 i)) :
    rotW T D0 ((i + 1) % T.graph.degree D0.fst) 2 =
      rotW T D0 i (T.graph.degree (oneRing T D0 i) - 2) := by
  set d := T.graph.degree D0.fst
  set gi := T.graph.degree (oneRing T D0 i)
  set i1 := (i + 1) % d
  have hnx_i : Nx T (oneRing T D0 i) (rotW T D0 i (gi - 2)) (oneRing T D0 i1) := by
    have h := rotW_nx T D0 i (gi - 2)
    rw [show gi - 2 + 1 = gi - 1 by omega, rotW_last htri D0 i (by omega)] at h
    exact h
  have htri_i : Nx T (oneRing T D0 i1) (oneRing T D0 i) (rotW T D0 i (gi - 2)) :=
    (nx_tri htri hnx_i).1
  have h1_i1 : rotW T D0 i1 1 = oneRing T D0 i := by
    rw [rotW_one htri D0 i1 hd]
    have hm : (i1 + d - 1) % d = i % d := mod_succ_pred hd i
    change oneRing T D0 ((i1 + d - 1) % d) = _
    rw [hm, oneRing_mod]
  have hnx_i1 : Nx T (oneRing T D0 i1) (oneRing T D0 i) (rotW T D0 i1 2) := by
    have h := rotW_nx T D0 i1 1
    rwa [h1_i1] at h
  exact nx_func hnx_i1 htri_i

/-- No 2-ring interior fan vertex (`1 ≤ k < deg(w_i)`) equals the center `v₀`. -/
theorem fan_ne_center (T : SphericalMap n) (D0 : T.Dart) (i k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k < T.graph.degree (oneRing T D0 i)) :
    rotW T D0 i k ≠ D0.fst := by
  intro heq
  rw [← rotW_zero T D0 i] at heq
  have := rotW_inj T D0 i hk2 (by omega) heq
  omega

/-- **Lemma 2.2**: No 2-ring interior fan vertex (`2 ≤ k ≤ deg(w_i) - 2`) equals ANY 1-ring vertex `w_j`! -/
theorem fan_ne_oneRing {T : SphericalMap n} (htri : T.Triangulated) (hns : NoSep T)
    (D0 : T.Dart) {i k j : ℕ}
    (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (hk1 : 2 ≤ k) (hk2 : k + 2 ≤ T.graph.degree (oneRing T D0 i)) :
    rotW T D0 i k ≠ oneRing T D0 j := by
  intro heq
  set d := T.graph.degree D0.fst
  set gi := T.graph.degree (oneRing T D0 i)
  have hd : 0 < d := by omega
  have hadj : T.Adj (oneRing T D0 i) (oneRing T D0 j) := by
    rw [← heq]; exact rotW_adj T D0 i k
  rcases oneRing_no_chord htri hns D0 hi hj hadj with hj1 | hi1
  · subst hj1
    rw [← rotW_last htri D0 i (by omega)] at heq
    have := rotW_inj T D0 i (by omega) (by omega) heq
    omega
  · have hjp : j = (i + d - 1) % d := by
      have hm := mod_succ_pred hd j
      rw [← hi1] at hm
      rw [hm, Nat.mod_eq_of_lt hj]
    subst hjp
    rw [← rotW_one htri D0 i hd] at heq
    have := rotW_inj T D0 i (by omega) (by omega) heq
    omega

/-- **Lemma 2.3**: Full 2-Ring Fan Injectivity Across All Sectors in an `Internally6` Triangulation!
If `rotW T D0 i k1 = rotW T D0 j k2` (`2 ≤ k1 ≤ gi - 2`, `2 ≤ k2 ≤ gj - 2`), then either
`(i, k1) = (j, k2)` or `{ (i, k1), (j, k2) }` is the shared facial apex pair on `(w_i, w_{i+1})`. -/
theorem fan_injective_across_sectors {T : SphericalMap n} (hI6 : Internally6 T)
    (D0 : T.Dart) {i j k1 k2 : ℕ}
    (hi : i < T.graph.degree D0.fst) (hj : j < T.graph.degree D0.fst)
    (hk1_lo : 2 ≤ k1) (hk1_hi : k1 + 2 ≤ T.graph.degree (oneRing T D0 i))
    (hk2_lo : 2 ≤ k2) (hk2_hi : k2 + 2 ≤ T.graph.degree (oneRing T D0 j))
    (heq : rotW T D0 i k1 = rotW T D0 j k2) :
    (i = j ∧ k1 = k2) ∨
    (j = (i + 1) % T.graph.degree D0.fst ∧ k1 = T.graph.degree (oneRing T D0 i) - 2 ∧ k2 = 2) ∨
    (i = (j + 1) % T.graph.degree D0.fst ∧ k2 = T.graph.degree (oneRing T D0 j) - 2 ∧ k1 = 2) := by
  classical
  have htri := hI6.triangulated
  have hns := hI6.noSep
  have hNS := hI6.noShortSep
  set d := T.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, rotW_inj T D0 i (by omega) (by omega) heq⟩
  by_cases hj1 : j = (i + 1) % d
  · set z := rotW T D0 i k1
    have hadj_wi_wj : T.Adj (oneRing T D0 i) (oneRing T D0 j) := by
      rw [hj1, oneRing_mod]; exact oneRing_step_adj htri D0 i
    have hadj_wi_z : T.Adj (oneRing T D0 i) z := rotW_adj T D0 i k1
    have hadj_wj_z : T.Adj (oneRing T D0 j) z := by rw [heq]; exact rotW_adj T D0 j k2
    rcases hns (oneRing T D0 i) (oneRing T D0 j) z hadj_wi_wj hadj_wj_z hadj_wi_z.symm with hf | hf
    · have hnx_wi : Nx T (oneRing T D0 i) z (oneRing T D0 j) := (nx_tri htri hf).2
      rw [hj1, ← rotW_last htri D0 i (by omega)] at hnx_wi
      have hk1_eq : k1 = T.graph.degree (oneRing T D0 i) - 2 := by
        have hstep := rotW_nx T D0 i k1
        have he := nx_func hnx_wi hstep
        have := rotW_inj T D0 i (by omega) (by omega) he
        omega
      have h1_j : rotW T D0 j 1 = oneRing T D0 i := by
        rw [hj1, rotW_one htri D0 ((i + 1) % d) (by omega)]
        change oneRing T D0 (((i + 1) % d + d - 1) % d) = _
        rw [mod_succ_pred (by omega) i, oneRing_mod]
      have hnx_wj : Nx T (oneRing T D0 j) (oneRing T D0 i) (rotW T D0 j 2) := by
        have := rotW_nx T D0 j 1
        rwa [h1_j] at this
      have hk2_eq : k2 = 2 := by
        have he := nx_func hf hnx_wj
        rw [show z = rotW T D0 j k2 from heq] at he
        exact rotW_inj T D0 j (by omega) (by omega) he
      exact Or.inr (Or.inl ⟨hj1, hk1_eq, hk2_eq⟩)
    · have hnx_v0 : Nx T (oneRing T D0 i) (oneRing T D0 j) D0.fst := by
        rw [hj1, oneRing_mod]; exact oneRing_nx_fwd htri D0 i
      have hz0 : z = D0.fst := nx_func hf hnx_v0
      exact absurd hz0 (fan_ne_center T D0 i k1 (by omega) (by omega))
  by_cases hi1 : i = (j + 1) % d
  · set z := rotW T D0 j k2
    have hadj_wj_wi : T.Adj (oneRing T D0 j) (oneRing T D0 i) := by
      rw [hi1, oneRing_mod]; exact oneRing_step_adj htri D0 j
    have hadj_wj_z : T.Adj (oneRing T D0 j) z := rotW_adj T D0 j k2
    have hadj_wi_z : T.Adj (oneRing T D0 i) z := by rw [← heq]; exact rotW_adj T D0 i k1
    rcases hns (oneRing T D0 j) (oneRing T D0 i) z hadj_wj_wi hadj_wi_z hadj_wj_z.symm with hf | hf
    · have hnx_wj : Nx T (oneRing T D0 j) z (oneRing T D0 i) := (nx_tri htri hf).2
      rw [hi1, ← rotW_last htri D0 j (by omega)] at hnx_wj
      have hk2_eq : k2 = T.graph.degree (oneRing T D0 j) - 2 := by
        have he := nx_func hnx_wj (rotW_nx T D0 j k2)
        have := rotW_inj T D0 j (by omega) (by omega) he
        omega
      have h1_i : rotW T D0 i 1 = oneRing T D0 j := by
        rw [hi1, rotW_one htri D0 ((j + 1) % d) (by omega)]
        change oneRing T D0 (((j + 1) % d + d - 1) % d) = _
        rw [mod_succ_pred (by omega) j, oneRing_mod]
      have hnx_wi : Nx T (oneRing T D0 i) (oneRing T D0 j) (rotW T D0 i 2) := by
        have := rotW_nx T D0 i 1
        rwa [h1_i] at this
      have hk1_eq : k1 = 2 := by
        have he := nx_func hf hnx_wi
        rw [show z = rotW T D0 i k1 from heq.symm] at he
        exact rotW_inj T D0 i (by omega) (by omega) he
      exact Or.inr (Or.inr ⟨hi1, hk2_eq, hk1_eq⟩)
    · have hnx_v0 : Nx T (oneRing T D0 j) (oneRing T D0 i) D0.fst := by
        rw [hi1, oneRing_mod]; exact oneRing_nx_fwd htri D0 j
      exact absurd (nx_func hf hnx_v0) (fan_ne_center T D0 j k2 (by omega) (by omega))
  · -- Non-consecutive sectors: `[v₀, w_i, z, w_j]` is a separating 4-cycle!
    exfalso
    set z := rotW T D0 i k1
    let ρ4 : ℕ → Fin n := cyc4 D0.fst (oneRing T D0 i) z (oneRing T D0 j)
    have hne_wi_wj : oneRing T D0 i ≠ oneRing T D0 j := fun e => hij (oneRing_inj T D0 hi hj e)
    have hC4 : Cyc T 4 ρ4 := by
      refine ⟨by omega, fun t => by unfold ρ4 cyc4; congr 2; simp [Nat.add_mod_right],
        fun t => ?_, fun s t hs ht e => ?_⟩
      · unfold ρ4 cyc4
        rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h
        · have h' : (t + 1) % 4 = 1 := by omega
          simp only [h, h']; exact oneRing_adj_center T D0 i
        · have h' : (t + 1) % 4 = 2 := by omega
          simp only [h, h']; exact rotW_adj T D0 i k1
        · have h' : (t + 1) % 4 = 3 := by omega
          simp only [h, h']; rw [show z = rotW T D0 j k2 from heq]; exact (rotW_adj T D0 j k2).symm
        · have h' : (t + 1) % 4 = 0 := by omega
          simp only [h, h']; exact (oneRing_adj_center T D0 j).symm
      · unfold ρ4 cyc4 at e
        simp only [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at e
        have hz0 : z ≠ D0.fst := fan_ne_center T D0 i k1 (by omega) (by omega)
        have hzi : z ≠ oneRing T D0 i := fan_ne_oneRing htri hns D0 hi hi hk1_lo hk1_hi
        have hzj : z ≠ oneRing T D0 j := fan_ne_oneRing htri hns D0 hi hj hk1_lo hk1_hi
        have hw0i := oneRing_ne_center T D0 i
        have hw0j := oneRing_ne_center T D0 j
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp_all
    obtain ⟨c, hc⟩ := exists_cycPotential' hC4
    set wNext := oneRing T D0 ((i + 1) % d)
    set wPrev := oneRing T D0 ((i + d - 1) % d)
    have hNext_off : ¬ OnCyc 4 ρ4 wNext := by
      rintro ⟨t, ht, hte⟩
      unfold ρ4 cyc4 at hte
      simp only [Nat.mod_eq_of_lt ht] at hte
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
      · exact oneRing_ne_center T D0 ((i + 1) % d) hte.symm
      · exact ne_mod_succ (by omega) hi (oneRing_inj T D0 hi (Nat.mod_lt _ (by omega)) hte)
      · exact fan_ne_oneRing htri hns D0 hi (Nat.mod_lt _ (by omega)) hk1_lo hk1_hi hte
      · exact hj1 (oneRing_inj T D0 hj (Nat.mod_lt _ (by omega)) hte)
    have hPrev_off : ¬ OnCyc 4 ρ4 wPrev := by
      rintro ⟨t, ht, hte⟩
      unfold ρ4 cyc4 at hte
      simp only [Nat.mod_eq_of_lt ht] at hte
      have hip_lt : (i + d - 1) % d < d := Nat.mod_lt _ (by omega)
      have hip_succ : ((i + d - 1) % d + 1) % d = i := by
        rw [mod_pred_succ (by omega) i, Nat.mod_eq_of_lt hi]
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
      · exact oneRing_ne_center T D0 _ hte.symm
      · exact ne_mod_pred (by omega) hi (oneRing_inj T D0 hi hip_lt hte)
      · exact fan_ne_oneRing htri hns D0 hi hip_lt hk1_lo hk1_hi hte
      · have hj_eq := oneRing_inj T D0 hj hip_lt hte
        apply hi1
        rw [hj_eq, hip_succ]
    have hnx1 : Nx T (ρ4 0) (ρ4 1) wNext := by
      show Nx T D0.fst (oneRing T D0 i) (oneRing T D0 ((i + 1) % d))
      rw [oneRing_mod]; exact oneRing_nx T D0 i
    have hnx2 : Nx T (ρ4 1) (ρ4 0) wPrev := by
      show Nx T (oneRing T D0 i) D0.fst (oneRing T D0 ((i + d - 1) % d))
      rw [← rotW_one htri D0 i (by omega), ← rotW_zero T D0 i]
      exact rotW_nx T D0 i 0
    obtain ⟨b, hs1, hs2⟩ := apex_sides hC4 hc 0 hnx1 hnx2 hNext_off hPrev_off
    have ha1 : T.Adj wNext D0.fst := (oneRing_adj_center T D0 _).symm
    have ha2 : T.Adj wPrev D0.fst := (oneRing_adj_center T D0 _).symm
    have zb : ∀ b' : ZMod 2, b' = b ∨ b' = b + 1 := by
      intro b'; generalize b = x; revert b' x; decide
    refine hNS 4 ρ4 c hC4 (by omega) hc ?_ (fun h => by omega)
    rcases zb 0 with h0 | h0 <;> rcases zb 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) (by decide)
    · exact ⟨⟨_, _, hNext_off, h0 ▸ hs1, ha1⟩, ⟨_, _, hPrev_off, h1 ▸ hs2, ha2⟩⟩
    · exact ⟨⟨_, _, hPrev_off, h0 ▸ hs2, ha2⟩, ⟨_, _, hNext_off, h1 ▸ hs1, ha1⟩⟩
    · exact absurd (h0.trans h1.symm) (by decide)

end Window2BallRigidity
end

#print axioms Window2BallRigidity.oneRing_no_chord
#print axioms Window2BallRigidity.fan_ne_oneRing
#print axioms Window2BallRigidity.fan_injective_across_sectors
