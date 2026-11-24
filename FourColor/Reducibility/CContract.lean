import ClaimGlue

/-!
# CContract: Triangulation-Free Single-Edge & Subgraph Contraction on `SphericalMap`

Proves `contract_edge'` and `contract_subgraph_gen` (C4a of `CGlue.lean`) on an arbitrary
homological `SphericalMap n` without assuming intermediate triangulation:
* Stepping around `b`'s cyclic rotation orbit `a = w 0, w 1, …, w (d-1)` (`rot_chain`),
  for each neighbour `w i` (`1 ≤ i < d`), if `¬ M.Adj a (w i)` then same-face chord insertion
  (`splitMap`) adds `a (w i)` across the merged facial walk before `eraseEdge` removes `b (w i)`
  (`Sweep2`);
* Isolating `b` (`subgraph_closed`) strictly decreases active support cardinality `supportSize`,
  and strong induction on `supportSize` contracts all connected components of any non-empty
  subgraph `H ≤ T.graph` (`contract_subgraph_gen`).

Rotation steps are tracked in vertex form with `Nx M p q r` ("after `q` comes `r` at `p`").
-/

namespace SimpleGraph.SphericalMap
open SphericalTriangulation RotationSystem PlaneMapConstruction

variable {n : ℕ}

/-! ## Rotation steps under erase and split -/

theorem nx_inj {M : SphericalMap n} {p q q' r : Fin n} (h : Nx M p q r) (h' : Nx M p q' r) :
    q = q' := by
  obtain ⟨h1, h2, e⟩ := nx_dart h
  obtain ⟨h1', h2', e'⟩ := nx_dart h'
  have := M.rotation.next.injective (e.trans e'.symm)
  exact congrArg (fun d : M.Dart => d.snd) this

theorem nx_func' {M : SphericalMap n} {p q r r' : Fin n} (h : Nx M p q r) (h' : Nx M p q r') :
    r = r' := by
  obtain ⟨h1, e⟩ := h
  obtain ⟨h1', e'⟩ := h'
  exact e.symm.trans e'

theorem dart_ne_of_edge {G : SimpleGraph (Fin n)} {d e : G.Dart} (h : d.edge ≠ e.edge) : d ≠ e :=
  fun hh => h (hh ▸ rfl)

/-- An erased edge leaves the other rotation steps alone. -/
theorem nx_erase (M : SphericalMap n) (e : M.Dart) {p q r : Fin n} (h : Nx M p q r)
    (hpq : s(p, q) ≠ e.edge) (hpr : s(p, r) ≠ e.edge) : Nx (M.eraseEdge e) p q r := by
  classical
  obtain ⟨hpq', hpr', hn⟩ := nx_dart h
  refine ⟨⟨hpq', hpq⟩, ?_⟩
  have key := M.rotation.eraseRotation_next e ⟨(p, q), ⟨hpq', hpq⟩⟩
  change _ = (M.rotation.next.erasePoint e).erasePoint e.symm ⟨(p, q), hpq'⟩ at key
  have n1 : (⟨(p, q), hpq'⟩ : M.Dart) ≠ e := dart_ne_of_edge hpq
  have n2 : (⟨(p, q), hpq'⟩ : M.Dart) ≠ e.symm := dart_ne_of_edge (by rw [Dart.edge_symm]; exact hpq)
  have m1 : M.rotation.next ⟨(p, q), hpq'⟩ ≠ e := by rw [hn]; exact dart_ne_of_edge hpr
  have m2 : M.rotation.next ⟨(p, q), hpq'⟩ ≠ e.symm := by
    rw [hn]; exact dart_ne_of_edge (by rw [Dart.edge_symm]; exact hpr)
  rw [erasePoint_miss _ _ _ n2 (by rw [erasePoint_miss _ _ _ n1 m1]; exact m2),
    erasePoint_miss _ _ _ n1 m1, hn] at key
  exact congrArg (fun d : M.Dart => d.snd) key

/-- Erasing the edge `p r` (dart `e = p → r`) skips it in the rotation at `p`. -/
theorem nx_erase_skipA (M : SphericalMap n) {p q r s : Fin n} (h1 : Nx M p q r) (h2 : Nx M p r s)
    (hpr : M.Adj p r) (hqr : q ≠ r) (hsr : s ≠ r) :
    Nx (M.eraseEdge ⟨(p, r), hpr⟩) p q s := by
  classical
  set e : M.Dart := ⟨(p, r), hpr⟩ with he
  obtain ⟨hpq', hpr', hn⟩ := nx_dart h1
  obtain ⟨hpr'', hps, hn2⟩ := nx_dart h2
  have hpq0 : s(p, q) ≠ s(p, r) := by
    intro hh; rcases Sym2.eq_iff.1 hh with ⟨-, h⟩ | ⟨h1, -⟩
    · exact hqr h
    · exact hpr.ne h1
  have hpq : s(p, q) ≠ e.edge := hpq0
  refine ⟨⟨hpq', hpq⟩, ?_⟩
  have key := M.rotation.eraseRotation_next e ⟨(p, q), ⟨hpq', hpq⟩⟩
  change _ = (M.rotation.next.erasePoint e).erasePoint e.symm ⟨(p, q), hpq'⟩ at key
  have n2 : (⟨(p, q), hpq'⟩ : M.Dart) ≠ e.symm := fun hh =>
    hpr.ne (congrArg (fun d : M.Dart => d.fst) hh)
  have hit : M.rotation.next ⟨(p, q), hpq'⟩ = e := hn
  have hn2e : M.rotation.next e = ⟨(p, s), hps⟩ := hn2
  have ne2 : M.rotation.next e ≠ e.symm := by
    rw [hn2e]
    exact fun hh => hpr.ne (congrArg (fun d : M.Dart => d.fst) hh)
  rw [erasePoint_miss _ _ _ n2 (by rw [erasePoint_hit _ _ _ hit]; exact ne2),
    erasePoint_hit _ _ _ hit, hn2e] at key
  exact congrArg (fun d : M.Dart => d.snd) key

/-- Erasing the edge `r p` (dart `e = r → p`, so `e.symm = p → r`) skips `r` at `p`. -/
theorem nx_erase_skipB (M : SphericalMap n) {p q r s : Fin n} (h1 : Nx M p q r) (h2 : Nx M p r s)
    (hrp : M.Adj r p) (hqr : q ≠ r) (hsr : s ≠ r) :
    Nx (M.eraseEdge ⟨(r, p), hrp⟩) p q s := by
  classical
  set e : M.Dart := ⟨(r, p), hrp⟩ with he
  obtain ⟨hpq', hpr', hn⟩ := nx_dart h1
  obtain ⟨hpr'', hps, hn2⟩ := nx_dart h2
  have hpq0 : s(p, q) ≠ s(r, p) := by
    intro hh; rcases Sym2.eq_iff.1 hh with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hrp.ne h1.symm
    · exact hqr h2
  have hpq : s(p, q) ≠ e.edge := hpq0
  refine ⟨⟨hpq', hpq⟩, ?_⟩
  have key := M.rotation.eraseRotation_next e ⟨(p, q), ⟨hpq', hpq⟩⟩
  change _ = (M.rotation.next.erasePoint e).erasePoint e.symm ⟨(p, q), hpq'⟩ at key
  have n1 : (⟨(p, q), hpq'⟩ : M.Dart) ≠ e := fun hh =>
    hrp.ne (congrArg (fun d : M.Dart => d.fst) hh).symm
  have es : e.symm = ⟨(p, r), hpr''⟩ := rfl
  have m1 : M.rotation.next ⟨(p, q), hpq'⟩ ≠ e := by
    rw [hn]; exact fun hh => hrp.ne (congrArg (fun d : M.Dart => d.fst) hh).symm
  have hit : (M.rotation.next.erasePoint e) ⟨(p, q), hpq'⟩ = e.symm := by
    rw [erasePoint_miss _ _ _ n1 m1, hn]; exact Dart.ext _ _ rfl
  have n3 : e.symm ≠ e := fun hh => hrp.ne (congrArg (fun d : M.Dart => d.fst) hh).symm
  have hn2s : M.rotation.next e.symm = ⟨(p, s), hps⟩ := by rw [es]; exact hn2
  have m3 : M.rotation.next e.symm ≠ e := by
    rw [hn2s]; exact fun hh => hrp.ne (congrArg (fun d : M.Dart => d.fst) hh).symm
  rw [erasePoint_hit _ _ _ hit, erasePoint_miss _ _ _ n3 m3, hn2s] at key
  exact congrArg (fun d : M.Dart => d.snd) key

/-- The spherical map with a chord inserted before `a` and `b` (same face). -/
noncomputable def splitMap (M : SphericalMap n) (a b : M.Dart) (hab : a.fst ≠ b.fst)
    (hmiss : ¬ M.Adj a.fst b.fst) (hface : M.faceOf a = M.faceOf b) : SphericalMap n :=
  ⟨_, split M.rotation a b hab hmiss, split_fills M.rotation M.fills a b hface hab hmiss⟩

section SplitNx
variable (M : SphericalMap n) (a b : M.Dart) (hab : a.fst ≠ b.fst)
  (hmiss : ¬ M.Adj a.fst b.fst) (hface : M.faceOf a = M.faceOf b)

theorem splitMap_next_old (d : M.Dart) :
    (splitMap M a b hab hmiss hface).rotation.next (splitOld a.fst b.fst hab d) =
      splitDartEquiv a.fst b.fst hab hmiss (splitNext M.rotation a b (.inl d)) := by
  change (split M.rotation a b hab hmiss).next (splitDartEquiv a.fst b.fst hab hmiss (.inl d)) = _
  rw [split_next_apply]

theorem nx_split_old {p q r : Fin n} (h : Nx M p q r) (ha : (p, r) ≠ a.toProd)
    (hb : (p, r) ≠ b.toProd) : Nx (splitMap M a b hab hmiss hface) p q r := by
  classical
  obtain ⟨hpq, hpr, hn⟩ := nx_dart h
  refine ⟨Or.inl hpq, ?_⟩
  change ((splitMap M a b hab hmiss hface).rotation.next
    (splitOld a.fst b.fst hab ⟨(p, q), hpq⟩)).snd = _
  rw [splitMap_next_old, split_next_old, hn, if_neg (fun hh => ha (congrArg Dart.toProd hh)),
    if_neg (fun hh => hb (congrArg Dart.toProd hh))]
  rfl

theorem nx_split_a {p q r : Fin n} (h : Nx M p q r) (ha : a.toProd = (p, r)) :
    Nx (splitMap M a b hab hmiss hface) p q b.fst ∧ Nx (splitMap M a b hab hmiss hface) p b.fst r := by
  classical
  obtain ⟨hpq, hpr, hn⟩ := nx_dart h
  have hna : M.rotation.next ⟨(p, q), hpq⟩ = a := by rw [hn]; exact Dart.ext _ _ ha.symm
  have hp : a.fst = p := congrArg Prod.fst ha
  constructor
  · refine ⟨Or.inl hpq, ?_⟩
    change ((splitMap M a b hab hmiss hface).rotation.next
      (splitOld a.fst b.fst hab ⟨(p, q), hpq⟩)).snd = _
    rw [splitMap_next_old, split_next_old, if_pos hna]
    rfl
  · subst hp
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    change ((split M.rotation a b hab hmiss).next (splitDartEquiv a.fst b.fst hab hmiss (.inr false))).snd = r
    rw [split_next_apply, split_next_out M.rotation a b hab]
    exact congrArg Prod.snd ha

theorem nx_split_b {p q r : Fin n} (h : Nx M p q r) (hb : b.toProd = (p, r)) :
    Nx (splitMap M a b hab hmiss hface) p q a.fst ∧ Nx (splitMap M a b hab hmiss hface) p a.fst r := by
  classical
  obtain ⟨hpq, hpr, hn⟩ := nx_dart h
  have hnb : M.rotation.next ⟨(p, q), hpq⟩ = b := by rw [hn]; exact Dart.ext _ _ hb.symm
  have hp : b.fst = p := congrArg Prod.fst hb
  have hna : M.rotation.next ⟨(p, q), hpq⟩ ≠ a := by
    rw [hnb]; exact fun hh => hab (congrArg (fun d : M.Dart => d.fst) hh).symm
  constructor
  · refine ⟨Or.inl hpq, ?_⟩
    change ((splitMap M a b hab hmiss hface).rotation.next
      (splitOld a.fst b.fst hab ⟨(p, q), hpq⟩)).snd = _
    rw [splitMap_next_old, split_next_old, if_neg hna, if_pos hnb]
    rfl
  · subst hp
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    change ((split M.rotation a b hab hmiss).next (splitDartEquiv a.fst b.fst hab hmiss (.inr true))).snd = r
    rw [split_next_apply, split_next_back]
    exact congrArg Prod.snd hb

end SplitNx


theorem s_ne {p q x y : Fin n} (h : ¬ ((p = x ∧ q = y) ∨ (p = y ∧ q = x))) : s(p, q) ≠ s(x, y) :=
  fun hh => h (Sym2.eq_iff.1 hh)

/-! ## The rotation chain at `b` from `a` -/

/-- The rotation at `b` read from `a`: `w 0 = a`, consecutive entries are rotation steps, and the
chain closes after `deg b` steps. -/
theorem rot_chain (M : SphericalMap n) {b a : Fin n} (hba : M.Adj b a) :
    ∃ w : ℕ → Fin n, w 0 = a ∧ w (M.graph.degree b) = a ∧ ∀ j, Nx M b (w j) (w (j + 1)) := by
  classical
  let d0 : M.Dart := ⟨(b, a), hba⟩
  let D : ℕ → M.Dart := fun j => (⇑M.rotation.next)^[j] d0
  have hf : ∀ j, (D j).fst = b := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show ((⇑M.rotation.next)^[j + 1] d0).fst = b
      rw [Function.iterate_succ_apply', M.rotation.next_fst]; exact ih
  have hadj : ∀ j, M.Adj b (D j).snd := by
    intro j
    have := (D j).adj
    rwa [show (D j).toProd.1 = b from hf j] at this
  have hD : ∀ j, (⟨(b, (D j).snd), hadj j⟩ : M.Dart) = D j := fun j =>
    Dart.ext _ _ (Prod.ext (hf j).symm rfl)
  refine ⟨fun j => (D j).snd, rfl, ?_, fun j => ⟨hadj j, ?_⟩⟩
  · let σ := M.rotation.neighborRotation b
    let w0 : M.graph.neighborSet b := ⟨a, hba⟩
    have hsemi : Function.Semiconj (M.graph.dartOfNeighborSet b) σ M.rotation.next :=
      M.rotation.neighbor_rotation_dart b
    have hp : Function.minimalPeriod σ w0 = M.graph.degree b :=
      M.rotation.neighbor_period_eq_degree b w0
    have h1 := hsemi.iterate_right (M.graph.degree b) w0
    have h2 : σ^[M.graph.degree b] w0 = w0 := by rw [← hp]; exact Function.iterate_minimalPeriod
    rw [h2] at h1
    show (D (M.graph.degree b)).snd = a
    have h3 : D (M.graph.degree b) = M.graph.dartOfNeighborSet b w0 := h1.symm
    rw [h3]; rfl
  · rw [hD j]
    show _ = ((⇑M.rotation.next)^[j + 1] d0).snd
    rw [Function.iterate_succ_apply']

/-! ## Edge contraction on any spherical map

No triangulation is needed: going round `b` from `a`, insert the chord `a w i` (when it is missing)
in the face through the corner `a b w i`, then erase `b w i`. -/

section Sweep2

variable {T : SphericalMap n} {a b : Fin n} {d : ℕ} {w : ℕ → Fin n}

/-- The state after the edges `b w 1, …, b w (i-1)` are gone. -/
def SweepInv2 (T : SphericalMap n) (a b : Fin n) (d : ℕ) (w : ℕ → Fin n) (i : ℕ)
    (M : SphericalMap n) : Prop :=
  (∀ p q, T.Adj p q → p ≠ b → q ≠ b → M.Adj p q) ∧
  (∀ k, 1 ≤ k → k < i → M.Adj a (w k)) ∧
  (∀ p q, M.Adj p q → T.Adj p q ∨ ∃ k, k < d ∧ s(p, q) = s(a, w k)) ∧
  Nx M b a (w i) ∧
  (∀ j, i ≤ j → j < d → Nx M b (w j) (w (j + 1)))

theorem sweepInv2_succ (hab : a ≠ b) (hwd : w d = a)
    (wb : ∀ k, k < d → w k ≠ b) (wa : ∀ k, 0 < k → k < d → w k ≠ a)
    (winj : ∀ i j, i < d → j < d → w i = w j → i = j)
    {i : ℕ} (hi1 : 1 ≤ i) (hid : i < d) {M : SphericalMap n} (hI : SweepInv2 T a b d w i M) :
    ∃ M', SweepInv2 T a b d w (i + 1) M' := by
  classical
  obtain ⟨hA, hB, hC, hD, hE⟩ := hI
  have wne : ∀ j, i < j → j ≤ d → w j ≠ w i := by
    intro j h1 h2 h
    rcases Nat.lt_or_ge j d with h3 | h3
    · have := winj _ _ h3 hid h; omega
    · have : j = d := by omega
      subst this
      exact wa i (by omega) hid (h ▸ hwd)
  have hai : a ≠ w i := fun h => wa i (by omega) hid h.symm
  -- stage 1: the chord `a w i`
  obtain ⟨M1, hA1, hB1, hC1, hN1⟩ : ∃ M1 : SphericalMap n,
      (∀ p q, M.Adj p q → M1.Adj p q) ∧ M1.Adj a (w i) ∧
      (∀ p q, M1.Adj p q → M.Adj p q ∨ s(p, q) = s(a, w i)) ∧
      (∀ q r, Nx M b q r → Nx M1 b q r) := by
    by_cases hadj : M.Adj a (w i)
    · exact ⟨M, fun _ _ h => h, hadj, fun _ _ h => Or.inl h, fun _ _ h => h⟩
    · obtain ⟨hba, hbw, n1⟩ := nx_dart hD
      let x := (M.rotation.next ⟨(w i, b), hbw.symm⟩).snd
      have nx : Nx M (w i) b x := ⟨hbw.symm, rfl⟩
      obtain ⟨_hwb, hwx, n2⟩ := nx_dart nx
      let a' : M.Dart := ⟨(a, b), hba.symm⟩
      let b' : M.Dart := ⟨(w i, x), hwx⟩
      have hab' : a'.fst ≠ b'.fst := hai
      have hmiss : ¬ M.Adj a'.fst b'.fst := hadj
      have f1 : M.rotation.faceNext a' = ⟨(b, w i), hbw⟩ := by
        rw [RotationSystem.face_next_apply]; exact n1
      have f2 : M.rotation.faceNext ⟨(b, w i), hbw⟩ = b' := by
        rw [RotationSystem.face_next_apply]; exact n2
      have hface : M.faceOf a' = M.faceOf b' := by
        show M.rotation.faceOf a' = M.rotation.faceOf b'
        rw [← M.rotation.face_of_face_next a', f1, ← M.rotation.face_of_face_next ⟨(b, w i), hbw⟩,
          f2]
      refine ⟨splitMap M a' b' hab' hmiss hface, fun _ _ h => Or.inl h,
        Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
      · rintro p q (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr rfl
        · exact Or.inr Sym2.eq_swap
      · intro q r h
        refine nx_split_old M a' b' hab' hmiss hface h ?_ ?_
        · intro hh; exact hab.symm (congrArg Prod.fst hh)
        · intro hh; exact wb i hid (congrArg Prod.fst hh).symm
  -- stage 2: erase `b w i`
  have hD1 := hN1 _ _ hD
  have hE1 : Nx M1 b (w i) (w (i + 1)) := hN1 _ _ (hE i le_rfl hid)
  have hbw1 : M1.Adj b (w i) := nx_adj_right hD1
  refine ⟨M1.eraseEdge ⟨(b, w i), hbw1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h hp hq
    exact ⟨hA1 _ _ (hA p q h hp hq),
      s_ne (by rintro (⟨h1, -⟩ | ⟨-, h2⟩); exacts [hp h1, hq h2])⟩
  · intro k hk1 hk
    refine ⟨?_, s_ne ?_⟩
    · rcases Nat.lt_or_ge k i with h | h
      · exact hA1 _ _ (hB k hk1 h)
      · have : k = i := by omega
        subst this; exact hB1
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact hab h1
      · exact wb k (by omega) h2
  · intro p q h
    rcases hC1 p q h.1 with h | h
    · exact hC p q h
    · exact Or.inr ⟨i, hid, h⟩
  · exact nx_erase_skipA M1 hD1 hE1 hbw1 hai (wne (i + 1) (by omega) (by omega))
  · intro j hj hjd
    refine nx_erase M1 _ (hN1 _ _ (hE j (by omega) hjd)) (s_ne ?_) (s_ne ?_)
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact wne j (by omega) (by omega) h2
      · exact wb i hid h1.symm
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact wne (j + 1) (by omega) (by omega) h2
      · exact wb i hid h1.symm

theorem sweep2_all (hab : a ≠ b) (hwd : w d = a)
    (wb : ∀ k, k < d → w k ≠ b) (wa : ∀ k, 0 < k → k < d → w k ≠ a)
    (winj : ∀ i j, i < d → j < d → w i = w j → i = j)
    (h1 : SweepInv2 T a b d w 1 T) :
    ∀ i, 1 ≤ i → i ≤ d → ∃ M, SweepInv2 T a b d w i M := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨T, h1⟩
    · obtain ⟨M, hM⟩ := ih hpos (by omega)
      exact sweepInv2_succ hab hwd wb wa winj hpos (by omega) hM

end Sweep2

/-- **Edge contraction on any spherical map.** Contracting the edge `b a` (merging `b` into `a`)
gives a spherical map `T'` of smaller support that keeps every edge of `T` away from `b` and
joins `a` to every other neighbour of `b`; `b` becomes isolated. -/
theorem contract_edge' (T : SphericalMap n) {a b : Fin n} (hba : T.Adj b a) :
    ∃ T' : SphericalMap n, supportSize T' < supportSize T ∧
      (∀ p q, T.Adj p q → p ≠ b → q ≠ b → T'.Adj p q) ∧
      (∀ y, T.Adj b y → y ≠ a → T'.Adj a y) := by
  classical
  obtain ⟨w, hw0, hwd, hch⟩ := rot_chain T hba
  set d := T.graph.degree b with hd
  have hdpos : 0 < d := (T.graph.degree_pos_iff_exists_adj b).mpr ⟨a, hba⟩
  have h0 : T.Adj b (w 0) := by rw [hw0]; exact hba
  have winj : ∀ i j, i < d → j < d → w i = w j → i = j :=
    chain_inj hd.symm h0 (fun j _ => hch j)
  have hab : a ≠ b := hba.ne.symm
  have wb : ∀ k, k < d → w k ≠ b := fun k _ => (nx_adj_left (hch k)).ne.symm
  have wa : ∀ k, 0 < k → k < d → w k ≠ a := fun k h1 h2 h => by
    have := winj k 0 h2 hdpos (h.trans hw0.symm); omega
  have hI1 : SweepInv2 T a b d w 1 T := by
    refine ⟨fun p q h _ _ => h, fun k h1 h2 => by omega, fun p q h => Or.inl h, ?_,
      fun j _ _ => hch j⟩
    have e := hch 0; rwa [hw0] at e
  obtain ⟨M, hA, hB, hC, -, -⟩ := sweep2_all hab hwd wb wa winj hI1 d hdpos le_rfl
  obtain ⟨T', hT'⟩ := M.subgraph_closed (M.isolateGraph b) (fun _ _ h => h.1)
  refine ⟨T', ?_, ?_, ?_⟩
  · unfold supportSize
    apply Finset.card_lt_card
    refine ⟨fun v hv => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨q, hq⟩ := (T'.graph.degree_pos_iff_exists_adj v).mp hv
      rw [hT'] at hq
      rw [T.graph.degree_pos_iff_exists_adj]
      rcases hC v q hq.1 with h | ⟨k, hk, hs⟩
      · exact ⟨q, h⟩
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨b, hba.symm⟩
        · exact ⟨b, (nx_adj_left (hch k)).symm⟩
    · have hmem : b ∈ Finset.univ.filter (fun x => 0 < T.graph.degree x) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (T.graph.degree_pos_iff_exists_adj b).mpr ⟨a, hba⟩
      have := hsub hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨u, hu⟩ := (T'.graph.degree_pos_iff_exists_adj b).mp this
      rw [hT'] at hu
      exact hu.2.1 rfl
  · intro p q h hp hq
    show T'.graph.Adj p q
    rw [hT']
    exact ⟨hA p q h hp hq, hp, hq⟩
  · intro y hy hya
    obtain ⟨k, hk, rfl⟩ := nbr_of_chain hd.symm h0 (fun j _ => hch j) y hy
    show T'.graph.Adj _ _
    rw [hT']
    refine ⟨hB k ?_ hk, hab, wb k hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hw0 hya
    · exact h

/-! ## Contracting a subgraph (C4a), by induction on the support -/

theorem reach_map {H H1 : SimpleGraph (Fin n)} (π : Fin n → Fin n)
    (hmap : ∀ p q, H.Adj p q → π p ≠ π q → H1.Adj (π p) (π q)) {x y : Fin n}
    (h : H.Reachable x y) : H1.Reachable (π x) (π y) := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => rfl
  | @cons p r q hpr W ih =>
    by_cases he : π p = π r
    · rw [he]; exact ih
    · exact (hmap p r hpr he).reachable.trans ih

theorem reach_lift {H H1 : SimpleGraph (Fin n)} (π : Fin n → Fin n)
    (hlift : ∀ p q, H1.Adj p q → ∃ p0 q0, H.Adj p0 q0 ∧ π p0 = p ∧ π q0 = q)
    (hfib : ∀ u v, π u = π v → H.Reachable u v) {p q : Fin n} (h : H1.Reachable p q) :
    ∀ x y, π x = p → π y = q → H.Reachable x y := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => intro x y hx hy; exact hfib x y (hx.trans hy.symm)
  | @cons p r q hpr W ih =>
    intro x y hx hy
    obtain ⟨p0, q0, h0, hp0, hq0⟩ := hlift p r hpr
    exact (hfib x p0 (hx.trans hp0.symm)).trans (h0.reachable.trans (ih q0 y hq0 hy))

/-- The general C4a with a support bound, by strong induction on the support size. -/
theorem contract_all : ∀ (s : ℕ) (T : SphericalMap n), supportSize T = s →
    ∀ H : SimpleGraph (Fin n), H ≤ T.graph →
    ∃ (T' : SphericalMap n) (π : Fin n → Fin n), supportSize T' ≤ supportSize T ∧
      ((∃ x y, H.Adj x y) → supportSize T' < supportSize T) ∧
      (∀ x y, H.Reachable x y ↔ π x = π y) ∧
      (∀ x y, T.Adj x y → ¬ H.Reachable x y → T'.Adj (π x) (π y)) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro T hs H hH
  by_cases hne : ∃ x y, H.Adj x y
  swap
  · refine ⟨T, id, le_rfl, fun h => absurd h hne, ?_, fun x y h _ => h⟩
    intro x y
    constructor
    · intro h
      obtain ⟨W⟩ := h
      cases W with
      | nil => rfl
      | cons h _ => exact absurd ⟨_, _, h⟩ hne
    · intro h; rw [id, id] at h; subst h; rfl
  obtain ⟨a, b, hab⟩ := hne
  have hba : T.Adj b a := (hH hab).symm
  obtain ⟨T1, hlt, hkeep, hnbr⟩ := contract_edge' T hba
  let π1 : Fin n → Fin n := fun v => if v = b then a else v
  have hπb : π1 b = a := by simp [π1]
  have hπo : ∀ v, v ≠ b → π1 v = v := fun v h => by simp [π1, h]
  have hfib : ∀ u v, π1 u = π1 v → H.Reachable u v := by
    have hb : ∀ v, π1 b = π1 v → H.Reachable b v := by
      intro v h
      by_cases hv : v = b
      · rw [hv]
      · rw [hπb, hπo v hv] at h
        rw [← h]; exact hab.symm.reachable
    intro u v h
    by_cases hu : u = b
    · subst hu; exact hb v h
    · by_cases hv : v = b
      · subst hv; exact (hb u h.symm).symm
      · rw [hπo u hu, hπo v hv] at h; rw [h]
  have hk1 : ∀ x y, T.Adj x y → π1 x ≠ π1 y → T1.Adj (π1 x) (π1 y) := by
    intro x y hxy hne
    by_cases hx : x = b
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      rw [hπb, hπo y hy] at hne ⊢
      exact hnbr y hxy (Ne.symm hne)
    · by_cases hy : y = b
      · subst hy
        rw [hπb, hπo x hx] at hne ⊢
        exact (hnbr x hxy.symm hne).symm
      · rw [hπo x hx, hπo y hy]
        exact hkeep x y hxy hx hy
  let H1 : SimpleGraph (Fin n) :=
    SimpleGraph.fromRel fun p q => ∃ p0 q0, H.Adj p0 q0 ∧ π1 p0 = p ∧ π1 q0 = q
  have hH1 : H1 ≤ T1.graph := by
    intro p q h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, ⟨p0, q0, h0, rfl, rfl⟩ | ⟨p0, q0, h0, rfl, rfl⟩⟩ := h
    · exact hk1 p0 q0 (hH h0) hne
    · exact (hk1 p0 q0 (hH h0) (Ne.symm hne)).symm
  have hmap : ∀ p q, H.Adj p q → π1 p ≠ π1 q → H1.Adj (π1 p) (π1 q) := fun p q h hne =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨p, q, h, rfl, rfl⟩⟩
  have hlift : ∀ p q, H1.Adj p q → ∃ p0 q0, H.Adj p0 q0 ∧ π1 p0 = p ∧ π1 q0 = q := by
    intro p q h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨-, h | ⟨p0, q0, h0, h1, h2⟩⟩ := h
    · exact h
    · exact ⟨q0, p0, h0.symm, h2, h1⟩
  obtain ⟨T2, π2, hle2, -, hr2, hk2⟩ := ih (supportSize T1) (hs ▸ hlt) T1 rfl H1 hH1
  refine ⟨T2, fun v => π2 (π1 v), (hle2.trans hlt.le), fun _ => lt_of_le_of_lt hle2 hlt,
    fun x y => ⟨fun h => (hr2 _ _).mp (reach_map π1 hmap h),
      fun h => reach_lift π1 hlift hfib ((hr2 _ _).mpr h) x y rfl rfl⟩, ?_⟩
  intro x y hxy hr
  have hne : π1 x ≠ π1 y := fun h => hr (hfib x y h)
  exact hk2 _ _ (hk1 x y hxy hne) (fun h => hr (reach_lift π1 hlift hfib h x y rfl rfl))

/-- **C4a, general** (no `sorry`): contracting the components of any subgraph `H ≤ T` with an edge
gives a spherical map of smaller support and a vertex map constant on `H`-components that keeps
every edge of `T` between different components. -/
theorem contract_subgraph_gen (T : SphericalMap n) (H : SimpleGraph (Fin n))
    (hH : H ≤ T.graph) (hne : ∃ x y, H.Adj x y) :
    ∃ (T' : SphericalMap n) (π : Fin n → Fin n),
      Nat.card T'.graph.support < Nat.card T.graph.support ∧
      (∀ x y, H.Reachable x y → π x = π y) ∧
      (∀ x y, T.Adj x y → ¬ H.Reachable x y → T'.Adj (π x) (π y)) := by
  obtain ⟨T', π, -, hlt, hr, hk⟩ := contract_all _ T rfl H hH
  exact ⟨T', π, by rw [natCard_support_eq, natCard_support_eq]; exact hlt hne,
    fun x y h => (hr x y).mp h, hk⟩

end SimpleGraph.SphericalMap
