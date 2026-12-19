import PropertyBLowerBoundM6Ge65
import PropBLowerM6Ge65

set_option linter.unusedSimpArgs false
open PropertyBLowerBoundM6Ge65

private theorem gcdFuel_eq : ∀ f a b, PropBLowerM6Ge65.gcdFuel f a b = gcdFuel f a b
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | f + 1, a, b + 1 => gcdFuel_eq f (b + 1) (a % (b + 1))

private def ofQ (q : PropBLowerM6Ge65.Q) : Q := ⟨q.num, q.den⟩

private theorem mkQ_eq (p q : Nat) : ofQ (PropBLowerM6Ge65.mkQ p q) = mkQ p q := by
  dsimp [PropBLowerM6Ge65.mkQ, mkQ, ofQ]
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ite_false, gcdFuel_eq]
    by_cases hg : gcdFuel 32 p q = 0 <;> simp [hg]

private theorem addQ_eq (x y : PropBLowerM6Ge65.Q) :
    ofQ (PropBLowerM6Ge65.addQ x y) = addQ (ofQ x) (ofQ y) := by
  dsimp [PropBLowerM6Ge65.addQ, addQ]
  have hnx : (ofQ x).num = x.num := rfl
  have hny : (ofQ y).num = y.num := rfl
  have hdx : (ofQ x).den = x.den := rfl
  have hdy : (ofQ y).den = y.den := rfl
  rw [hnx, hny, hdx, hdy]
  split
  · rfl
  · split
    · rfl
    · exact mkQ_eq _ _

private theorem minQ_eq (x y : PropBLowerM6Ge65.Q) :
    ofQ (PropBLowerM6Ge65.minQ x y) = minQ (ofQ x) (ofQ y) := by
  rcases x with ⟨xn, xd⟩
  rcases y with ⟨yn, yd⟩
  dsimp [PropBLowerM6Ge65.minQ, minQ, PropBLowerM6Ge65.leQ, leQ, ofQ]
  by_cases h : xn * yd ≤ yn * xd <;> simp [h]

private theorem minQ_congr {a1 a2 b1 b2 : Q} (ha : a1 = a2) (hb : b1 = b2) :
    minQ a1 b1 = minQ a2 b2 := by
  rw [ha, hb]

private theorem ite_num_zero_ofQ {qSrc thnSrc elsSrc : PropBLowerM6Ge65.Q} {qDst thnDst elsDst : Q}
    (hq : ofQ qSrc = qDst) (ht : ofQ thnSrc = thnDst) (he : ofQ elsSrc = elsDst) :
    ofQ (if qSrc.num = 0 then thnSrc else elsSrc) = (if qDst.num = 0 then thnDst else elsDst) := by
  have hn : qSrc.num = qDst.num := by rw [← hq]; rfl
  rw [hn]
  split
  · exact ht
  · exact he

private theorem foldl_ofQ {α : Type}
    {fSrc : PropBLowerM6Ge65.Q → α → PropBLowerM6Ge65.Q}
    {fDst : Q → α → Q}
    (hf : ∀ a x, ofQ (fSrc a x) = fDst (ofQ a) x)
    {xs1 xs2 : List α} (hxs : xs1 = xs2) :
    ∀ {acc1 : PropBLowerM6Ge65.Q} {acc2 : Q}, ofQ acc1 = acc2 →
      ofQ (xs1.foldl fSrc acc1) = xs2.foldl fDst acc2 := by
  subst hxs
  intro acc1 acc2 hacc
  subst hacc
  induction xs1 generalizing acc1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [← hf acc1 x]
    exact ih (acc1 := fSrc acc1 x)

private theorem filter_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) :
    ∀ (xs : List α), xs.filter p = xs.filter q
  | [] => rfl
  | x :: xs => by dsimp [List.filter]; rw [h x, filter_congr h xs]

private theorem choose_go_eq (n : Nat) : ∀ rem t _acc,
    PropBLowerM6Ge65.choose.go n rem t _acc = choose.go n rem t _acc
  | 0, _, _ => rfl
  | r + 1, t, _acc => choose_go_eq n r (t + 1) _

private theorem choose_eq (n k : Nat) : PropBLowerM6Ge65.choose n k = choose n k := by
  dsimp [PropBLowerM6Ge65.choose, choose]
  split
  · rfl
  · exact choose_go_eq n _ 0 1

private theorem randomColoringLB_eq (n v : Nat) :
    PropBLowerM6Ge65.randomColoringLB n v = randomColoringLB n v := by
  dsimp [PropBLowerM6Ge65.randomColoringLB, randomColoringLB]
  simp only [choose_eq]

private theorem findPosIdx_go_eq (k : Nat) : ∀ ps i,
    PropBLowerM6Ge65.findPosIdx.go k ps i = findPosIdx.go k ps i
  | [], _ => rfl
  | p :: ps, i => by
    dsimp [PropBLowerM6Ge65.findPosIdx.go, findPosIdx.go]
    split
    · rfl
    · exact findPosIdx_go_eq k ps (i + 1)

private theorem leftRightMasks_go_eq (k : Nat) : ∀ ps i lm rm nl nr,
    PropBLowerM6Ge65.leftRightMasks.go k ps i lm rm nl nr =
      leftRightMasks.go k ps i lm rm nl nr
  | [], _, _, _, _, _ => rfl
  | p :: ps, i, lm, rm, nl, nr => by
    dsimp [PropBLowerM6Ge65.leftRightMasks.go, leftRightMasks.go]
    split
    · exact leftRightMasks_go_eq k ps _ _ _ _ _
    · split <;> exact leftRightMasks_go_eq k ps _ _ _ _ _

private theorem list_all_eq {α : Type} : ∀ (xs : List α) (f g : α → Bool),
    (∀ x, f x = g x) → xs.all f = xs.all g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.all_cons, h x, list_all_eq xs f g h]

private theorem posCriticalBound_eq (v U : Nat) (pos : List Nat)
    (active : List (Nat × Nat × Nat)) (k : Nat) :
    ofQ (PropBLowerM6Ge65.posCriticalBound v U pos active k) =
      posCriticalBound v U pos active k := by
  dsimp [PropBLowerM6Ge65.posCriticalBound, posCriticalBound,
    PropBLowerM6Ge65.leftRightMasks, leftRightMasks,
    PropBLowerM6Ge65.findPosIdx, findPosIdx]
  rw [leftRightMasks_go_eq, findPosIdx_go_eq]
  have hbit : PropBLowerM6Ge65.hasBit = hasBit := rfl
  have hsub : PropBLowerM6Ge65.subsetMask4 = subsetMask4 := rfl
  have hclr : PropBLowerM6Ge65.clearBit = clearBit := rfl
  rw [hbit, hsub, hclr]
  rcases leftRightMasks.go k pos 0 0 0 0 0 with ⟨lm, rm, nl, nr⟩
  cases findPosIdx.go k pos 0 with
  | some li =>
    dsimp only
    simp only [choose_eq]
    refine ite_num_zero_ofQ ?_ rfl (ite_num_zero_ofQ ?_ rfl ?_)
    · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
      intro a ⟨_, cnt, r1⟩; dsimp only; rw [addQ_eq, mkQ_eq]
    · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
      intro a ⟨_, cnt, r2⟩; dsimp only; rw [addQ_eq, mkQ_eq]
    · rw [minQ_eq, minQ_eq]
      refine minQ_congr ?_ (minQ_congr ?_ ?_)
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a ⟨_, cnt, r1⟩; dsimp only; rw [addQ_eq, mkQ_eq]
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a ⟨_, cnt, r2⟩; dsimp only; rw [addQ_eq, mkQ_eq]
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a1 ⟨m1, c1, r1⟩
        refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a2 ⟨m2, c2, r2⟩
        dsimp only
        split
        · split <;> split <;> simp only [addQ_eq, mkQ_eq]
        · rfl
  | none =>
    dsimp only
    simp only [choose_eq]
    refine ite_num_zero_ofQ ?_ rfl (ite_num_zero_ofQ ?_ rfl ?_)
    · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
      intro a ⟨_, cnt, r1⟩; dsimp only; rw [addQ_eq, mkQ_eq]
    · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
      intro a ⟨_, cnt, r2⟩; dsimp only; rw [addQ_eq, mkQ_eq]
    · rw [minQ_eq, minQ_eq]
      refine minQ_congr ?_ (minQ_congr ?_ ?_)
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a ⟨_, cnt, r1⟩; dsimp only; rw [addQ_eq, mkQ_eq]
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a ⟨_, cnt, r2⟩; dsimp only; rw [addQ_eq, mkQ_eq]
      · refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a1 ⟨m1, c1, r1⟩
        refine foldl_ofQ ?_ (filter_congr (fun ⟨_, _, _⟩ => rfl) active) rfl
        intro a2 ⟨m2, c2, r2⟩
        dsimp only
        split
        · split <;> split <;> simp only [addQ_eq, mkQ_eq]
        · rfl

private theorem sumPos_eq (v U : Nat) (pos : List Nat) (active : List (Nat × Nat × Nat)) :
    ∀ rem k acc,
      ofQ (PropBLowerM6Ge65.pluharBoundLt1.sumPos v pos U active rem k acc) =
        pluharBoundLt1.sumPos v pos U active rem k (ofQ acc)
  | 0, _, _ => rfl
  | r + 1, k, acc => by
    dsimp [PropBLowerM6Ge65.pluharBoundLt1.sumPos, pluharBoundLt1.sumPos]
    have hs : ofQ (PropBLowerM6Ge65.addQ acc (PropBLowerM6Ge65.posCriticalBound v U pos active k)) =
        addQ (ofQ acc) (posCriticalBound v U pos active k) := by
      rw [addQ_eq, posCriticalBound_eq]
    rw [← hs]
    exact sumPos_eq v U pos active r (k + 1) _

private theorem pluharBoundLt1_eq (n v : Nat) (pos : List Nat) (entries : List (Nat × Nat)) :
    PropBLowerM6Ge65.pluharBoundLt1 n v pos entries = pluharBoundLt1 n v pos entries := by
  dsimp [PropBLowerM6Ge65.pluharBoundLt1, pluharBoundLt1]
  have hpop : PropBLowerM6Ge65.popcount4 = popcount4 := rfl
  rw [hpop]
  have hs := sumPos_eq v (v - pos.length) pos
    (entries.filterMap fun x =>
      if x.2 = 0 then none else
        if popcount4 x.1 ≤ n then some (x.1, x.2, n - popcount4 x.1) else none)
    v 1 ⟨0, 1⟩
  have hlt : ∀ q, PropBLowerM6Ge65.ltOneQ q = ltOneQ (ofQ q) := fun _ => rfl
  rw [hlt, hs]; rfl

private theorem proveTripleFree_eq (n m v : Nat) : ∀ fuel degs,
    PropBLowerM6Ge65.proveTripleFree n m v fuel degs = proveTripleFree n m v fuel degs
  | 0, _ => rfl
  | fuel + 1, degs => by
    unfold PropBLowerM6Ge65.proveTripleFree proveTripleFree
    dsimp only
    have htf : PropBLowerM6Ge65.tripleFreeEntries m (PropBLowerM6Ge65.orderCenter degs) =
        tripleFreeEntries m (orderCenter degs) := rfl
    have hcp : PropBLowerM6Ge65.centeredPos = centeredPos := rfl
    rw [htf, hcp]
    cases tripleFreeEntries m (orderCenter degs) with
    | none => rfl
    | some ent =>
      dsimp only
      rw [pluharBoundLt1_eq]
      split
      · rfl
      · cases degs with
        | nil => rfl
        | cons d1 tl =>
          dsimp only
          simp only [choose_eq]
          split
          · rfl
          · split
            · rfl
            · apply list_all_eq
              intro dNext
              split
              · rfl
              · exact proveTripleFree_eq n m v fuel _

private theorem checkM6ActiveD1_eq (v d1 : Nat) :
    PropBLowerM6Ge65.checkM6ActiveD1 v d1 = checkM6ActiveD1 v d1 := by
  dsimp [PropBLowerM6Ge65.checkM6ActiveD1, checkM6ActiveD1,
    PropBLowerM6Ge65.proveCaseABAt, proveCaseABAt,
    PropBLowerM6Ge65.proveEoutAtD, proveEoutAtD,
    PropBLowerM6Ge65.checkS3PermLt1, checkS3PermLt1]
  have hcp : PropBLowerM6Ge65.centeredPos = centeredPos := rfl
  simp only [hcp, choose_eq, pluharBoundLt1_eq, proveTripleFree_eq]

private theorem checkM6ActiveV_eq (v : Nat) :
    PropBLowerM6Ge65.checkM6ActiveV v = checkM6ActiveV v := by
  dsimp [PropBLowerM6Ge65.checkM6ActiveV, checkM6ActiveV]
  apply list_all_eq
  intro d1
  exact checkM6ActiveD1_eq v d1

theorem PropertyBLowerBoundM6Ge65Proved.theoremProved :
    PropertyBLowerBoundM6Ge65.Statement := by
  have h := PropBLowerM6Ge65.propertyB_m6_ge_65_all_v
  refine ⟨?_, ?_, h.2.2⟩
  · rw [← list_all_eq _ (fun v => decide (64 < PropBLowerM6Ge65.randomColoringLB 6 v))
      (fun v => decide (64 < randomColoringLB 6 v)) (fun v => by rw [randomColoringLB_eq])]
    exact h.1
  · rw [← list_all_eq _ PropBLowerM6Ge65.checkM6ActiveV checkM6ActiveV checkM6ActiveV_eq]
    exact h.2.1
