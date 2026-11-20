/-!
# SingleRuleK3: Machine-Checked Single-Rule `K3Prog` Top-Down Pyramid Compiler (Lean 4)

Formalizes the algebraic, inductive, and zero-table evaluative foundations of the
**Single-Rule `K3Program` Pyramid Compiler**
(`1 Seed K₃ → 79 Prime Boundary Tangles (+ 19 Prime Configs) → 633 Configurations`):

1. **Four-Color Klein Group & The 1-Swap Forced-Color Theorem (`Color4`, `fourthColor`)**:
   - Defines `Color4 := Fin 4` equipped with Klein 4-group XOR (`a ^^^ b`) and proves group
     commutativity, associativity, and self-inverse laws.
   - Proves `oneSwap_forcedColor_unique`: whenever `a, b, c : Color4` are pairwise distinct,
     the unique 4th color `d` avoiding `{a, b, c}` is `a ^^^ b ^^^ c`.
   - Proves `exists_color_avoiding_three`: for any `a, b, c : Color4`, there exists `z : Color4`
     avoiding `{a, b, c}`, powering the 2-triangle spoke/quotient-edge gadget.

2. **Inductive Single-Rule Program `K3Prog` & Global / Quotient Semantics**:
   - Defines `K3Prog` with just three constructors:
     * `seedK3 (u v w : Nat)` — initial triangle `{u, v, w}` (`Tier 0` root axiom)
     * `glueK3 (p : K3Prog) (a b w : Nat)` — attach triangle `(a, b, w)` (unifying Ear Snip,
       Boundary 1-Swap, and Wheel/Polygon Zip into a single constructor!)
     * `forgetVertex (p : K3Prog) (h : Nat)` — existentially project out a completed interior
       hub `h` from the active frontier state while preserving global extendability!
   - Proves `validProgColoring_iff_allTriangles`, `validProgColoring_mapVerts_iff` (functorial
     semantics for contracted C-quotients `K / X`), and `spokeGadget_iff` (proving `K3Prog`
     expresses single hinge spokes and quotient edges with zero extra constructors).

3. **Bounded-Frontier Zero-Table Evaluators & Fundamental Soundness & Completeness Theorem**:
   - Defines the bounded-frontier evaluator `evalK3Prog` and the `S₄`-symmetry-broken single-seed
     evaluator `evalK3ProgCanon` (`0` lookup tables!).
   - Proves `forgetVertex_sound_complete`, `evalK3Prog_iff_validColoring`, and
     `evalK3ProgCanon_iff_validColoring` by structural induction on `K3Prog` with **zero `sorry`**,
     **zero custom axioms**, and **zero `native_decide`**.

4. **Pure Kernel `decide` Derivations from `seedK3`**:
   - Certifies concrete `K3Prog` derivations directly from `seedK3`:
     * `C_01` (`K₃`, Tier 0/1 root seed) and `C_02` (`W₅`, 1 buried deg-5 hub via `forgetVertex`),
     * `Birkhoff` (`0.7322`, `pool_id = 0`, `r = 6, m = 4`) — both exact `Ext(K)` equivalence
       against monolithic backtracking and full Temperley-Lieb D-reducibility,
     * `P_00` (`0.79077722`, `pool_id = 7`, `r = 8, m = 6`, prime `W₅` configuration) — exact
       `Ext(P_00)` equivalence (`104` classes) and full D-reducibility directly from `seedK3`,
     * Prime tangle atoms `L_00`, `M_00` (with `u_hinge` spoke gadget!), and `R_00` synthesized
       from `seedK3` (`0` stored tables!) + compositional D-reducibility of `L_00 ∘ R_00` (`2.122`).
-/

namespace SingleRuleK3

/-! ## 1. `Color4 := Fin 4`, Klein 4-Group XOR, and the 1-Swap Forced-Color Theorem -/

abbrev Color4 := Fin 4

def fin4List : List Color4 := [0, 1, 2, 3]

theorem mem_fin4List (c : Color4) : c ∈ fin4List := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 => decide +revert
  | n + 4 => omega

theorem xor_lt_four (a b : Color4) : a.val ^^^ b.val < 4 := by
  rcases a with ⟨va, ha⟩
  rcases b with ⟨vb, hb⟩
  match va, vb with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide +revert
  | va + 4, _ => omega
  | _, vb + 4 => omega

/-- Klein 4-group XOR (`ℤ₂ × ℤ₂`) on `Color4`. -/
def colorXor (a b : Color4) : Color4 :=
  ⟨a.val ^^^ b.val, xor_lt_four a b⟩

instance : HXor Color4 Color4 Color4 where
  hXor := colorXor

/-- The unique 4th color avoiding `{a, b, c}` when `a, b, c` are pairwise distinct.
Note: `evalGlueStep` tests pairwise distinctness via `properTri` directly rather than calling
`fourthColor` on unconstrained triples. -/
def fourthColor (a b c : Color4) : Color4 :=
  a ^^^ b ^^^ c

/-- Single atomic proper-coloring law of a `K₃` triangle. -/
def properTri (ca cb cc : Color4) : Bool :=
  (ca != cb) && (cb != cc) && (ca != cc)

def allColor3Check (p : Color4 → Color4 → Color4 → Bool) : Bool :=
  fin4List.all fun a =>
    fin4List.all fun b =>
      fin4List.all fun c => p a b c

def allColor4Check (p : Color4 → Color4 → Color4 → Color4 → Bool) : Bool :=
  fin4List.all fun a =>
    fin4List.all fun b =>
      fin4List.all fun c =>
        fin4List.all fun d => p a b c d

theorem allColor3Check_iff (p : Color4 → Color4 → Color4 → Bool) :
    allColor3Check p = true ↔ ∀ a b c : Color4, p a b c = true := by
  simp only [allColor3Check, List.all_eq_true]
  constructor
  · intro h a b c
    exact h a (mem_fin4List a) b (mem_fin4List b) c (mem_fin4List c)
  · intro h a _ b _ c _
    exact h a b c

theorem allColor4Check_iff (p : Color4 → Color4 → Color4 → Color4 → Bool) :
    allColor4Check p = true ↔ ∀ a b c d : Color4, p a b c d = true := by
  simp only [allColor4Check, List.all_eq_true]
  constructor
  · intro h a b c d
    exact h a (mem_fin4List a) b (mem_fin4List b) c (mem_fin4List c) d (mem_fin4List d)
  · intro h a _ b _ c _ d _
    exact h a b c d

@[simp] theorem colorXor_self (a : Color4) : a ^^^ a = (0 : Color4) := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 => decide +revert
  | n + 4 => omega

theorem colorXor_comm_check :
    allColor3Check (fun a b _ => (a ^^^ b) == (b ^^^ a)) = true := by
  decide

theorem colorXor_comm (a b : Color4) : a ^^^ b = b ^^^ a :=
  eq_of_beq ((allColor3Check_iff _).1 colorXor_comm_check a b 0)

theorem colorXor_assoc_check :
    allColor3Check (fun a b c => ((a ^^^ b) ^^^ c) == (a ^^^ (b ^^^ c))) = true := by
  decide

theorem colorXor_assoc (a b c : Color4) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  eq_of_beq ((allColor3Check_iff _).1 colorXor_assoc_check a b c)

theorem oneSwap_forcedColor_check :
    allColor4Check (fun a b c d =>
      !properTri a b c ||
      (((d != a) && (d != b) && (d != c)) == (d == fourthColor a b c))) = true := by
  decide

/-- **The 1-Swap Forced-Color Theorem**:
Whenever `a, b, c : Color4` are pairwise distinct (`a ≠ b`, `b ≠ c`, `a ≠ c`), a color
`d : Color4` avoids `{a, b, c}` if and only if `d = fourthColor a b c = a ^^^ b ^^^ c`. -/
theorem oneSwap_forcedColor_unique {a b c : Color4}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (d : Color4) :
    (d ≠ a ∧ d ≠ b ∧ d ≠ c) ↔ d = a ^^^ b ^^^ c := by
  have hrow := (allColor4Check_iff _).1 oneSwap_forcedColor_check a b c d
  have hpt : properTri a b c = true := by
    simp [properTri, hab, hbc, hac]
  rw [hpt] at hrow
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
  constructor
  · rintro ⟨hda, hdb, hdc⟩
    have hL : ((d != a) && (d != b) && (d != c)) = true := by
      simp [hda, hdb, hdc]
    have hR : (d == fourthColor a b c) = true := hrow ▸ hL
    exact eq_of_beq hR
  · intro hd
    have hR : (d == fourthColor a b c) = true := beq_iff_eq.2 hd
    have hL : ((d != a) && (d != b) && (d != c)) = true := hrow.symm ▸ hR
    simp only [Bool.and_eq_true, bne_iff_ne] at hL
    exact ⟨hL.1.1, hL.1.2, hL.2⟩

/-- Corollary: `fourthColor a b c` strictly avoids `{a, b, c}` whenever `a, b, c` are distinct. -/
theorem fourthColor_avoids {a b c : Color4} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    fourthColor a b c ≠ a ∧ fourthColor a b c ≠ b ∧ fourthColor a b c ≠ c :=
  (oneSwap_forcedColor_unique hab hbc hac (fourthColor a b c)).2 rfl

theorem exists_avoiding_three_check :
    allColor3Check (fun a b c =>
      fin4List.any fun z => (z != a) && (z != b) && (z != c)) = true := by
  decide

/-- **3-Color Avoidance Lemma**: for ANY three colors `a, b, c : Color4` (distinct or not),
there exists `z : Color4` distinct from all three. -/
theorem exists_color_avoiding_three (a b c : Color4) :
    ∃ z : Color4, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have h := (allColor3Check_iff _).1 exists_avoiding_three_check a b c
  rw [List.any_eq_true] at h
  obtain ⟨z, _, hz⟩ := h
  simp only [Bool.and_eq_true, bne_iff_ne] at hz
  exact ⟨z, hz.1.1, hz.1.2, hz.2⟩

/-! ## 2. Inductive Single-Rule Program `K3Prog` & Global / Quotient Semantics -/

/-- Inductive **Single-Rule `K₃` Program**:
* `seedK3 u v w`: initial triangle `{u, v, w}` (Tier 0 root seed)
* `glueK3 p a b w`: attach triangle `(a, b, w)` onto the constructed graph (subsuming Ear Snip,
  Boundary 1-Swap, and Wheel/Polygon Zip in one single constructor!)
* `forgetVertex p h`: existentially project out completed interior hub `h` from the active
  frontier while preserving global 4-coloring extendability! -/
inductive K3Prog where
  | seedK3 (u v w : Nat) : K3Prog
  | glueK3 (p : K3Prog) (a b w : Nat) : K3Prog
  | forgetVertex (p : K3Prog) (h : Nat) : K3Prog
deriving DecidableEq, Repr

/-- Functional update of a global vertex coloring at `h`. -/
def updateCol (col : Nat → Color4) (h : Nat) (ch : Color4) (x : Nat) : Color4 :=
  if x = h then ch else col x

@[simp] theorem updateCol_same (col : Nat → Color4) (h : Nat) (ch : Color4) :
    updateCol col h ch h = ch := by
  simp [updateCol]

@[simp] theorem updateCol_ne (col : Nat → Color4) {h x : Nat} (ch : Color4) (hne : x ≠ h) :
    updateCol col h ch x = col x := by
  simp [updateCol, hne]

/-- Denotational global 4-coloring semantics of a `K3Prog`. -/
def ValidProgColoring : K3Prog → (Nat → Color4) → Prop
  | .seedK3 u v w, col =>
      properTri (col u) (col v) (col w) = true
  | .glueK3 p a b w, col =>
      ValidProgColoring p col ∧ properTri (col a) (col b) (col w) = true
  | .forgetVertex p h, col =>
      ∃ ch : Color4, ValidProgColoring p (updateCol col h ch)

/-- Predicate testing whether `p` is a pure triangle-gluing program (no `forgetVertex` yet). -/
def noForget : K3Prog → Bool
  | .seedK3 _ _ _ => true
  | .glueK3 p _ _ _ => noForget p
  | .forgetVertex _ _ => false

/-- Extract the explicit list of glued triangles from a pure `K3Prog`. -/
def trianglesOf : K3Prog → List (Nat × Nat × Nat)
  | .seedK3 u v w => [(u, v, w)]
  | .glueK3 p a b w => (a, b, w) :: trianglesOf p
  | .forgetVertex p _ => trianglesOf p

/-- For any pure triangle-gluing program (`noForget p = true`), `ValidProgColoring p col`
is literally proper 4-coloring of every glued triangle in `trianglesOf p`. -/
theorem validProgColoring_iff_allTriangles (p : K3Prog) (col : Nat → Color4)
    (hNF : noForget p = true) :
    ValidProgColoring p col ↔
      ∀ t ∈ trianglesOf p, properTri (col t.1) (col t.2.1) (col t.2.2) = true := by
  induction p with
  | seedK3 u v w =>
      simp [ValidProgColoring, trianglesOf]
  | glueK3 q a b w ih =>
      simp only [noForget] at hNF
      simp only [ValidProgColoring, trianglesOf, List.mem_cons, forall_eq_or_imp]
      rw [ih hNF, and_comm]
  | forgetVertex _ _ =>
      simp [noForget] at hNF

/-- Apply a vertex quotient map `qX : Nat → Nat` (modeling C-reducibility contractions `K / X`)
across a `K3Prog`. -/
def K3Prog.mapVerts (qX : Nat → Nat) : K3Prog → K3Prog
  | .seedK3 u v w => .seedK3 (qX u) (qX v) (qX w)
  | .glueK3 p a b w => .glueK3 (p.mapVerts qX) (qX a) (qX b) (qX w)
  | .forgetVertex p h => .forgetVertex (p.mapVerts qX) (qX h)

/-- **Functorial Quotient Semantics (`K / X`)**:
For any pure `K3Prog` (`noForget p = true`) and contraction map `qX : Nat → Nat`, a quotient
coloring `colQ` is valid on `p.mapVerts qX` iff the pulled-back coloring `colQ ∘ qX` is valid on `p`. -/
theorem validProgColoring_mapVerts_iff (p : K3Prog) (qX : Nat → Nat) (colQ : Nat → Color4)
    (hNF : noForget p = true) :
    ValidProgColoring (p.mapVerts qX) colQ ↔ ValidProgColoring p (colQ ∘ qX) := by
  induction p with
  | seedK3 _ _ _ =>
      rfl
  | glueK3 _ _ _ _ ih =>
      simp only [noForget] at hNF
      simp only [K3Prog.mapVerts, ValidProgColoring, Function.comp_apply]
      rw [ih hNF]
  | forgetVertex _ _ =>
      simp [noForget] at hNF

/-- Syntactic check that vertex `z` does not appear anywhere in `p`. -/
def mentionsVertex : K3Prog → Nat → Bool
  | .seedK3 u v w, z => (u == z) || (v == z) || (w == z)
  | .glueK3 p a b w, z => mentionsVertex p z || (a == z) || (b == z) || (w == z)
  | .forgetVertex p h, z => mentionsVertex p z || (h == z)

theorem validProgColoring_update_unused (p : K3Prog) (col : Nat → Color4) (z : Nat) (cz : Color4)
    (hUnused : mentionsVertex p z = false) :
    ValidProgColoring p (updateCol col z cz) ↔ ValidProgColoring p col := by
  induction p generalizing col with
  | seedK3 u v w =>
      simp only [mentionsVertex, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnused
      obtain ⟨⟨huz, hvz⟩, hwz⟩ := hUnused
      simp [ValidProgColoring, updateCol_ne col cz huz, updateCol_ne col cz hvz, updateCol_ne col cz hwz]
  | glueK3 q a b w ih =>
      simp only [mentionsVertex, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnused
      obtain ⟨⟨⟨hq, haz⟩, hbz⟩, hwz⟩ := hUnused
      simp only [ValidProgColoring, updateCol_ne col cz haz, updateCol_ne col cz hbz, updateCol_ne col cz hwz]
      rw [ih col hq]
  | forgetVertex q h ih =>
      simp only [mentionsVertex, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnused
      obtain ⟨hq, hhz⟩ := hUnused
      simp only [ValidProgColoring]
      constructor
      · rintro ⟨ch, hVal⟩
        have hComm : updateCol (updateCol col z cz) h ch = updateCol (updateCol col h ch) z cz := by
          funext x
          by_cases hxh : x = h
          · subst hxh; simp [updateCol, hhz]
          · by_cases hxz : x = z
            · subst hxz; simp [updateCol, hxh]
            · simp [updateCol, hxh, hxz]
        rw [hComm] at hVal
        exact ⟨ch, (ih (updateCol col h ch) hq).1 hVal⟩
      · rintro ⟨ch, hVal⟩
        have hComm : updateCol (updateCol col h ch) z cz = updateCol (updateCol col z cz) h ch := by
          funext x
          by_cases hxh : x = h
          · subst hxh; simp [updateCol, hhz]
          · by_cases hxz : x = z
            · subst hxz; simp [updateCol, hxh]
            · simp [updateCol, hxh, hxz]
        exact ⟨ch, hComm ▸ (ih (updateCol col h ch) hq).2 hVal⟩

/-- **2-Triangle Spoke / Quotient-Edge Gadget**:
Encodes a single proper-coloring edge `(a, w)` (such as `M_00`'s `u_hinge` spoke or a merged
edge in `K / X`) using **purely** `glueK3` + `forgetVertex` and one fresh helper vertex `z`! -/
def spokeGadget (p : K3Prog) (a b w z : Nat) : K3Prog :=
  .forgetVertex (.glueK3 (.glueK3 p a b z) a z w) z

theorem spokeGadget_iff (p : K3Prog) (a b w z : Nat) (col : Nat → Color4)
    (hUnused : mentionsVertex p z = false) (haz : a ≠ z) (hbz : b ≠ z) (hwz : w ≠ z) :
    ValidProgColoring (spokeGadget p a b w z) col ↔
      ValidProgColoring p col ∧ col a ≠ col b ∧ col a ≠ col w := by
  simp only [spokeGadget, ValidProgColoring]
  constructor
  · rintro ⟨cz, ⟨hp, htri1⟩, htri2⟩
    have hp' : ValidProgColoring p col :=
      (validProgColoring_update_unused p col z cz hUnused).1 hp
    simp only [properTri, updateCol_ne col cz haz, updateCol_ne col cz hbz,
      updateCol_ne col cz hwz, updateCol_same, Bool.and_eq_true, bne_iff_ne] at htri1 htri2
    exact ⟨hp', htri1.1.1, htri2.2⟩
  · rintro ⟨hp, hab, haw⟩
    obtain ⟨cz, hza, hzb, hzw⟩ := exists_color_avoiding_three (col a) (col b) (col w)
    refine ⟨cz, ⟨?_, ?_⟩, ?_⟩
    · exact (validProgColoring_update_unused p col z cz hUnused).2 hp
    · simp [properTri, updateCol_ne col cz haz, updateCol_ne col cz hbz, updateCol_same,
        hab, Ne.symm hza, Ne.symm hzb]
    · simp [properTri, updateCol_ne col cz haz, updateCol_ne col cz hwz, updateCol_same,
        haw, Ne.symm hza, hzw]

/-! ## 3. Bounded-Frontier Zero-Table Evaluators & Fundamental Soundness / Completeness -/

abbrev FrontierState := List (Nat × Color4)

def lookupCol : FrontierState → Nat → Option Color4
  | [], _ => none
  | (x, c) :: rest, v => if x == v then some c else lookupCol rest v

def extendVar (v : Nat) (st : FrontierState) : List FrontierState :=
  match lookupCol st v with
  | some _ => [st]
  | none => fin4List.map fun c => (v, c) :: st

def checkTriOnState (a b w : Nat) (st : FrontierState) : Bool :=
  match lookupCol st a, lookupCol st b, lookupCol st w with
  | some ca, some cb, some cw => properTri ca cb cw
  | _, _, _ => false

def evalGlueStep (a b w : Nat) (rows : List FrontierState) : List FrontierState :=
  rows.flatMap fun st0 =>
    (extendVar a st0).flatMap fun st1 =>
      (extendVar b st1).flatMap fun st2 =>
        (extendVar w st2).filter (checkTriOnState a b w)

def eraseVar (h : Nat) (st : FrontierState) : FrontierState :=
  st.filter fun p => p.1 != h

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if rest.elem x then rest else x :: rest

def evalForgetStep (h : Nat) (rows : List FrontierState) : List FrontierState :=
  dedupList (rows.map (eraseVar h))

/-- **Bounded-Frontier `K3Prog` Evaluator** (all `24` proper `K₃` seed states, `0` lookup tables!). -/
def evalK3Prog : K3Prog → List FrontierState
  | .seedK3 u v w => evalGlueStep u v w [[]]
  | .glueK3 p a b w => evalGlueStep a b w (evalK3Prog p)
  | .forgetVertex p h => evalForgetStep h (evalK3Prog p)

/-- **`S₄`-Canonical Bounded-Frontier `K3Prog` Evaluator** (single `(0, 1, 2)` seed state!). -/
def evalK3ProgCanon : K3Prog → List FrontierState
  | .seedK3 u v w =>
      if (u != v) && (v != w) && (u != w) then
        [[(w, 2), (v, 1), (u, 0)]]
      else
        []
  | .glueK3 p a b w => evalGlueStep a b w (evalK3ProgCanon p)
  | .forgetVertex p h => evalForgetStep h (evalK3ProgCanon p)

/-- Consistency of a frontier state `st` with a global coloring `col`. -/
def Consistent (st : FrontierState) (col : Nat → Color4) : Prop :=
  ∀ x c, (x, c) ∈ st → col x = c

/-- Functional (at-most-one-color-per-vertex) invariant of a frontier state. -/
def Functional (st : FrontierState) : Prop :=
  ∀ x c1 c2, (x, c1) ∈ st → (x, c2) ∈ st → c1 = c2

theorem mem_dedupList {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    y ∈ dedupList xs ↔ y ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [dedupList]
      split
      · next hElem =>
          have hx : x ∈ dedupList rest := List.mem_of_elem_eq_true hElem
          constructor
          · intro hy
            exact List.mem_cons_of_mem x (ih.1 hy)
          · intro hy
            rcases List.mem_cons.1 hy with rfl | hrest
            · exact hx
            · exact ih.2 hrest
      · next _ =>
          simp only [List.mem_cons, ih]

theorem lookupCol_eq_some_mem :
    ∀ (st : FrontierState) (v : Nat) (c : Color4),
      lookupCol st v = some c → (v, c) ∈ st
  | [], _, _, h => by simp [lookupCol] at h
  | (x, c0) :: rest, v, c, h => by
      simp only [lookupCol] at h
      split at h
      · next hxv =>
          injection h with hc
          have hEq : x = v := eq_of_beq hxv
          subst hEq hc
          exact List.mem_cons_self
      · next _ =>
          exact List.mem_cons_of_mem _ (lookupCol_eq_some_mem rest v c h)

theorem lookupCol_eq_none_iff :
    ∀ (st : FrontierState) (v : Nat),
      lookupCol st v = none ↔ ∀ c : Color4, (v, c) ∉ st
  | [], _ => by simp [lookupCol]
  | (x, c0) :: rest, v => by
      simp only [lookupCol]
      split
      · next hxv =>
          have hEq : x = v := eq_of_beq hxv
          subst hEq
          constructor
          · intro h; nomatch h
          · intro hAll; exact False.elim (hAll c0 List.mem_cons_self)
      · next hxv =>
          rw [lookupCol_eq_none_iff rest v]
          have hNe : x ≠ v := fun he => hxv (beq_iff_eq.2 he)
          constructor
          · intro hNone c hMem
            rcases List.mem_cons.1 hMem with hHead | hTail
            · injection hHead with h1 _
              exact hNe h1.symm
            · exact hNone c hTail
          · intro hAll c hTail
            exact hAll c (List.mem_cons_of_mem _ hTail)

theorem extendVar_functional {v : Nat} {st st' : FrontierState}
    (hFunc : Functional st) (hMem : st' ∈ extendVar v st) :
    Functional st' := by
  unfold extendVar at hMem
  cases hLook : lookupCol st v with
  | some _ =>
      rw [hLook, List.mem_singleton] at hMem
      subst hMem
      exact hFunc
  | none =>
      rw [hLook, List.mem_map] at hMem
      obtain ⟨c, _, rfl⟩ := hMem
      have hAbsent := (lookupCol_eq_none_iff st v).1 hLook
      intro x c1 c2 hm1 hm2
      rcases List.mem_cons.1 hm1 with h1 | h1 <;> rcases List.mem_cons.1 hm2 with h2 | h2
      · injection h1 with _ hc1; injection h2 with _ hc2; exact hc1.trans hc2.symm
      · injection h1 with hxv _; subst hxv; exact False.elim (hAbsent c2 h2)
      · injection h2 with hxv _; subst hxv; exact False.elim (hAbsent c1 h1)
      · exact hFunc x c1 c2 h1 h2

theorem extendVar_sound {v : Nat} {st st' : FrontierState} {col : Nat → Color4}
    (hMem : st' ∈ extendVar v st) (hCons : Consistent st' col) :
    Consistent st col ∧ lookupCol st' v = some (col v) := by
  unfold extendVar at hMem
  cases hLook : lookupCol st v with
  | some c0 =>
      rw [hLook, List.mem_singleton] at hMem
      subst hMem
      have hIn := lookupCol_eq_some_mem st' v c0 hLook
      have hEq := hCons v c0 hIn
      exact ⟨hCons, by rw [hLook, hEq]⟩
  | none =>
      rw [hLook, List.mem_map] at hMem
      obtain ⟨c, _, rfl⟩ := hMem
      have hTail : Consistent st col := fun x cx hx => hCons x cx (List.mem_cons_of_mem _ hx)
      have hHead : col v = c := hCons v c List.mem_cons_self
      exact ⟨hTail, by simp [lookupCol, hHead]⟩

theorem extendVar_complete (v : Nat) (st : FrontierState) (col : Nat → Color4)
    (hCons : Consistent st col) :
    ∃ st' ∈ extendVar v st, Consistent st' col ∧ lookupCol st' v = some (col v) := by
  unfold extendVar
  cases hLook : lookupCol st v with
  | some c0 =>
      have hIn := lookupCol_eq_some_mem st v c0 hLook
      have hEq := hCons v c0 hIn
      exact ⟨st, List.mem_singleton.2 rfl, hCons, by rw [hLook, hEq]⟩
  | none =>
      refine ⟨(v, col v) :: st, List.mem_map.2 ⟨col v, mem_fin4List (col v), rfl⟩, ?_, ?_⟩
      · intro x cx hm
        rcases List.mem_cons.1 hm with hHd | hTl
        · injection hHd with hxv hcx; subst hxv hcx; rfl
        · exact hCons x cx hTl
      · simp [lookupCol]

theorem lookupCol_eq_of_consistent {st : FrontierState} {col : Nat → Color4} {v : Nat} {c : Color4}
    (hCons : Consistent st col) (hLook : lookupCol st v = some c) :
    c = col v :=
  (hCons v c (lookupCol_eq_some_mem st v c hLook)).symm

theorem lookupCol_some_of_mem_functional {st : FrontierState} {v : Nat} {c : Color4}
    (hFunc : Functional st) (hMem : (v, c) ∈ st) :
    lookupCol st v = some c := by
  cases hLook : lookupCol st v with
  | some c' =>
      have hm' := lookupCol_eq_some_mem st v c' hLook
      rw [hFunc v c' c hm' hMem]
  | none =>
      exact False.elim ((lookupCol_eq_none_iff st v).1 hLook c hMem)

theorem evalGlueStep_functional {a b w : Nat} {rows : List FrontierState}
    (hFunc : ∀ st ∈ rows, Functional st) :
    ∀ st' ∈ evalGlueStep a b w rows, Functional st' := by
  intro st3 hMem
  simp only [evalGlueStep, List.mem_flatMap, List.mem_filter] at hMem
  obtain ⟨st0, h0, st1, h1, st2, h2, h3, _⟩ := hMem
  exact extendVar_functional (extendVar_functional (extendVar_functional (hFunc st0 h0) h1) h2) h3

theorem evalForgetStep_functional {h : Nat} {rows : List FrontierState}
    (hFunc : ∀ st ∈ rows, Functional st) :
    ∀ st' ∈ evalForgetStep h rows, Functional st' := by
  intro st' hMem
  rw [evalForgetStep, mem_dedupList, List.mem_map] at hMem
  obtain ⟨st, hst, rfl⟩ := hMem
  intro x c1 c2 hm1 hm2
  rw [eraseVar, List.mem_filter] at hm1 hm2
  exact hFunc st hst x c1 c2 hm1.1 hm2.1

theorem evalGlueStep_sound_complete (a b w : Nat) (rows : List FrontierState)
    (hFunc : ∀ st ∈ rows, Functional st) (col : Nat → Color4) :
    (∃ st' ∈ evalGlueStep a b w rows, Consistent st' col) ↔
      (∃ st ∈ rows, Consistent st col) ∧ properTri (col a) (col b) (col w) = true := by
  constructor
  · rintro ⟨st3, hMem, hCons3⟩
    simp only [evalGlueStep, List.mem_flatMap, List.mem_filter] at hMem
    obtain ⟨st0, h0, st1, h1, st2, h2, h3, hTri⟩ := hMem
    obtain ⟨hCons2, _⟩ := extendVar_sound h3 hCons3
    obtain ⟨hCons1, _⟩ := extendVar_sound h2 hCons2
    obtain ⟨hCons0, _⟩ := extendVar_sound h1 hCons1
    refine ⟨⟨st0, h0, hCons0⟩, ?_⟩
    unfold checkTriOnState at hTri
    cases hLa3 : lookupCol st3 a with
    | none => simp [hLa3] at hTri
    | some ca =>
      cases hLb3 : lookupCol st3 b with
      | none => simp [hLa3, hLb3] at hTri
      | some cb =>
        cases hLw3 : lookupCol st3 w with
        | none => simp [hLa3, hLb3, hLw3] at hTri
        | some cw =>
          simp only [hLa3, hLb3, hLw3] at hTri
          rw [← lookupCol_eq_of_consistent hCons3 hLa3,
              ← lookupCol_eq_of_consistent hCons3 hLb3,
              ← lookupCol_eq_of_consistent hCons3 hLw3]
          exact hTri
  · rintro ⟨⟨st0, h0, hCons0⟩, hProper⟩
    obtain ⟨st1, h1, hCons1, hLa1⟩ := extendVar_complete a st0 col hCons0
    obtain ⟨st2, h2, hCons2, hLb2⟩ := extendVar_complete b st1 col hCons1
    obtain ⟨st3, h3, hCons3, hLw3⟩ := extendVar_complete w st2 col hCons2
    have hFunc1 := extendVar_functional (hFunc st0 h0) h1
    have hFunc2 := extendVar_functional hFunc1 h2
    have hFunc3 := extendVar_functional hFunc2 h3
    have hInA1 : (a, col a) ∈ st1 := lookupCol_eq_some_mem st1 a (col a) hLa1
    have hInA2 : (a, col a) ∈ st2 := by
      unfold extendVar at h2
      cases htmp : lookupCol st1 b with
      | some _ => rw [htmp, List.mem_singleton] at h2; subst h2; exact hInA1
      | none => rw [htmp, List.mem_map] at h2; obtain ⟨_, _, rfl⟩ := h2; exact List.mem_cons_of_mem _ hInA1
    have hInA3 : (a, col a) ∈ st3 := by
      unfold extendVar at h3
      cases htmp : lookupCol st2 w with
      | some _ => rw [htmp, List.mem_singleton] at h3; subst h3; exact hInA2
      | none => rw [htmp, List.mem_map] at h3; obtain ⟨_, _, rfl⟩ := h3; exact List.mem_cons_of_mem _ hInA2
    have hInB2 : (b, col b) ∈ st2 := lookupCol_eq_some_mem st2 b (col b) hLb2
    have hInB3 : (b, col b) ∈ st3 := by
      unfold extendVar at h3
      cases htmp : lookupCol st2 w with
      | some _ => rw [htmp, List.mem_singleton] at h3; subst h3; exact hInB2
      | none => rw [htmp, List.mem_map] at h3; obtain ⟨_, _, rfl⟩ := h3; exact List.mem_cons_of_mem _ hInB2
    have hLa3 := lookupCol_some_of_mem_functional hFunc3 hInA3
    have hLb3 := lookupCol_some_of_mem_functional hFunc3 hInB3
    refine ⟨st3, ?_, hCons3⟩
    simp only [evalGlueStep, List.mem_flatMap, List.mem_filter]
    refine ⟨st0, h0, st1, h1, st2, h2, h3, ?_⟩
    simp [checkTriOnState, hLa3, hLb3, hLw3, hProper]

/-- **Existential Hub-Forgetting Soundness & Completeness Lemma (`forgetVertex`)**:
Projecting out vertex `h` via `eraseVar h` + `dedupList` accepts `col` if and only if there
exists an interior color `ch : Color4` for `h` such that `updateCol col h ch` is accepted
prior to forgetting `h`! -/
theorem forgetVertex_sound_complete (h : Nat) (rows : List FrontierState)
    (hFunc : ∀ st ∈ rows, Functional st) (col : Nat → Color4) :
    (∃ st' ∈ evalForgetStep h rows, Consistent st' col) ↔
      ∃ ch : Color4, ∃ st ∈ rows, Consistent st (updateCol col h ch) := by
  simp only [evalForgetStep, mem_dedupList, List.mem_map]
  constructor
  · rintro ⟨_, ⟨st, hst, rfl⟩, hConsErase⟩
    have hF := hFunc st hst
    cases hLook : lookupCol st h with
    | some ch =>
        have hInH := lookupCol_eq_some_mem st h ch hLook
        refine ⟨ch, st, hst, ?_⟩
        intro x cx hx
        by_cases hxh : x = h
        · subst hxh
          rw [updateCol_same]
          exact hF x ch cx hInH hx
        · rw [updateCol_ne col ch hxh]
          apply hConsErase x cx
          rw [eraseVar, List.mem_filter]
          exact ⟨hx, bne_iff_ne.2 hxh⟩
    | none =>
        have hAbs := (lookupCol_eq_none_iff st h).1 hLook
        refine ⟨0, st, hst, ?_⟩
        intro x cx hx
        have hxh : x ≠ h := fun he => by subst he; exact hAbs cx hx
        rw [updateCol_ne col 0 hxh]
        apply hConsErase x cx
        rw [eraseVar, List.mem_filter]
        exact ⟨hx, bne_iff_ne.2 hxh⟩
  · rintro ⟨ch, st, hst, hConsUpd⟩
    refine ⟨eraseVar h st, ⟨st, hst, rfl⟩, ?_⟩
    intro x cx hx
    rw [eraseVar, List.mem_filter] at hx
    have hxh : x ≠ h := bne_iff_ne.1 hx.2
    have hEq := hConsUpd x cx hx.1
    rw [updateCol_ne col ch hxh] at hEq
    exact hEq

theorem evalK3Prog_functional : ∀ (p : K3Prog) (st : FrontierState),
    st ∈ evalK3Prog p → Functional st
  | .seedK3 _ _ _, st, hMem =>
      evalGlueStep_functional
        (by intro s hs; rw [List.mem_singleton] at hs; subst hs; intro _ _ _ h _; simp at h)
        st hMem
  | .glueK3 p _ _ _, st, hMem =>
      evalGlueStep_functional (evalK3Prog_functional p) st hMem
  | .forgetVertex p _, st, hMem =>
      evalForgetStep_functional (evalK3Prog_functional p) st hMem

theorem evalK3Prog_consistent_iff :
    ∀ (p : K3Prog) (col : Nat → Color4),
      (∃ st ∈ evalK3Prog p, Consistent st col) ↔ ValidProgColoring p col
  | .seedK3 u v w, col => by
      have hF : ∀ st ∈ ([[]] : List FrontierState), Functional st := by
        intro st hst; rw [List.mem_singleton] at hst; subst hst; intro _ _ _ h _; simp at h
      rw [evalK3Prog, evalGlueStep_sound_complete u v w [[]] hF col]
      simp only [ValidProgColoring, and_iff_right_iff_imp]
      intro _
      exact ⟨[], List.mem_singleton.2 rfl, fun _ _ h => by simp at h⟩
  | .glueK3 p a b w, col => by
      rw [evalK3Prog, evalGlueStep_sound_complete a b w (evalK3Prog p) (evalK3Prog_functional p) col,
          evalK3Prog_consistent_iff p col]
      rfl
  | .forgetVertex p h, col => by
      rw [evalK3Prog, forgetVertex_sound_complete h (evalK3Prog p) (evalK3Prog_functional p) col]
      simp only [ValidProgColoring]
      constructor
      · rintro ⟨ch, hEx⟩
        exact ⟨ch, (evalK3Prog_consistent_iff p (updateCol col h ch)).1 hEx⟩
      · rintro ⟨ch, hVal⟩
        exact ⟨ch, (evalK3Prog_consistent_iff p (updateCol col h ch)).2 hVal⟩

/-- Executable boolean acceptance test of `col` by the bounded-frontier `K3Prog` evaluator. -/
def acceptsColoring (p : K3Prog) (col : Nat → Color4) : Bool :=
  (evalK3Prog p).any fun st => st.all fun (x, c) => col x == c

/-- **Fundamental `K3Prog` Soundness & Completeness Theorem**:
A vertex/boundary coloring `col : Nat → Color4` is accepted by the bounded-frontier single-rule
evaluator `evalK3Prog p` (starting purely from `seedK3` with zero lookup tables) if and only if
`col` extends to a globally valid 4-coloring of the entire `K3Prog`-constructed graph! -/
theorem evalK3Prog_iff_validColoring (p : K3Prog) (col : Nat → Color4) :
    acceptsColoring p col = true ↔ ValidProgColoring p col := by
  rw [← evalK3Prog_consistent_iff p col]
  unfold acceptsColoring
  simp only [List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨st, hst, hAll⟩
    exact ⟨st, hst, fun x c hm => hAll (x, c) hm⟩
  · rintro ⟨st, hst, hCons⟩
    exact ⟨st, hst, fun ⟨x, c⟩ hm => hCons x c hm⟩

/-- **Quotient Soundness & Completeness Corollary (`Ext(K / X)`)**:
Evaluating `p.mapVerts qX` accepts `colQ` iff `colQ ∘ qX` is a valid coloring of `p`. -/
theorem evalK3Prog_quotient_iff (p : K3Prog) (qX : Nat → Nat) (colQ : Nat → Color4)
    (hNF : noForget p = true) :
    acceptsColoring (p.mapVerts qX) colQ = true ↔ ValidProgColoring p (colQ ∘ qX) := by
  rw [evalK3Prog_iff_validColoring, validProgColoring_mapVerts_iff p qX colQ hNF]

/-! ### `S₄`-Symmetry-Broken Single-Seed Evaluator `evalK3ProgCanon` Equivalence -/

def allPerms4 : List (Color4 × Color4 × Color4 × Color4) :=
  fin4List.flatMap fun c0 =>
    fin4List.flatMap fun c1 =>
      fin4List.flatMap fun c2 =>
        fin4List.filterMap fun c3 =>
          if (c0 != c1) && (c0 != c2) && (c0 != c3) &&
             (c1 != c2) && (c1 != c3) && (c2 != c3) then
            some (c0, c1, c2, c3)
          else
            none

def applyPermTuple (σ : Color4 × Color4 × Color4 × Color4) (x : Color4) : Color4 :=
  match x.val with
  | 0 => σ.1
  | 1 => σ.2.1
  | 2 => σ.2.2.1
  | _ => σ.2.2.2

def invPermTuple (σ : Color4 × Color4 × Color4 × Color4) (y : Color4) : Color4 :=
  if y == σ.1 then 0
  else if y == σ.2.1 then 1
  else if y == σ.2.2.1 then 2
  else 3

theorem permTuple_left_inv_check :
    (allPerms4.all fun σ =>
      fin4List.all fun x => invPermTuple σ (applyPermTuple σ x) == x) = true := by
  decide

theorem permTuple_right_inv_check :
    (allPerms4.all fun σ =>
      fin4List.all fun y => applyPermTuple σ (invPermTuple σ y) == y) = true := by
  decide

theorem permTuple_left_inv {σ} (hσ : σ ∈ allPerms4) (x : Color4) :
    invPermTuple σ (applyPermTuple σ x) = x := by
  have h1 := List.all_eq_true.1 permTuple_left_inv_check σ hσ
  exact eq_of_beq (List.all_eq_true.1 h1 x (mem_fin4List x))

theorem permTuple_right_inv {σ} (hσ : σ ∈ allPerms4) (y : Color4) :
    applyPermTuple σ (invPermTuple σ y) = y := by
  have h1 := List.all_eq_true.1 permTuple_right_inv_check σ hσ
  exact eq_of_beq (List.all_eq_true.1 h1 y (mem_fin4List y))

theorem properTri_applyPermTuple {σ} (hσ : σ ∈ allPerms4) (a b c : Color4) :
    properTri (applyPermTuple σ a) (applyPermTuple σ b) (applyPermTuple σ c) =
      properTri a b c := by
  have check :
      (allPerms4.all fun τ =>
        allColor3Check fun x y z =>
          properTri (applyPermTuple τ x) (applyPermTuple τ y) (applyPermTuple τ z) ==
            properTri x y z) = true := by decide
  have h1 := List.all_eq_true.1 check σ hσ
  exact eq_of_beq ((allColor3Check_iff _).1 h1 a b c)

theorem exists_permTuple_to_012_check :
    allColor3Check (fun ca cb cc =>
      !properTri ca cb cc ||
      allPerms4.any fun σ =>
        (applyPermTuple σ ca == 0) &&
        (applyPermTuple σ cb == 1) &&
        (applyPermTuple σ cc == 2)) = true := by
  decide

theorem exists_permTuple_to_012 {ca cb cc : Color4} (hProper : properTri ca cb cc = true) :
    ∃ σ ∈ allPerms4,
      applyPermTuple σ ca = 0 ∧ applyPermTuple σ cb = 1 ∧ applyPermTuple σ cc = 2 := by
  have h := (allColor3Check_iff _).1 exists_permTuple_to_012_check ca cb cc
  rw [hProper] at h
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨σ, hσ, ⟨h0, h1⟩, h2⟩ := h
  exact ⟨σ, hσ, h0, h1, h2⟩

theorem evalK3ProgCanon_functional : ∀ (p : K3Prog) (st : FrontierState),
    st ∈ evalK3ProgCanon p → Functional st
  | .seedK3 u v w, st, hMem => by
      unfold evalK3ProgCanon at hMem
      split at hMem
      · next hDist =>
          rw [List.mem_singleton] at hMem
          subst hMem
          simp only [Bool.and_eq_true, bne_iff_ne] at hDist
          obtain ⟨⟨huv, hvw⟩, huw⟩ := hDist
          intro x c1 c2 hm1 hm2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
          rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
          all_goals injection h1 with hx1 hc1; injection h2 with hx2 hc2; subst hx1 hc1
          · exact hc2.symm
          · exact False.elim (hvw hx2.symm)
          · exact False.elim (huw hx2.symm)
          · exact False.elim (hvw hx2)
          · exact hc2.symm
          · exact False.elim (huv hx2.symm)
          · exact False.elim (huw hx2)
          · exact False.elim (huv hx2)
          · exact hc2.symm
      · simp at hMem
  | .glueK3 p _ _ _, st, hMem =>
      evalGlueStep_functional (evalK3ProgCanon_functional p) st hMem
  | .forgetVertex p _, st, hMem =>
      evalForgetStep_functional (evalK3ProgCanon_functional p) st hMem

/-- **Single-Seed `S₄`-Canonical Evaluator Soundness & Completeness Theorem**:
Evaluating `evalK3ProgCanon p` from the **single** seed state `[(w, 2), (v, 1), (u, 0)]`
is 100% sound and complete up to the 24 color permutations of `S₄`! -/
theorem evalK3ProgCanon_iff_validColoring :
    ∀ (p : K3Prog) (col : Nat → Color4),
      (∃ σ ∈ allPerms4, ∃ st ∈ evalK3ProgCanon p, Consistent st (applyPermTuple σ ∘ col)) ↔
        ValidProgColoring p col
  | .seedK3 u v w, col => by
      unfold evalK3ProgCanon ValidProgColoring
      constructor
      · rintro ⟨σ, hσ, st, hMem, hCons⟩
        split at hMem
        · rw [List.mem_singleton] at hMem
          subst hMem
          have h0 : applyPermTuple σ (col u) = 0 := hCons u 0 (by simp)
          have h1 : applyPermTuple σ (col v) = 1 := hCons v 1 (by simp)
          have h2 : applyPermTuple σ (col w) = 2 := hCons w 2 (by simp)
          rw [← properTri_applyPermTuple hσ (col u) (col v) (col w), h0, h1, h2]
          decide
        · simp at hMem
      · intro hProper
        have hDist : ((u != v) && (v != w) && (u != w)) = true := by
          simp only [properTri, Bool.and_eq_true, bne_iff_ne] at hProper ⊢
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro he; subst he; exact hProper.1.1 rfl
          · intro he; subst he; exact hProper.1.2 rfl
          · intro he; subst he; exact hProper.2 rfl
        simp only [hDist, ↓reduceIte]
        obtain ⟨σ, hσ, h0, h1, h2⟩ := exists_permTuple_to_012 hProper
        refine ⟨σ, hσ, [(w, 2), (v, 1), (u, 0)], List.mem_singleton.2 rfl, ?_⟩
        intro x cx hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hd | hd | hd
        · injection hd with hx hc; subst hx hc; exact h2
        · injection hd with hx hc; subst hx hc; exact h1
        · injection hd with hx hc; subst hx hc; exact h0
  | .glueK3 p a b w, col => by
      simp only [evalK3ProgCanon, ValidProgColoring]
      rw [← evalK3ProgCanon_iff_validColoring p col]
      constructor
      · rintro ⟨σ, hσ, hStep⟩
        rw [evalGlueStep_sound_complete a b w (evalK3ProgCanon p)
              (evalK3ProgCanon_functional p) (applyPermTuple σ ∘ col)] at hStep
        simp only [Function.comp_apply, properTri_applyPermTuple hσ] at hStep
        exact ⟨⟨σ, hσ, hStep.1⟩, hStep.2⟩
      · rintro ⟨⟨σ, hσ, hPrev⟩, hTri⟩
        refine ⟨σ, hσ, ?_⟩
        rw [evalGlueStep_sound_complete a b w (evalK3ProgCanon p)
              (evalK3ProgCanon_functional p) (applyPermTuple σ ∘ col)]
        simp only [Function.comp_apply, properTri_applyPermTuple hσ]
        exact ⟨hPrev, hTri⟩
  | .forgetVertex p h, col => by
      simp only [evalK3ProgCanon, ValidProgColoring]
      constructor
      · rintro ⟨σ, hσ, hStep⟩
        rw [forgetVertex_sound_complete h (evalK3ProgCanon p)
              (evalK3ProgCanon_functional p) (applyPermTuple σ ∘ col)] at hStep
        obtain ⟨ch', st, hst, hCons⟩ := hStep
        refine ⟨invPermTuple σ ch', (evalK3ProgCanon_iff_validColoring p _).1 ⟨σ, hσ, st, hst, ?_⟩⟩
        have hEq : applyPermTuple σ ∘ updateCol col h (invPermTuple σ ch') =
            updateCol (applyPermTuple σ ∘ col) h ch' := by
          funext x
          by_cases hxh : x = h
          · subst hxh; simp [updateCol, permTuple_right_inv hσ]
          · simp [updateCol, hxh]
        rwa [hEq]
      · rintro ⟨ch, hVal⟩
        obtain ⟨σ, hσ, st, hst, hCons⟩ := (evalK3ProgCanon_iff_validColoring p _).2 hVal
        refine ⟨σ, hσ, ?_⟩
        rw [forgetVertex_sound_complete h (evalK3ProgCanon p)
              (evalK3ProgCanon_functional p) (applyPermTuple σ ∘ col)]
        refine ⟨applyPermTuple σ ch, st, hst, ?_⟩
        have hEq : updateCol (applyPermTuple σ ∘ col) h (applyPermTuple σ ch) =
            applyPermTuple σ ∘ updateCol col h ch := by
          funext x
          by_cases hxh : x = h
          · subst hxh; simp [updateCol]
          · simp [updateCol, hxh]
        rwa [hEq]

/-! ## 4. Temperley-Lieb Kempe Closure & Tangle Operator Synthesis from `K3Prog` -/

@[inline] def colCode (k i : Nat) : Nat := (k >>> (2 * i)) % 4

@[inline] def codeToRingCol (k : Nat) (i : Nat) : Color4 :=
  ⟨colCode k i, Nat.mod_lt _ (by decide)⟩

def listGetD (xs : List α) (idx : Nat) (dflt : α) : α :=
  match xs, idx with
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: rest, n + 1 => listGetD rest n dflt

def listSet (xs : List α) (idx : Nat) (val : α) : List α :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => val :: rest
  | x :: rest, n + 1 => x :: listSet rest n val

def canonAux (k : Nat) : Nat → Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, out, _ => out
  | fuel + 1, i, nxt, out, mp =>
      let c := colCode k i
      let d := listGetD mp c 4
      if d == 4 then
        canonAux k fuel (i + 1) (nxt + 1) (out ||| (nxt <<< (2 * i))) (listSet mp c nxt)
      else
        canonAux k fuel (i + 1) nxt (out ||| (d <<< (2 * i))) mp

def canonCode (r k : Nat) : Nat :=
  canonAux k r 0 0 0 [4, 4, 4, 4]

def ringColStep (r : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, cur => cur
  | fuel + 1, i, cur =>
      let nxt := cur.flatMap fun (k, used) =>
        (List.range (min 4 (used + 1))).filterMap fun c =>
          if c != colCode k (i - 1) && (i + 1 != r || c != colCode k 0) then
            some (k ||| (c <<< (2 * i)), if c == used then used + 1 else used)
          else
            none
      ringColStep r fuel (i + 1) nxt

def ringColourings (r : Nat) : List Nat :=
  if r == 0 then [] else (ringColStep r (r - 1) 1 [(0, 1)]).map (·.1)

def ncm : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ => []
  | f + 1, a :: rest =>
    (List.range rest.length).flatMap fun j =>
      if j % 2 == 0 then
        (ncm f (rest.take j)).flatMap fun m1 =>
          (ncm f (rest.drop (j + 1))).map fun m2 =>
            (a, listGetD rest j 0) :: m1 ++ m2
      else []

def arcRegionsRenumber : List Nat → List Nat → Nat → Nat → List Nat
  | [], _, _, _ => []
  | l :: rest, mp, n, nxt =>
      let cur := listGetD mp l n
      if cur == n then
        nxt :: arcRegionsRenumber rest (listSet mp l nxt) n (nxt + 1)
      else
        cur :: arcRegionsRenumber rest mp n nxt

def arcRegions (n : Nat) (M : List (Nat × Nat)) : List Nat :=
  let lab0 := List.range n
  let labFinal := M.foldl (fun lab (s, t) =>
    let i := min s t
    let j := max s t
    [((i + n - 1) % n, j), (i, (j + n - 1) % n)].foldl (fun lb (x, y) =>
      let lx := listGetD lb x 0
      let ly := listGetD lb y 0
      lb.map fun l => if l == ly then lx else l
    ) lab
  ) lab0
  arcRegionsRenumber labFinal (List.replicate n n) n 0

def matchTableFor (p : Nat) : List (List Nat) :=
  (ncm (2 * p) (List.range (2 * p))).map (arcRegions (2 * p))

def matchTableSmall : List (List (List Nat)) :=
  [[[]],
   [[0, 1]],
   [[0, 1, 2, 1], [0, 1, 0, 2]],
   [[0, 1, 2, 1, 3, 1], [0, 1, 2, 3, 2, 1], [0, 1, 0, 2, 3, 2],
    [0, 1, 0, 2, 0, 3], [0, 1, 2, 1, 0, 3]],
   [[0, 1, 2, 1, 3, 1, 4, 1], [0, 1, 2, 1, 3, 4, 3, 1], [0, 1, 2, 3, 2, 1, 4, 1],
    [0, 1, 2, 3, 2, 4, 2, 1], [0, 1, 2, 3, 4, 3, 2, 1], [0, 1, 0, 2, 3, 2, 4, 2],
    [0, 1, 0, 2, 3, 4, 3, 2], [0, 1, 0, 2, 0, 3, 4, 3], [0, 1, 2, 1, 0, 3, 4, 3],
    [0, 1, 0, 2, 0, 3, 0, 4], [0, 1, 0, 2, 3, 2, 0, 4], [0, 1, 2, 1, 0, 3, 0, 4],
    [0, 1, 2, 1, 3, 1, 0, 4], [0, 1, 2, 3, 2, 1, 0, 4]]]

def getMatchTable (p : Nat) : List (List Nat) :=
  if p < 5 then listGetD matchTableSmall p [] else matchTableFor p

def isGoodCode (ks : List Nat) (good : List Bool) (target : Nat) : Bool :=
  match ks, good with
  | k :: ks', g :: gs' => if k == target then g else isGoodCode ks' gs' target
  | _, _ => false

def kempeThetaSat (r k th : Nat) (ks : List Nat) (good : List Bool) : Bool :=
  let T := (List.range r).filter fun v =>
    let x := colCode k v ^^^ colCode k ((v + 1) % r)
    x != 0 && x != th
  let n := T.length
  if n == 0 then
    false
  else
    let arcOf := (List.range r).map fun v =>
      (((T.filter (· < v)).length) + n - 1) % n
    let pHalf := n / 2
    let mats := getMatchTable pHalf
    mats.all fun lab =>
      let rm := (List.range r).foldl (fun acc v =>
        let g := listGetD lab (listGetD arcOf v 0) 0
        listSet acc g (listGetD acc g 0 ||| (th <<< (2 * v)))
      ) (List.replicate (pHalf + 1) 0)
      (List.range ((1 <<< pHalf) - 1)).any fun s0 =>
        let s := s0 + 1
        let k2 := (List.range pHalf).foldl (fun acc b =>
          if (s >>> b) % 2 == 1 then acc ^^^ listGetD rm (b + 1) 0 else acc
        ) k
        isGoodCode ks good (canonCode r k2)

def runClosureBool : Nat → List Nat → Nat → List Bool → Bool
  | _, _, 0, good => good.all id
  | r, ks, fuel + 1, good =>
      if good.all id then true
      else
        let nextPairs := (ks.zip good).map fun (k, g) =>
          if g then (true, false)
          else
            let hit := [1, 2, 3].any fun th => kempeThetaSat r k th ks good
            (hit, hit)
        if !(nextPairs.any (·.2)) then
          good.all id
        else
          runClosureBool r ks fuel (nextPairs.map (·.1))

def dReducibleFromExtSet (r : Nat) (canonExtCodes : List Nat) : Bool :=
  let ks := ringColourings r
  let initGood := ks.map fun k => canonExtCodes.elem k
  runClosureBool r ks (ks.length + 1) initGood

/-- Project a `FrontierState` on `ringVerts` into a canonical `r`-ring integer code. -/
def stateToRingCode (ringVerts : List Nat) (st : FrontierState) : Nat :=
  let raw := (List.range ringVerts.length).foldl (fun acc i =>
    let v := listGetD ringVerts i 0
    let c := (lookupCol st v).getD 0
    acc ||| (c.val <<< (2 * i))
  ) 0
  canonCode ringVerts.length raw

/-- Synthesize the canonical `Ext(K)` set of a whole configuration directly from its `K3Prog`! -/
def synthExtCodesFromK3Prog (ringVerts : List Nat) (p : K3Prog) : List Nat :=
  dedupList ((evalK3ProgCanon p).map (stateToRingCode ringVerts))

/-- Zero-table D-reducibility certifier driven **purely** by a `K3Prog`! -/
def dReducibleK3Prog (ringVerts : List Nat) (p : K3Prog) : Bool :=
  dReducibleFromExtSet ringVerts.length (synthExtCodesFromK3Prog ringVerts p)

/-- Monolithic backtracking checker (`DCheck18.Conf` / `extendsQ`) for direct cross-verification. -/
structure MonoConf where
  r : Nat
  m : Nat
  ringAdj : List (List Nat)
  intAdj : List (List Nat)

def monoExtAux (cf : MonoConf) (k : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | f + 1, cols =>
    let a := cols.length
    let ra := listGetD cf.ringAdj a []
    let ia := listGetD cf.intAdj a []
    [0, 1, 2, 3].any fun x =>
      ra.all (fun t => colCode k t != x) &&
      ia.all (fun b => b ≥ a || listGetD cols b 4 != x) &&
      monoExtAux cf k f (cols ++ [x])

def monoExtendsQ (cf : MonoConf) (k : Nat) : Bool :=
  monoExtAux cf k cf.m []

/-! ## 5. Pure Kernel `decide` Derivations of `C_01`, `C_02`, `0.7322`, `P_00`, and `L_00 / M_00 / R_00` -/

/-- **1. Tier 0 / Tier 1 Root Wheel Core `C_01 = K₃`** (`3` vertices, `3` edges). -/
def prog_C01 : K3Prog :=
  .seedK3 0 1 2

/-- Kernel Certificate 1: `evalK3Prog prog_C01` produces all `24` proper 4-colorings of `K₃`
(`1` unique `S₄` canonical state in `evalK3ProgCanon`). -/
theorem cert_C01_seedK3 :
    (evalK3Prog prog_C01).length = 24 ∧ (evalK3ProgCanon prog_C01).length = 1 := by
  decide

/-- **2. Tier 1 Derived Wheel Core `C_02 = W₅`** (`6` vertices: buried deg-5 hub `0` + rim `1..5`,
with hub `0` projected out via `forgetVertex`). -/
def prog_C02 : K3Prog :=
  let p0 := K3Prog.seedK3 0 1 2
  let p1 := K3Prog.glueK3 p0 0 2 3
  let p2 := K3Prog.glueK3 p1 0 3 4
  let p3 := K3Prog.glueK3 p2 0 4 5
  let p4 := K3Prog.glueK3 p3 0 5 1
  K3Prog.forgetVertex p4 0

set_option maxRecDepth 2000000 in
/-- Kernel Certificate 2: Projecting out buried hub `0` of `W₅` (`C_02`) leaves `5` `S₄`-canonical
3-colorings of the 5-cycle rim (`5 × 24 = 120` labeled proper 5-rim colorings avoiding hub `0`!). -/
theorem cert_C02_wheel5 :
    (evalK3ProgCanon prog_C02).length = 5 ∧ (evalK3Prog prog_C02).length = 120 := by
  decide

/-- **3. Birkhoff Diamond (`0.7322`, `pool_id = 0`, `r = 6, m = 4`)** derived directly from `seedK3`
with eager `forgetVertex` on all `4` interior hubs `0..3` (ring ports `4..9`). -/
def prog_Birkhoff : K3Prog :=
  let s0 := K3Prog.seedK3 0 1 2
  let s1 := K3Prog.glueK3 s0 0 2 3
  -- Fan around interior hub 0 -> forget 0
  let f1 := K3Prog.glueK3 s1 0 3 4
  let f2 := K3Prog.glueK3 f1 0 1 5
  let f3 := K3Prog.forgetVertex (K3Prog.glueK3 f2 0 4 5) 0
  -- Fan around interior hub 1 -> forget 1
  let f4 := K3Prog.glueK3 f3 1 5 6
  let f5 := K3Prog.glueK3 f4 1 6 7
  let f6 := K3Prog.forgetVertex (K3Prog.glueK3 f5 1 2 7) 1
  -- Fan around interior hub 2 -> forget 2
  let f7 := K3Prog.glueK3 f6 2 7 8
  let f8 := K3Prog.forgetVertex (K3Prog.glueK3 f7 2 3 8) 2
  -- Fan around interior hub 3 -> forget 3
  let f9 := K3Prog.glueK3 f8 3 8 9
  K3Prog.forgetVertex (K3Prog.glueK3 f9 3 4 9) 3

def mono_Birkhoff : MonoConf where
  r := 6
  m := 4
  ringAdj := [[0, 1], [1, 2, 3], [3, 4], [4, 5, 0]]
  intAdj := [[1, 2, 3], [0, 2], [0, 1, 3], [0, 2]]

/-- Kernel Certificate 3a: Zero-table `K3Prog` synthesis of `prog_Birkhoff` agrees bit-for-bit
with monolithic backtracking `monoExtendsQ` on all `31` canonical 6-ring colorings (`|Ext| = 16`). -/
theorem cert_Birkhoff_ext_exact :
    let extK3 := synthExtCodesFromK3Prog [4, 5, 6, 7, 8, 9] prog_Birkhoff
    extK3.length = 16 ∧
    ((ringColourings 6).all fun k => extK3.elem k == monoExtendsQ mono_Birkhoff k) = true := by
  decide

set_option maxRecDepth 2000000 in
/-- Kernel Certificate 3b: Birkhoff diamond (`0.7322`) is certified D-reducible in the Lean 4
kernel directly from `seedK3`! -/
theorem cert_Birkhoff_dReducible :
    dReducibleK3Prog [4, 5, 6, 7, 8, 9] prog_Birkhoff = true := by
  decide

/-- **4. Prime `W₅` Configuration `P_00` (`0.79077722`, `pool_id = 7`, `r = 8, m = 6`)**
extending Tier 1 Core `prog_C02` (`W₅` with buried hub `0` already projected out!) by `13`
boundary ring-fan `glueK3` steps and `5` eager `forgetVertex` projections onto ring `6..13`. -/
def prog_P00 : K3Prog :=
  let c02 := prog_C02
  -- Rim hub 1 (touches R0=6, R1=7) -> forget 1
  let s1 := K3Prog.glueK3 c02 1 5 6
  let s2 := K3Prog.glueK3 s1 1 6 7
  let s3 := K3Prog.forgetVertex (K3Prog.glueK3 s2 1 2 7) 1
  -- Rim hub 2 (touches R1=7, R2=8) -> forget 2
  let s4 := K3Prog.glueK3 s3 2 7 8
  let s5 := K3Prog.forgetVertex (K3Prog.glueK3 s4 2 3 8) 2
  -- Rim hub 3 (touches R2=8, R3=9, R4=10) -> forget 3
  let s6 := K3Prog.glueK3 s5 3 8 9
  let s7 := K3Prog.glueK3 s6 3 9 10
  let s8 := K3Prog.forgetVertex (K3Prog.glueK3 s7 3 4 10) 3
  -- Rim hub 4 (touches R4=10, R5=11, R6=12) -> forget 4
  let s9 := K3Prog.glueK3 s8 4 10 11
  let s10 := K3Prog.glueK3 s9 4 11 12
  let s11 := K3Prog.forgetVertex (K3Prog.glueK3 s10 4 5 12) 4
  -- Rim hub 5 (touches R6=12, R7=13, R0=6) -> forget 5
  let s12 := K3Prog.glueK3 s11 5 12 13
  K3Prog.forgetVertex (K3Prog.glueK3 s12 5 6 13) 5

theorem matchTableSmall_eq :
    (List.range 5).all (fun p => getMatchTable p == matchTableFor p) = true := by
  decide

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 16000000 in
/-- Kernel Certificate 4: Prime `W₅` configuration `P_00` (`0.79077722`, `r = 8, m = 6`) has
`|Ext(P_00)| = 104` canonical 8-ring colorings and is certified **D-reducible** in the pure Lean 4
kernel directly from `seedK3`! -/
theorem cert_P00_dReducible :
    (synthExtCodesFromK3Prog [6, 7, 8, 9, 10, 11, 12, 13] prog_P00).length = 104 ∧
    dReducibleK3Prog [6, 7, 8, 9, 10, 11, 12, 13] prog_P00 = true := by
  decide

/-! ### 5. Prime Tangle Atoms `L_00`, `M_00`, and `R_00` Synthesized Directly from `seedK3` -/

/-- Left Cap `L_00` (`m = 3`, `n_ring = 6`: poles `I0=0, I1=1`, interior `I2=2` forgotten,
ring arc `R0..R5 = 3..8`). -/
def prog_L00 : K3Prog :=
  let p0 := K3Prog.seedK3 0 1 2
  let p1 := K3Prog.glueK3 p0 1 2 4
  let p2 := K3Prog.glueK3 p1 1 4 3
  let p3 := K3Prog.glueK3 p2 2 4 5
  let p4 := K3Prog.glueK3 p3 2 5 6
  let p5 := K3Prog.forgetVertex (K3Prog.glueK3 p4 0 2 6) 2
  let p6 := K3Prog.glueK3 p5 0 6 7
  K3Prog.glueK3 p6 0 7 8

/-- Bimodule `M_00` (`u_hinge`, `m = 3`, `n_top = 1`, `n_bot = 3`: `I0..I2 = 0..2`, `RT0 = 3`,
`RB0..RB2 = 4..6`, where the single hinge spoke `(I0, RT0) = (0, 3)` is constructed via
`spokeGadget` with fresh forgotten helper `z = 100`!). -/
def prog_M00 : K3Prog :=
  let p0 := K3Prog.seedK3 0 1 2
  let p1 := spokeGadget p0 0 1 3 100
  let p2 := K3Prog.glueK3 p1 1 2 6
  let p3 := K3Prog.glueK3 p2 2 6 5
  K3Prog.glueK3 p3 2 5 4

/-- Right Cap `R_00` (`m = 3`, `n_ring = 3`: poles `I0=0, I1=1`, interior `I2=2` forgotten,
ring arc `R0..R2 = 3..5`). -/
def prog_R00 : K3Prog :=
  let p0 := K3Prog.seedK3 0 1 2
  let p1 := K3Prog.glueK3 p0 0 2 3
  let p2 := K3Prog.glueK3 p1 1 2 5
  let p3 := K3Prog.glueK3 p2 2 3 4
  K3Prog.forgetVertex (K3Prog.glueK3 p3 2 4 5) 2

/-- Count distinct `S₄`-canonical ring-arc entries synthesized by `evalK3ProgCanon` on `arcVerts`. -/
def countCanonArcEntries (arcVerts : List Nat) (p : K3Prog) : Nat :=
  (dedupList ((evalK3ProgCanon p).map (stateToRingCode arcVerts))).length

/-- Synthesize a boolean pole compatibility mask `(cu, cv) → Bool` on `arcCols` directly from a
Cap's `S₄`-canonical `K3Prog` (`29` states for `L_00`, `2` states for `R_00` — `0` stored tables!). -/
def evalCapK3ProgCanon (arcVerts : List Nat) (p : K3Prog) : List Color4 → Color4 → Color4 → Bool :=
  let canonRows := evalK3ProgCanon p
  fun arcCols cu cv =>
    canonRows.any fun st =>
      allPerms4.any fun σ =>
        let c0 := (lookupCol st 0).getD 0
        let c1 := (lookupCol st 1).getD 0
        (applyPermTuple σ c0 == cu) &&
        (applyPermTuple σ c1 == cv) &&
        (List.range arcVerts.length).all fun i =>
          let ci := (lookupCol st (listGetD arcVerts i 0)).getD 0
          applyPermTuple σ ci == listGetD arcCols i 0

/-- Kernel Certificate 5a: Zero-table `K3Prog` synthesis of `L_00`, `M_00`, and `R_00` from
`seedK3` reproduces their exact `C = 586` canonical arc entry counts (`29`, `7`, and `2`) and
bounded-frontier `S₄`-canonical state counts (`40`, `24`, and `5`)! -/
theorem cert_L00_M00_R00_counts :
    countCanonArcEntries [3, 4, 5, 6, 7, 8] prog_L00 = 29 ∧
    (evalK3ProgCanon prog_L00).length = 40 ∧
    countCanonArcEntries [3, 4, 5, 6] prog_M00 = 7 ∧
    (evalK3ProgCanon prog_M00).length = 24 ∧
    countCanonArcEntries [3, 4, 5] prog_R00 = 2 ∧
    (evalK3ProgCanon prog_R00).length = 5 := by
  decide

/-- Compositional `Ext(L_00 ∘ R_00)` (`pool_id = 1`, `2.122`, `r = 7, m = 4`) evaluated purely
by contracting the `K3Prog`-synthesized boundary pole masks of `prog_L00` and `prog_R00`! -/
def extPred_L00_R00 : Nat → Bool :=
  let maskL := evalCapK3ProgCanon [3, 4, 5, 6, 7, 8] prog_L00
  let maskR := evalCapK3ProgCanon [3, 4, 5] prog_R00
  fun k =>
    let rCol := codeToRingCol k
    let arcL := [rCol 0, rCol 1, rCol 2, rCol 3, rCol 4, rCol 5]
    let arcR := [rCol 5, rCol 6, rCol 0]
    fin4List.any fun cu =>
      fin4List.any fun cv =>
        maskL arcL cu cv && maskR arcR cu cv

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1000000 in
/-- Kernel Certificate 5b: Gluing the `seedK3`-synthesized operators `prog_L00` and `prog_R00`
(`L_00 ∘ R_00` = `2.122`, `pool_id = 1`, `r = 7, m = 4`) yields `|Ext| = 39` canonical 7-ring
colorings and is certified **D-reducible** in the pure Lean 4 kernel! -/
theorem cert_L00_R00_glued_dReducible :
    let ks := ringColourings 7
    let extCodes := ks.filter extPred_L00_R00
    extCodes.length = 39 ∧ dReducibleFromExtSet 7 extCodes = true := by
  decide

end SingleRuleK3

#print axioms SingleRuleK3.oneSwap_forcedColor_unique
#print axioms SingleRuleK3.exists_color_avoiding_three
#print axioms SingleRuleK3.validProgColoring_iff_allTriangles
#print axioms SingleRuleK3.validProgColoring_mapVerts_iff
#print axioms SingleRuleK3.spokeGadget_iff
#print axioms SingleRuleK3.forgetVertex_sound_complete
#print axioms SingleRuleK3.evalK3Prog_iff_validColoring
#print axioms SingleRuleK3.evalK3Prog_quotient_iff
#print axioms SingleRuleK3.evalK3ProgCanon_iff_validColoring
#print axioms SingleRuleK3.cert_C01_seedK3
#print axioms SingleRuleK3.cert_C02_wheel5
#print axioms SingleRuleK3.cert_Birkhoff_ext_exact
#print axioms SingleRuleK3.cert_Birkhoff_dReducible
#print axioms SingleRuleK3.cert_P00_dReducible
#print axioms SingleRuleK3.cert_L00_M00_R00_counts
#print axioms SingleRuleK3.cert_L00_R00_glued_dReducible
