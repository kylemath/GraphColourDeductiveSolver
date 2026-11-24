/-!
# TriTrieBench: Pure-Kernel Structural Ternary Trie (`TriTrie`) & Coupled Dual-Trie (`ChromTrie`) Benchmark (`0` `native_decide`, `0` `libgmp`)

Standalone empirical benchmark referenced in Section 7.3 and Table 9 of the manuscript.
Eliminates `Array`, `Std.HashMap`, `Nat` bit-shifts, `libgmp` bignums, `Decidable` proof objects,
and `WellFounded.fix` completely by encoding ring-coloring classes and Gonthier signed-chromogram
Kempe closures as pure structural recursion over inductive constructor trees:

1. **`TriTrie` (How the Ring-Coloring Tree Is Made):**
   Fixing ring vertex `0` to color `c0`, every proper 4-coloring of an `r`-ring steps along `r - 1`
   edges by one of the three non-zero Klein-four differences `s1, s2, s3 ∈ (ℤ₂ × ℤ₂) \ {0}`.
   A set of proper `r`-ring colorings is therefore a depth-`(r - 1)` ternary radix tree:
   ```
   inductive TriTrie where
     | empty : TriTrie                         -- 0 colorings in this subtree
     | full  : TriTrie                         -- all completions in this subtree present
     | branch (t1 t2 t3 : TriTrie) : TriTrie   -- branch on next edge step δ ∈ {s1, s2, s3}
   ```
2. **`ChromTrie` (How the Coupled Catalan Chromogram Tree Is Made — Gonthier's `ctree`):**
   For a fixed Kempe color-pair `s1`, a planar non-crossing matching of exterior `{0,1}` / `{2,3}`
   Kempe chains around the `r`-ring is encoded by a balanced Dyck/Catalan bracket word of length
   `r - 1` over `{same, openSame, openDiff, close, openWrap}`.
   - **Part A (One-Sided `TriTrie` Baseline):** Re-enumerates valid chromogram words every round
     against the surviving bad-coloring trie `B` (`foldSurvivingS1`), isolating the `4.46×` per-step
     non-VM WHNF scaling reported in Table 9.
   - **Part B (Coupled Dual-Trie `TriTrie × ChromTrie`):** Builds `ChromTrie` **once** for ring size
     `r` (`buildChromTrie`) and restricts `(B, C) ↦ (B', C')` synchronously each Kempe round
     (`restrictCoupledS1`), permanently pruning dead chromogram subtrees whose surviving bad-coloring
     intersection becomes `.empty`—mirroring Coq 2005's coupled `gtree` + `ctree` (`ctree_restrict`)
     purely in constructor logic without `Nat` bignums or `libgmp`.

Across representative RSST D-reducible configurations from `FastTangleData633` at consecutive ring
sizes `r = 6, 7, 8, 9, 10` (plus a negative C-reducible control `cf_3` at `r = 8` that is *not*
D-reducible), every theorem below is proved by pure-kernel WHNF reduction (`by decide +kernel`)
with **zero** `native_decide` axioms (`#print axioms` reports only `[propext]`).

Reproduce per-ring-size kernel wall-clock timings with:
```sh
~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean -Dprofiler=true -Dprofiler.threshold=1 referee_kit/TriTrieBench.lean
```
-/

namespace TriTrieBench

/-- Four vertex colors `{0, 1, 2, 3}` as a pure inductive type (Klein 4-group `ℤ₂ × ℤ₂`). -/
inductive Col where
  | c0 | c1 | c2 | c3

/-- Non-zero color step (`δ ∈ {1, 2, 3}` in `ℤ₂ × ℤ₂`) between adjacent ring vertices. -/
inductive Step where
  | s1 | s2 | s3

/-- Structural ternary radix trie over `Step` words of length `r - 1` (`0` `Array`, `0` `Nat` shifts). -/
inductive TriTrie where
  | empty : TriTrie
  | full  : TriTrie
  | branch (t1 t2 t3 : TriTrie) : TriTrie

/-- Signed chromogram alphabet for planar non-crossing Kempe matchings. -/
inductive GramOp where
  | same     : GramOp
  | openSame : GramOp
  | openDiff : GramOp
  | close    : GramOp
  | openWrap : GramOp

/-! ## Pure Proof-Object-Free Structural Comparisons -/

def natIsZero : Nat → Bool
  | 0 => true
  | _ + 1 => false

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEq a b
  | _, _ => false

def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLe a b

def colEq : Col → Col → Bool
  | .c0, .c0 | .c1, .c1 | .c2, .c2 | .c3, .c3 => true
  | _, _ => false

def trieEq : TriTrie → TriTrie → Bool
  | .empty, .empty => true
  | .full,  .full  => true
  | .branch a1 a2 a3, .branch b1 b2 b3 =>
      trieEq a1 b1 && trieEq a2 b2 && trieEq a3 b3
  | _, _ => false

def revGram : List GramOp → List GramOp → List GramOp
  | [], acc => acc
  | x :: xs, acc => revGram xs (x :: acc)

def colXor : Col → Col → Col
  | .c0, b => b
  | .c1, .c0 => .c1 | .c1, .c1 => .c0 | .c1, .c2 => .c3 | .c1, .c3 => .c2
  | .c2, .c0 => .c2 | .c2, .c1 => .c3 | .c2, .c2 => .c0 | .c2, .c3 => .c1
  | .c3, .c0 => .c3 | .c3, .c1 => .c2 | .c3, .c2 => .c1 | .c3, .c3 => .c0

def stepCol (c : Col) : Step → Col
  | .s1 => colXor c .c1
  | .s2 => colXor c .c2
  | .s3 => colXor c .c3

def mkBranch : TriTrie → TriTrie → TriTrie → TriTrie
  | .empty, .empty, .empty => .empty
  | .full,  .full,  .full  => .full
  | t1,     t2,     t3     => .branch t1 t2 t3

def trieChild (t : TriTrie) (s : Step) : TriTrie :=
  match t with
  | .empty => .empty
  | .full  => .full
  | .branch t1 t2 t3 =>
      match s with
      | .s1 => t1
      | .s2 => t2
      | .s3 => t3

def trieSingle (s : Step) (sub : TriTrie) : TriTrie :=
  match sub with
  | .empty => .empty
  | _ =>
      match s with
      | .s1 => mkBranch sub .empty .empty
      | .s2 => mkBranch .empty sub .empty
      | .s3 => mkBranch .empty .empty sub

def triePair23 : TriTrie → TriTrie → TriTrie
  | .empty, .empty => .empty
  | t2, t3 => .branch .empty t2 t3

def trieUnion : TriTrie → TriTrie → TriTrie
  | .full, _ => .full
  | _, .full => .full
  | .empty, b => b
  | a, .empty => a
  | .branch a1 a2 a3, .branch b1 b2 b3 =>
      mkBranch (trieUnion a1 b1) (trieUnion a2 b2) (trieUnion a3 b3)

def trieInter : TriTrie → TriTrie → TriTrie
  | .empty, _ => .empty
  | _, .empty => .empty
  | .full, b => b
  | a, .full => a
  | .branch a1 a2 a3, .branch b1 b2 b3 =>
      mkBranch (trieInter a1 b1) (trieInter a2 b2) (trieInter a3 b3)

def trieDiff : TriTrie → TriTrie → TriTrie
  | .empty, _ => .empty
  | _, .full  => .empty
  | a, .empty => a
  | .full, .branch b1 b2 b3 =>
      mkBranch (trieDiff .full b1) (trieDiff .full b2) (trieDiff .full b3)
  | .branch a1 a2 a3, .branch b1 b2 b3 =>
      mkBranch (trieDiff a1 b1) (trieDiff a2 b2) (trieDiff a3 b3)

def swap12 : TriTrie → TriTrie
  | .empty => .empty
  | .full  => .full
  | .branch t1 t2 t3 => mkBranch (swap12 t2) (swap12 t1) (swap12 t3)

def swap13 : TriTrie → TriTrie
  | .empty => .empty
  | .full  => .full
  | .branch t1 t2 t3 => mkBranch (swap13 t3) (swap13 t2) (swap13 t1)

def swap23 : TriTrie → TriTrie
  | .empty => .empty
  | .full  => .full
  | .branch t1 t2 t3 => mkBranch (swap23 t1) (swap23 t3) (swap23 t2)

def dup2 : TriTrie → TriTrie × TriTrie
  | .empty => (.empty, .empty)
  | .full  => (.full, .full)
  | .branch a b c =>
      match dup2 a, dup2 b, dup2 c with
      | (a1, a2), (b1, b2), (c1, c2) => (.branch a1 b1 c1, .branch a2 b2 c2)

def pairIdSwap23 : TriTrie → TriTrie × TriTrie
  | .empty => (.empty, .empty)
  | .full  => (.full, .full)
  | .branch a b c =>
      match pairIdSwap23 a, pairIdSwap23 b, pairIdSwap23 c with
      | (a1, a2), (b1, b2), (c1, c2) => (.branch a1 b1 c1, .branch a2 c2 b2)

def tripleS3 : TriTrie → TriTrie × TriTrie × TriTrie
  | .empty => (.empty, .empty, .empty)
  | .full  => (.full, .full, .full)
  | .branch a b c =>
      match tripleS3 a, tripleS3 b, tripleS3 c with
      | (a0, a12, a13), (b0, b12, b13), (c0, c12, c13) =>
          (.branch a0 b0 c0, .branch b12 a12 c12, .branch c13 b13 a13)

def symS3 (t : TriTrie) : TriTrie :=
  match pairIdSwap23 t with
  | (t1, t2) =>
      match tripleS3 (trieUnion t1 t2) with
      | (u0, u12, u13) => trieUnion u0 (trieUnion u12 u13)

def properRingsTrie : Nat → Col → TriTrie
  | 0, .c0 => .empty
  | 0, _   => .full
  | d + 1, c =>
      mkBranch
        (properRingsTrie d (stepCol c .s1))
        (properRingsTrie d (stepCol c .s2))
        (properRingsTrie d (stepCol c .s3))

/-! ## Initial Interior-Extension Trie Construction (`buildG0`) -/

structure Mask4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool

def maskAllows (m : Mask4) : Col → Bool
  | .c0 => m.b0
  | .c1 => m.b1
  | .c2 => m.b2
  | .c3 => m.b3

def forbidCol (m : Mask4) : Col → Mask4
  | .c0 => { m with b0 := false }
  | .c1 => { m with b1 := false }
  | .c2 => { m with b2 := false }
  | .c3 => { m with b3 := false }

def maskEmpty (m : Mask4) : Bool :=
  !m.b0 && !m.b1 && !m.b2 && !m.b3

def shiftMask (m : Mask4) (sh : Col) : Mask4 :=
  { b0 := maskAllows m (colXor .c0 sh)
    b1 := maskAllows m (colXor .c1 sh)
    b2 := maskAllows m (colXor .c2 sh)
    b3 := maskAllows m (colXor .c3 sh) }

def mapShiftMasks (sh : Col) : List Mask4 → List Mask4
  | [] => []
  | m :: ms => shiftMask m sh :: mapShiftMasks sh ms

def masksToTrie : List Mask4 → Col → TriTrie
  | [], .c0 => .empty
  | [], _   => .full
  | m :: rest, cur =>
      let col1 := stepCol cur .s1
      let col2 := stepCol cur .s2
      let col3 := stepCol cur .s3
      mkBranch
        (if maskAllows m col1 then masksToTrie rest col1 else .empty)
        (if maskAllows m col2 then masksToTrie rest col2 else .empty)
        (if maskAllows m col3 then masksToTrie rest col3 else .empty)

def lookupListCol : List Col → Nat → Col
  | [], _ => .c0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => lookupListCol cs k

def slotAvailMask (cols : List Col) : List Nat → Mask4
  | [] => ⟨true, true, true, true⟩
  | u :: us => forbidCol (slotAvailMask cols us) (lookupListCol cols u)

def buildRingMasks (cols : List Col) : List (List Nat) → Option (List Mask4)
  | [] => some []
  | touches :: rest =>
      let m := slotAvailMask cols touches
      if maskEmpty m then none
      else match buildRingMasks cols rest with
        | none => none
        | some ms => some (m :: ms)

def emitShiftedTries (m0 : Mask4) (rest : List Mask4) : List Col → TriTrie
  | [] => .empty
  | sh :: shs =>
      let acc := emitShiftedTries m0 rest shs
      if maskAllows m0 sh then
        trieUnion acc (masksToTrie (mapShiftMasks sh rest) .c0)
      else
        acc

def allDifferentFrom (c : Col) (cols : List Col) : List Nat → Bool
  | [] => true
  | b :: bs =>
      if colEq (lookupListCol cols b) c then false
      else allDifferentFrom c cols bs

def snocCol : List Col → Col → List Col
  | [], c => [c]
  | x :: xs, c => x :: snocCol xs c

def dfsInterior (ringTouches : List (List Nat)) (b0 : Nat) :
    Nat → List (List Nat) → List Col → TriTrie → TriTrie
  | _, [], cols, acc =>
      match buildRingMasks cols ringTouches with
      | none => acc
      | some [] => acc
      | some (m0 :: rest) =>
          trieUnion acc (emitShiftedTries m0 rest [.c0, .c1, .c2, .c3])
  | a, prev :: restPrev, cols, acc =>
      if natIsZero a then
        if allDifferentFrom .c0 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c0) acc
        else acc
      else if natEq a b0 then
        if allDifferentFrom .c1 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c1) acc
        else acc
      else
        let acc0 := if allDifferentFrom .c0 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c0) acc else acc
        let acc1 := if allDifferentFrom .c1 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c1) acc0 else acc0
        let acc2 := if allDifferentFrom .c2 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c2) acc1 else acc1
        if allDifferentFrom .c3 cols prev then
          dfsInterior ringTouches b0 (a + 1) restPrev (snocCol cols .c3) acc2 else acc2

structure PureConf where
  r : Nat
  m : Nat
  firstNbr0 : Nat
  ringTouches : List (List Nat)
  intPrev : List (List Nat)

def buildG0 (cf : PureConf) : TriTrie :=
  symS3 (dfsInterior cf.ringTouches cf.firstNbr0 0 cf.intPrev [] .empty)

/-! ## Dual Signed-Chromogram Kempe Survival (Zero Intermediate List Allocations) -/

def anyEmptyPtr : List (List Step × TriTrie) → Bool
  | [] => false
  | (_, .empty) :: _ => true
  | _ :: rest => anyEmptyPtr rest

def stepPtrsSame : List (List Step × TriTrie) → List (List Step × TriTrie)
  | [] => []
  | (stk, sub) :: rest => (stk, trieChild sub .s1) :: stepPtrsSame rest

def stepPtrsOpenSame : List (List Step × TriTrie) → List (List Step × TriTrie)
  | [] => []
  | (stk, sub) :: rest =>
      (.s2 :: stk, trieChild sub .s2) ::
      (.s3 :: stk, trieChild sub .s3) ::
      stepPtrsOpenSame rest

def stepPtrsOpenDiff : List (List Step × TriTrie) → List (List Step × TriTrie)
  | [] => []
  | (stk, sub) :: rest =>
      (.s3 :: stk, trieChild sub .s2) ::
      (.s2 :: stk, trieChild sub .s3) ::
      stepPtrsOpenDiff rest

def stepPtrsClose : List (List Step × TriTrie) → List (List Step × TriTrie)
  | [] => []
  | (top :: stk, sub) :: rest => (stk, trieChild sub top) :: stepPtrsClose rest
  | ([], _) :: rest => stepPtrsClose rest

def stepPtrsWrap : List (List Step × TriTrie) → List (List Step × TriTrie)
  | [] => []
  | (stk, sub) :: rest =>
      (stk, trieChild sub .s2) ::
      (stk, trieChild sub .s3) ::
      stepPtrsWrap rest

def gramToTrieS1 : List GramOp → List Step → TriTrie
  | [], _ => .full
  | op :: rest, stk =>
      match op with
      | .same => trieSingle .s1 (gramToTrieS1 rest stk)
      | .openSame => triePair23 (gramToTrieS1 rest (.s2 :: stk)) (gramToTrieS1 rest (.s3 :: stk))
      | .openDiff => triePair23 (gramToTrieS1 rest (.s3 :: stk)) (gramToTrieS1 rest (.s2 :: stk))
      | .close =>
          match stk with
          | top :: stk' => trieSingle top (gramToTrieS1 rest stk')
          | [] => .empty
      | .openWrap =>
          match dup2 (gramToTrieS1 rest stk) with
          | (s1, s2) => triePair23 s1 s2

/-- Accumulates surviving `s1`-chromogram tries directly into `acc` without `List.map` / `++`. -/
def foldSurvivingS1 :
    Nat → Nat → Bool → List (List Step × TriTrie) → List GramOp → TriTrie → TriTrie
  | 0, sdepth, _, ptrs, rgram, acc =>
      if anyEmptyPtr ptrs then acc
      else if natIsZero sdepth then trieUnion acc (gramToTrieS1 (revGram rgram []) [])
      else acc
  | rem + 1, sdepth, wrapUsed, ptrs, rgram, acc =>
      if anyEmptyPtr ptrs then acc
      else
        let acc1 :=
          if natLe sdepth rem then
            foldSurvivingS1 rem sdepth wrapUsed (stepPtrsSame ptrs) (.same :: rgram) acc
          else acc
        let acc2 :=
          if natLe (sdepth + 1) rem then
            let a := foldSurvivingS1 rem (sdepth + 1) wrapUsed
              (stepPtrsOpenSame ptrs) (.openSame :: rgram) acc1
            foldSurvivingS1 rem (sdepth + 1) wrapUsed
              (stepPtrsOpenDiff ptrs) (.openDiff :: rgram) a
          else acc1
        let acc3 :=
          match sdepth with
          | 0 => acc2
          | d + 1 =>
              if natLe d rem then
                foldSurvivingS1 rem d wrapUsed (stepPtrsClose ptrs) (.close :: rgram) acc2
              else acc2
        if natIsZero sdepth && !wrapUsed then
          foldSurvivingS1 rem 0 true (stepPtrsWrap ptrs) (.openWrap :: rgram) acc3
        else acc3

/-- Exploits `S₃` symmetry of `B` AND fixes `δ₁ = s1` on the canonical branch (`3x` smaller trie!),
evaluating `foldSurvivingS1` and `next_t1` strictly once (`tripleS3`) without kernel zeta duplication. -/
def kempeRoundBad (depth : Nat) (B : TriTrie) : TriTrie :=
  let next_t1 :=
    match foldSurvivingS1 depth 0 false [([], B)] [] .empty with
    | .empty => .empty
    | .full  => trieChild B .s1
    | .branch t1 t2 t3 =>
        trieInter (trieChild B .s1) (trieInter t1 (trieInter (swap12 t2) (swap13 t3)))
  match tripleS3 next_t1 with
  | (.empty, _, _) => .empty
  | (n0, n12, n13) => mkBranch n0 n12 n13

def kempeLoop : Nat → Nat → TriTrie → Bool
  | 0, _, .empty => true
  | 0, _, _ => false
  | fuel + 1, depth, B =>
      match B with
      | .empty => true
      | _ =>
          match dup2 (kempeRoundBad depth B) with
          | (.empty, _) => true
          | (B1, B2) =>
              if trieEq B1 B then false
              else kempeLoop fuel depth B2

def predNat : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- Pure-kernel D-reducibility checker over `TriTrie`. -/
def checkDReducibleTriTrie (cf : PureConf) : Bool :=
  let d := predNat cf.r
  let allProper := properRingsTrie d .c0
  let g0 := buildG0 cf
  match dup2 (trieDiff allProper g0) with
  | (b0, _) => kempeLoop (cf.r + 4) d b0

/-! ## Representative RSST Configurations Across Consecutive Ring Sizes `r = 6, 7, 8, 9, 10` -/

/-- `cf_0` (`0.7322`, Birkhoff diamond, `r = 6, m = 4`). -/
def cf0_r6 : PureConf :=
  { r := 6, m := 4, firstNbr0 := 1
    ringTouches := [[0, 3], [0, 1], [1], [1, 2], [2, 3], [3]]
    intPrev := [[], [0], [0, 1], [0, 2]] }

/-- `cf_1` (`2.122`, `r = 7, m = 4`). -/
def cf1_r7 : PureConf :=
  { r := 7, m := 4, firstNbr0 := 1
    ringTouches := [[0, 3], [0], [0, 1], [1], [1, 2], [2, 3], [3]]
    intPrev := [[], [0], [0, 1], [0, 2]] }

/-- `cf_2` (`3.442802`, `r = 8, m = 7`). -/
def cf2_r8 : PureConf :=
  { r := 8, m := 7, firstNbr0 := 1
    ringTouches := [[0, 1, 4], [1, 5], [5], [2, 5], [0, 2, 3], [3, 6], [6], [4, 6]]
    intPrev := [[], [0], [0, 1], [0], [0, 3], [1, 2], [3, 4]] }

/-- `cf_3` (`2.126`, `r = 8, m = 4`): C-reducible only (negative control, NOT D-reducible). -/
def cf3_r8_onlyC : PureConf :=
  { r := 8, m := 4, firstNbr0 := 1
    ringTouches := [[0, 3], [0], [0, 1], [1], [1, 2], [2], [2, 3], [3]]
    intPrev := [[], [0], [0, 1], [0, 2]] }

/-- `cf_11` (`0.79077962`, `r = 9, m = 6`). -/
def cf11_r9 : PureConf :=
  { r := 9, m := 6, firstNbr0 := 1
    ringTouches := [[1, 5], [1, 2], [2], [2, 3], [3], [3, 4], [4], [4, 5], [5]]
    intPrev := [[], [0], [0, 1], [0, 2], [0, 3], [0, 1, 4]] }

/-- `cf_18` (`2.79077962`, `r = 10, m = 7`). -/
def cf18_r10 : PureConf :=
  { r := 10, m := 7, firstNbr0 := 1
    ringTouches := [[1, 6], [1, 2], [2, 3], [3], [3, 4], [4], [4, 5], [5], [5, 6], [6]]
    intPrev := [[], [0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5]] }

set_option maxRecDepth 2000000
set_option maxHeartbeats 40000000

theorem tritrie_cf0_r6_dReducible : checkDReducibleTriTrie cf0_r6 = true := by decide +kernel
theorem tritrie_cf1_r7_dReducible : checkDReducibleTriTrie cf1_r7 = true := by decide +kernel
theorem tritrie_cf2_r8_dReducible : checkDReducibleTriTrie cf2_r8 = true := by decide +kernel
theorem tritrie_cf3_r8_not_dReducible : checkDReducibleTriTrie cf3_r8_onlyC = false := by decide +kernel
theorem tritrie_cf11_r9_dReducible : checkDReducibleTriTrie cf11_r9 = true := by decide +kernel
theorem tritrie_cf18_r10_dReducible : checkDReducibleTriTrie cf18_r10 = true := by decide +kernel

/-! ## Part B: Human-Readable Coupled Dual-Trie Engine (`TriTrie × ChromTrie`, Zero `libgmp`)

How the coupled Catalan chromogram tree (`ChromTrie`, analogous to Coq 2005's `ctree`) is built
and restricted synchronously alongside `TriTrie`:

1. **Construction (`buildChromTrie`):** Built *once* for ring size `r` (`depth = r - 1`) by tracking
   only the stack depth `sdepth` of open Kempe chords and whether a wrap-around chord `wrapUsed`
   was opened at depth `0`:
   - `cSame`     : ring edge stays on the `s1`-chain (`sdepth` unchanged);
   - `cOpenSame` : push a new chord starting with identical color parity (`sdepth ↦ sdepth + 1`);
   - `cOpenDiff` : push a new chord starting with opposite color parity (`sdepth ↦ sdepth + 1`);
   - `cClose`    : pop and close the innermost open chord (`sdepth + 1 ↦ sdepth`);
   - `cOpenWrap` : open the outer wrap-around region at `sdepth = 0` (`wrapUsed ↦ true`).
2. **Dynamic Round-by-Round Pruning (`restrictCoupledS1`):**
   Because the bad-coloring set shrinks monotonically (`B_{t+1} ⊆ B_t`), any chromogram prefix for
   which some Kempe swap image already has empty intersection with `B_t` (`anyEmptyPtr ptrs = true`)
   remains empty in *all* subsequent rounds `t' > t`. Walking `(B_t, C_t)` together therefore emits
   both the surviving bad colorings `acc` and the pruned chromogram tree `C_{t+1}` (`mkChromBranch`),
   using `dupChrom2` to force constructor evaluation without WHNF `ζ`-duplication. -/

/-- Five-way radix trie of balanced planar Kempe chromograms (`0` `Nat` bignums, `0` `Array`). -/
inductive ChromTrie where
  | empty : ChromTrie
  | leaf  : ChromTrie
  | branch (cSame cOpenSame cOpenDiff cClose cOpenWrap : ChromTrie) : ChromTrie

def mkChromBranch : ChromTrie → ChromTrie → ChromTrie → ChromTrie → ChromTrie → ChromTrie
  | .empty, .empty, .empty, .empty, .empty => .empty
  | c1,     c2,     c3,     c4,     c5     => .branch c1 c2 c3 c4 c5

/-- Single-pass constructor normalizer preventing kernel `ζ`-duplication on `ChromTrie`. -/
def dupChrom2 : ChromTrie → ChromTrie × ChromTrie
  | .empty => (.empty, .empty)
  | .leaf  => (.leaf, .leaf)
  | .branch c1 c2 c3 c4 c5 =>
      match dupChrom2 c1, dupChrom2 c2, dupChrom2 c3, dupChrom2 c4, dupChrom2 c5 with
      | (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5) =>
          (.branch a1 a2 a3 a4 a5, .branch b1 b2 b3 b4 b5)

/-- Builds the complete balanced Catalan chromogram trie of depth `rem = r - 1` once. -/
def buildChromTrie : Nat → Nat → Bool → ChromTrie
  | 0, sdepth, _ =>
      if natIsZero sdepth then .leaf else .empty
  | rem + 1, sdepth, wrapUsed =>
      let cSame :=
        if natLe sdepth rem then buildChromTrie rem sdepth wrapUsed else .empty
      let cOpenSame :=
        if natLe (sdepth + 1) rem then buildChromTrie rem (sdepth + 1) wrapUsed else .empty
      let cOpenDiff :=
        if natLe (sdepth + 1) rem then buildChromTrie rem (sdepth + 1) wrapUsed else .empty
      let cClose :=
        match sdepth with
        | 0 => .empty
        | d + 1 => if natLe d rem then buildChromTrie rem d wrapUsed else .empty
      let cWrap :=
        if natIsZero sdepth && !wrapUsed then buildChromTrie rem 0 true else .empty
      mkChromBranch cSame cOpenSame cOpenDiff cClose cWrap

/-- Synchronously restricts `ChromTrie` against `ptrs` into `B`, returning `(survivingBad, nextChromTrie)`. -/
def restrictCoupledS1 :
    ChromTrie → List (List Step × TriTrie) → List GramOp → TriTrie → TriTrie × ChromTrie
  | .empty, _, _, acc => (acc, .empty)
  | .leaf, ptrs, rgram, acc =>
      if anyEmptyPtr ptrs then (acc, .empty)
      else (trieUnion acc (gramToTrieS1 (revGram rgram []) []), .leaf)
  | .branch cSame cOpenSame cOpenDiff cClose cWrap, ptrs, rgram, acc =>
      if anyEmptyPtr ptrs then (acc, .empty)
      else
        match restrictCoupledS1 cSame (stepPtrsSame ptrs) (.same :: rgram) acc with
        | (acc1, cSame') =>
          match restrictCoupledS1 cOpenSame (stepPtrsOpenSame ptrs) (.openSame :: rgram) acc1 with
          | (acc2, cOpenSame') =>
            match restrictCoupledS1 cOpenDiff (stepPtrsOpenDiff ptrs) (.openDiff :: rgram) acc2 with
            | (acc3, cOpenDiff') =>
              match restrictCoupledS1 cClose (stepPtrsClose ptrs) (.close :: rgram) acc3 with
              | (acc4, cClose') =>
                match restrictCoupledS1 cWrap (stepPtrsWrap ptrs) (.openWrap :: rgram) acc4 with
                | (acc5, cWrap') =>
                    (acc5, mkChromBranch cSame' cOpenSame' cOpenDiff' cClose' cWrap')

def kempeRoundCoupled (B : TriTrie) (C : ChromTrie) : TriTrie × ChromTrie :=
  match restrictCoupledS1 C [([], B)] [] .empty with
  | (survS1, C') =>
      let next_t1 :=
        match survS1 with
        | .empty => .empty
        | .full  => trieChild B .s1
        | .branch t1 t2 t3 =>
            trieInter (trieChild B .s1) (trieInter t1 (trieInter (swap12 t2) (swap13 t3)))
      match tripleS3 next_t1 with
      | (.empty, _, _) => (.empty, .empty)
      | (n0, n12, n13) => (mkBranch n0 n12 n13, C')

def kempeLoopCoupled : Nat → TriTrie → ChromTrie → Bool
  | 0, .empty, _ => true
  | 0, _, _ => false
  | fuel + 1, B, C =>
      match B with
      | .empty => true
      | _ =>
          match kempeRoundCoupled B C with
          | (Bnext, Cnext) =>
              match dup2 Bnext, dupChrom2 Cnext with
              | (.empty, _), _ => true
              | (B1, B2), (_, C2) =>
                  if trieEq B1 B then false
                  else kempeLoopCoupled fuel B2 C2

/-- Pure-kernel coupled dual-trie (`TriTrie × ChromTrie`) D-reducibility checker (`0` `libgmp`). -/
def checkDReducibleCoupled (cf : PureConf) : Bool :=
  let d := predNat cf.r
  let allProper := properRingsTrie d .c0
  let g0 := buildG0 cf
  match dup2 (trieDiff allProper g0), dupChrom2 (buildChromTrie d 0 false) with
  | (b0, _), (c0, _) => kempeLoopCoupled (cf.r + 4) b0 c0

theorem coupled_cf0_r6_dReducible : checkDReducibleCoupled cf0_r6 = true := by decide +kernel
theorem coupled_cf1_r7_dReducible : checkDReducibleCoupled cf1_r7 = true := by decide +kernel
theorem coupled_cf2_r8_dReducible : checkDReducibleCoupled cf2_r8 = true := by decide +kernel
theorem coupled_cf3_r8_not_dReducible : checkDReducibleCoupled cf3_r8_onlyC = false := by decide +kernel
theorem coupled_cf11_r9_dReducible : checkDReducibleCoupled cf11_r9 = true := by decide +kernel
theorem coupled_cf18_r10_dReducible : checkDReducibleCoupled cf18_r10 = true := by decide +kernel

end TriTrieBench

#print axioms TriTrieBench.tritrie_cf0_r6_dReducible
#print axioms TriTrieBench.tritrie_cf1_r7_dReducible
#print axioms TriTrieBench.tritrie_cf2_r8_dReducible
#print axioms TriTrieBench.tritrie_cf3_r8_not_dReducible
#print axioms TriTrieBench.tritrie_cf11_r9_dReducible
#print axioms TriTrieBench.tritrie_cf18_r10_dReducible
#print axioms TriTrieBench.coupled_cf0_r6_dReducible
#print axioms TriTrieBench.coupled_cf3_r8_not_dReducible
#print axioms TriTrieBench.coupled_cf18_r10_dReducible
