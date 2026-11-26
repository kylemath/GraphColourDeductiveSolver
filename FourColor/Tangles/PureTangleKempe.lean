import SingleRuleK3

/-!
# PureTangleKempe: Zero-Snapshot Pure-Kernel Bit-Parallel `SingleRuleK3` & Kempe Engine

Implements a purely structural-recursive (`[propext]`-only under `decide +kernel`)
GMP `Nat` Pascal-Comb + `StrideOp` + `PeriodicPack` + `ButterflyXor` Kempe evaluator,
static `TrieNode2` -> `TrieNode3` matching tries (`p = 1..7`), and a single unified
bit-parallel `SingleRuleK3.K3Prog` (`seedK3`, `glueK3`, `forgetVertex`) evaluator
handling all `633` RSST configurations (linear patches, bowties, buried wheels) and
all `384` C-reducible quotients directly from `seedK3` with zero intermediate atom tables.
-/

namespace PureTangleKempe

open SingleRuleK3

/-! ## 1. Bitmask, Pascal-Comb & Unboxed Pack/Swap Primitives -/

def repUnitAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc, _ => acc
  | fuel + 1, c, cur, curSpan, acc, accSpan =>
      if c == 0 then acc
      else
        let (acc', accSpan') :=
          if c % 2 == 1 then (acc ||| (cur <<< accSpan), accSpan + curSpan)
          else (acc, accSpan)
        let c' := c / 2
        if c' == 0 then acc'
        else repUnitAux fuel c' (cur ||| (cur <<< curSpan)) (curSpan * 2) acc' accSpan'

def repUnit (P count : Nat) : Nat :=
  if count == 0 then 0
  else repUnitAux 64 count 1 P 0 0

def combMask (P w count : Nat) : Nat :=
  if count == 0 || w == 0 then 0
  else repUnit P count * ((1 <<< w) - 1)

def parityMaskAux : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k + 1, span, m =>
      let comp := ((1 <<< span) - 1) ^^^ m
      parityMaskAux k (span * 2) (m ||| (comp <<< span))

def parityMaskEven (kBits validPar : Nat) : Nat :=
  if kBits == 0 then if validPar == 0 then 1 else 0
  else parityMaskAux (kBits - 1) 1 (if validPar == 0 then 1 else 0)

def nextPascalRowAux (prev : Nat) : List Nat → List Nat
  | [] => [1]
  | x :: xs => (prev + x) :: nextPascalRowAux x xs

def nextPascalRow : List Nat → List Nat
  | [] => [1]
  | x :: xs => x :: nextPascalRowAux x xs

def pascalRowsAux : Nat → List Nat → List (List Nat)
  | 0, cur => [cur]
  | t + 1, cur => cur :: pascalRowsAux t (nextPascalRow cur)

def pascalRows (d : Nat) : List (List Nat) :=
  pascalRowsAux d [1]

inductive PackSteps where
  | nil
  | cons (gap mEven mOddTarget : Nat) (rest : PackSteps)
  deriving Repr, Inhabited

def PackSteps.reverseAux : PackSteps → PackSteps → PackSteps
  | .nil, acc => acc
  | .cons gap mEven mOddTarget rest, acc =>
      PackSteps.reverseAux rest (.cons gap mEven mOddTarget acc)

def PackSteps.reverse (s : PackSteps) : PackSteps :=
  PackSteps.reverseAux s .nil

def buildPackStepsAux : Nat → Nat → Nat → Nat → PackSteps
  | 0, _, _, _ => .nil
  | fuel + 1, nb, curW, curStride =>
      if nb <= 1 || curW == curStride then .nil
      else
        let gap := curStride - curW
        let nEven := (nb + 1) / 2
        let nOdd := nb / 2
        let mEven := combMask (2 * curStride) curW nEven
        let mOddTarget := combMask (2 * curStride) curW nOdd <<< curW
        .cons gap mEven mOddTarget
          (buildPackStepsAux fuel ((nb + 1) / 2) (curW * 2) (curStride * 2))

def buildPackSteps (nb W stride : Nat) : PackSteps :=
  if nb <= 1 || W == stride then .nil
  else buildPackStepsAux 32 nb W stride

def applyPackLoop : PackSteps → Nat → Nat
  | .nil, x => x
  | .cons gap mEven mOddTarget rest, x =>
      let x' := (x &&& mEven) ||| ((x >>> gap) &&& mOddTarget)
      applyPackLoop rest x'

@[inline] def applyPack (steps : PackSteps) (X : Nat) : Nat :=
  if X == 0 then 0 else applyPackLoop steps X

def applyUnpackLoop : PackSteps → Nat → Nat
  | .nil, x => x
  | .cons gap mEven mOddTarget rest, x =>
      let x' := (x &&& mEven) ||| ((x &&& mOddTarget) <<< gap)
      applyUnpackLoop rest x'

@[inline] def applyUnpack (revSteps : PackSteps) (X : Nat) : Nat :=
  if X == 0 then 0 else applyUnpackLoop revSteps X

inductive SwapSteps where
  | nil
  | cons (w c0 c1 c2 : Nat) (rest : SwapSteps)
  deriving Repr, Inhabited

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

def buildSwapStepsAux : Nat → Nat → Nat → SwapSteps
  | 0, _, _ => .nil
  | i + 1, w, p3RemDiv3 =>
      let c0 := combMask (3 * w) w p3RemDiv3
      let c1 := c0 <<< w
      let c2 := c1 <<< w
      .cons w c0 c1 c2 (buildSwapStepsAux i (3 * w) (p3RemDiv3 / 3))

def buildSwapSteps (d : Nat) : SwapSteps :=
  buildSwapStepsAux d 1 (pow3 (d - 1))

/-! ## 2. Noncrossing Matchings & RREF Prefix Trie (Exact Generator for Plan 2) -/

def ncmGo (fuel a : Nat) (recFn : List Nat → List (List (Nat × Nat)))
    (pre : List Nat) : List Nat → List (List (Nat × Nat))
  | [] => []
  | [b] => (recFn pre).map fun m1 => (a, b) :: m1
  | b :: c :: rest2 =>
      let m1s := recFn pre
      let m2s := recFn (c :: rest2)
      let cur := m1s.flatMap fun m1 => m2s.map fun m2 => (a, b) :: (m1 ++ m2)
      cur ++ ncmGo fuel a recFn (pre ++ [b, c]) rest2

def ncm : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ => []
  | fuel + 1, a :: rest => ncmGo fuel a (ncm fuel) [] rest

def arcSigs (n : Nat) (M : List (Nat × Nat)) : List (List Bool) :=
  (List.range n).map fun j => M.map fun (s, t) => decide (s <= j && j < t)

def indexOfSig {α : Type} [BEq α] : List α → α → Nat → Nat
  | [], _, idx => idx
  | x :: xs, target, idx => if x == target then idx else indexOfSig xs target (idx + 1)

def uniqSigs {α : Type} [BEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then uniqSigs xs acc else uniqSigs xs (x :: acc)

@[inline] def natLsb (x : Nat) : Nat :=
  let low := (x - 1) &&& x
  x - low

def reduceGen (g : Nat) : List Nat → Nat
  | [] => g
  | b :: bs =>
      let g' := if (g &&& natLsb b) != 0 then g ^^^ b else g
      reduceGen g' bs

def rrefInsert (g : Nat) (basis : List Nat) : List Nat :=
  let g' := reduceGen g basis
  if g' == 0 then basis
  else
    let l := natLsb g'
    let basis' := basis.map fun b => if (b &&& l) != 0 then b ^^^ g' else b
    g' :: basis'

def insertSortedNatByLsb (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if natLsb x <= natLsb y then x :: y :: ys else y :: insertSortedNatByLsb x ys

def sortNatsByLsb : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNatByLsb x (sortNatsByLsb xs)

/-! ## 3. Static `TrieNode2` Literals (`p = 1..7`, `in`/`ex`)

All 14 static RREF Catalan matching tries (`staticTrie2_1_in .. staticTrie2_7_ex`) are verified
in-kernel (`0` `native_decide`) to cover all Catalan non-crossing matchings `ncm (2 * p)` for
`p = 1..7` ($C_7 = 429$) by `PureTangleSoundness.checkStaticTriesCover_true` (line 8423). -/

inductive TrieNode2 where
  | node (bits : List Nat) (isLeaf : Bool) (children : List TrieNode2)
  deriving Inhabited

def staticTrie2_1_in : List TrieNode2 :=
  [.node [0] true []]

def staticTrie2_1_ex : List TrieNode2 :=
  [.node [0] true []]

def staticTrie2_2_in : List TrieNode2 :=
  [
    .node [0] false [.node [1, 2] true []],
    .node [0, 1] false [.node [2] true []]]

def staticTrie2_2_ex : List TrieNode2 :=
  [
    .node [0] false [.node [1, 2] true []],
    .node [0, 1] false [.node [2] true []]]

def staticTrie2_3_in : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [.node [3, 4] true []],
      .node [1, 4] false [.node [2, 3] true []]],
    .node [0, 1] false [
      .node [2] false [.node [3, 4] true []],
      .node [2, 3] false [.node [4] true []]],
    .node [0, 3] false [.node [1, 2] false [.node [4] true []]]]

def staticTrie2_3_ex : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [.node [3, 4] true []],
      .node [1, 4] false [.node [2, 3] true []]],
    .node [0, 1] false [
      .node [2] false [.node [3, 4] true []],
      .node [2, 3] false [.node [4] true []]],
    .node [0, 3] false [.node [1, 2] false [.node [4] true []]]]

def staticTrie2_4_in : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [.node [5, 6] true []],
        .node [3, 6] false [.node [4, 5] true []]],
      .node [1, 4] false [.node [2, 3] false [.node [5, 6] true []]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] true []],
        .node [2, 5] false [.node [3, 4] true []]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [.node [5, 6] true []],
        .node [3, 6] false [.node [4, 5] true []]],
      .node [2, 3] false [
        .node [4] false [.node [5, 6] true []],
        .node [4, 5] false [.node [6] true []]],
      .node [2, 5] false [.node [3, 4] false [.node [6] true []]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [.node [5, 6] true []],
        .node [4, 5] false [.node [6] true []]]],
    .node [0, 5] false [
      .node [1, 2] false [.node [3, 4] false [.node [6] true []]],
      .node [1, 4] false [.node [2, 3] false [.node [6] true []]]]]

def staticTrie2_4_ex : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [.node [5, 6] true []],
        .node [3, 6] false [.node [4, 5] true []]],
      .node [1, 4] false [.node [2, 3] false [.node [5, 6] true []]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] true []],
        .node [2, 5] false [.node [3, 4] true []]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [.node [5, 6] true []],
        .node [3, 6] false [.node [4, 5] true []]],
      .node [2, 3] false [
        .node [4] false [.node [5, 6] true []],
        .node [4, 5] false [.node [6] true []]],
      .node [2, 5] false [.node [3, 4] false [.node [6] true []]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [.node [5, 6] true []],
        .node [4, 5] false [.node [6] true []]]],
    .node [0, 5] false [
      .node [1, 2] false [.node [3, 4] false [.node [6] true []]],
      .node [1, 4] false [.node [2, 3] false [.node [6] true []]]]]

def staticTrie2_5_in : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [7, 8] true []]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] true []]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] true []],
          .node [3, 6] false [.node [4, 5] true []]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [4, 5] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]],
        .node [4, 7] false [.node [5, 6] false [.node [8] true []]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]],
      .node [2, 7] false [
        .node [3, 4] false [.node [5, 6] false [.node [8] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [8] true []]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [4, 5] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]],
        .node [4, 7] false [.node [5, 6] false [.node [8] true []]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [.node [5, 6] false [.node [8] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [8] true []]]],
      .node [1, 4] false [.node [2, 3] false [.node [5, 6] false [.node [8] true []]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [8] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [8] true []]]]]]

def staticTrie2_5_ex : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [7, 8] true []]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] true []]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] true []],
          .node [3, 6] false [.node [4, 5] true []]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] true []],
          .node [4, 7] false [.node [5, 6] true []]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [4, 5] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]],
        .node [4, 7] false [.node [5, 6] false [.node [8] true []]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]],
      .node [2, 7] false [
        .node [3, 4] false [.node [5, 6] false [.node [8] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [8] true []]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [.node [7, 8] true []],
          .node [5, 8] false [.node [6, 7] true []]],
        .node [4, 5] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]],
        .node [4, 7] false [.node [5, 6] false [.node [8] true []]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [.node [7, 8] true []],
          .node [6, 7] false [.node [8] true []]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [.node [5, 6] false [.node [8] true []]],
        .node [3, 6] false [.node [4, 5] false [.node [8] true []]]],
      .node [1, 4] false [.node [2, 3] false [.node [5, 6] false [.node [8] true []]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [8] true []]],
        .node [2, 5] false [.node [3, 4] false [.node [8] true []]]]]]

def staticTrie2_6_in : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] false [.node [9, 10] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [9, 10] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [9, 10] true []]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] true []]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] true []],
            .node [4, 7] false [.node [5, 6] true []]]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [4, 9] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]],
      .node [2, 7] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [2, 9] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [4, 9] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]]],
    .node [0, 9] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [7, 8] false [.node [10] true []]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] false [.node [10] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [10] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [10] true []]]]]]]

def staticTrie2_6_ex : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] false [.node [9, 10] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [9, 10] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [9, 10] true []]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] true []]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] true []]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] true []],
            .node [4, 7] false [.node [5, 6] true []]]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] true []],
            .node [5, 8] false [.node [6, 7] true []]]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [4, 9] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]],
      .node [2, 7] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [2, 9] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] true []],
            .node [6, 9] false [.node [7, 8] true []]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [4, 9] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [
            .node [7, 8] false [.node [9, 10] true []],
            .node [7, 10] false [.node [8, 9] true []]],
          .node [6, 7] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]],
          .node [6, 9] false [.node [7, 8] false [.node [10] true []]]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [8] false [.node [9, 10] true []],
            .node [8, 9] false [.node [10] true []]]]]],
    .node [0, 9] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]],
        .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [.node [7, 8] false [.node [10] true []]],
          .node [5, 8] false [.node [6, 7] false [.node [10] true []]]]],
      .node [1, 6] false [
        .node [2, 3] false [.node [4, 5] false [.node [7, 8] false [.node [10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [7, 8] false [.node [10] true []]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [10] true []]],
          .node [4, 7] false [.node [5, 6] false [.node [10] true []]]],
        .node [2, 5] false [.node [3, 4] false [.node [6, 7] false [.node [10] true []]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [10] true []]],
          .node [3, 6] false [.node [4, 5] false [.node [10] true []]]]]]]

def staticTrie2_7_in : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [3, 12] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] false [.node [11, 12] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [11, 12] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [11, 12] true []]]]]],
      .node [1, 12] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10, 11] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [10, 11] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [10, 11] true []]]]],
        .node [2, 11] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
          .node [3, 10] false [
            .node [4, 5] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
            .node [4, 9] false [
              .node [5, 6] false [.node [7, 8] true []],
              .node [5, 8] false [.node [6, 7] true []]]]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [3, 12] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [4, 9] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [4, 11] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [2, 7] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [2, 9] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [2, 11] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [4, 9] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [4, 11] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]]],
    .node [0, 9] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]]],
    .node [0, 11] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] false [.node [12] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [12] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [12] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [12] true []]]]]]]]

def staticTrie2_7_ex : List TrieNode2 :=
  [
    .node [0] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [3, 12] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] false [.node [11, 12] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [11, 12] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [11, 12] true []]]]]],
      .node [1, 12] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [10, 11] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [10, 11] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [10, 11] true []]]]],
        .node [2, 11] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [9, 10] true []]]],
          .node [3, 10] false [
            .node [4, 5] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [8, 9] true []]],
            .node [4, 9] false [
              .node [5, 6] false [.node [7, 8] true []],
              .node [5, 8] false [.node [6, 7] true []]]]]]],
    .node [0, 1] false [
      .node [2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [11, 12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [11, 12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [11, 12] true []]]]],
        .node [3, 12] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [10, 11] true []]]],
          .node [4, 11] false [
            .node [5, 6] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [9, 10] true []]],
            .node [5, 10] false [
              .node [6, 7] false [.node [8, 9] true []],
              .node [6, 9] false [.node [7, 8] true []]]]]],
      .node [2, 3] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [4, 9] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [4, 11] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]],
      .node [2, 5] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [2, 7] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [2, 9] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [2, 11] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]]]],
    .node [0, 3] false [
      .node [1, 2] false [
        .node [4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [11, 12] true []]]],
          .node [5, 12] false [
            .node [6, 7] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [10, 11] true []]],
            .node [6, 11] false [
              .node [7, 8] false [.node [9, 10] true []],
              .node [7, 10] false [.node [8, 9] true []]]]],
        .node [4, 5] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [4, 7] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [4, 9] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [4, 11] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]]],
    .node [0, 5] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [6] false [
            .node [7, 8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [11, 12] true []]],
            .node [7, 12] false [
              .node [8, 9] false [.node [10, 11] true []],
              .node [8, 11] false [.node [9, 10] true []]]],
          .node [6, 7] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]],
          .node [6, 9] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [6, 11] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]]],
    .node [0, 7] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [8] false [
              .node [9, 10] false [.node [11, 12] true []],
              .node [9, 12] false [.node [10, 11] true []]],
            .node [8, 9] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]],
            .node [8, 11] false [.node [9, 10] false [.node [12] true []]]]]]],
    .node [0, 9] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [5, 8] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [4, 7] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [
            .node [5, 6] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]],
          .node [3, 6] false [
            .node [4, 5] false [
              .node [10] false [.node [11, 12] true []],
              .node [10, 11] false [.node [12] true []]]]]]],
    .node [0, 11] false [
      .node [1, 2] false [
        .node [3, 4] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [3, 6] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [3, 8] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [3, 10] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]]],
      .node [1, 4] false [
        .node [2, 3] false [
          .node [5, 6] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]],
          .node [5, 8] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [5, 10] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]]],
      .node [1, 6] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [7, 8] false [.node [9, 10] false [.node [12] true []]],
            .node [7, 10] false [.node [8, 9] false [.node [12] true []]]]]],
      .node [1, 8] false [
        .node [2, 3] false [
          .node [4, 5] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [.node [6, 7] false [.node [9, 10] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [9, 10] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [9, 10] false [.node [12] true []]]]]],
      .node [1, 10] false [
        .node [2, 3] false [
          .node [4, 5] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]],
          .node [4, 7] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [4, 9] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]]],
        .node [2, 5] false [
          .node [3, 4] false [
            .node [6, 7] false [.node [8, 9] false [.node [12] true []]],
            .node [6, 9] false [.node [7, 8] false [.node [12] true []]]]],
        .node [2, 7] false [
          .node [3, 4] false [.node [5, 6] false [.node [8, 9] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [8, 9] false [.node [12] true []]]]],
        .node [2, 9] false [
          .node [3, 4] false [
            .node [5, 6] false [.node [7, 8] false [.node [12] true []]],
            .node [5, 8] false [.node [6, 7] false [.node [12] true []]]],
          .node [3, 6] false [.node [4, 5] false [.node [7, 8] false [.node [12] true []]]],
          .node [3, 8] false [
            .node [4, 5] false [.node [6, 7] false [.node [12] true []]],
            .node [4, 7] false [.node [5, 6] false [.node [12] true []]]]]]]]

def getStaticTrie2 (p : Nat) (isIn0 : Bool) : List TrieNode2 :=
  if isIn0 then
    match p with
    | 1 => staticTrie2_1_in
    | 2 => staticTrie2_2_in
    | 3 => staticTrie2_3_in
    | 4 => staticTrie2_4_in
    | 5 => staticTrie2_5_in
    | 6 => staticTrie2_6_in
    | 7 => staticTrie2_7_in
    | _ => []
  else
    match p with
    | 1 => staticTrie2_1_ex
    | 2 => staticTrie2_2_ex
    | 3 => staticTrie2_3_ex
    | 4 => staticTrie2_4_ex
    | 5 => staticTrie2_5_ex
    | 6 => staticTrie2_6_ex
    | 7 => staticTrie2_7_ex
    | _ => []

def natToBitsAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, idx, x =>
      if x == 0 then []
      else if x % 2 == 1 then idx :: natToBitsAux fuel (idx + 1) (x / 2)
      else natToBitsAux fuel (idx + 1) (x / 2)

def natToBits (x : Nat) : List Nat :=
  natToBitsAux 64 0 x

def eqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && eqNatList xs ys
  | _, _ => false

mutual
def eqTrie2 : TrieNode2 → TrieNode2 → Bool
  | .node b1 l1 c1, .node b2 l2 c2 =>
      eqNatList b1 b2 && (l1 == l2) && eqTrie2List c1 c2

def eqTrie2List : List TrieNode2 → List TrieNode2 → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqTrie2 x y && eqTrie2List xs ys
  | _, _ => false
end

def applyGenBits (mbList : List Nat) (y : Nat) : List Nat → Nat
  | [] => y
  | b :: bs =>
      let mb := mbList.getD b 0
      let bw := 1 <<< b
      let y' := ((y &&& mb) <<< bw) ||| ((y >>> bw) &&& mb)
      applyGenBits mbList y' bs

mutual
def evalTrieNode2 (mbList : List Nat) (X surv : Nat) : TrieNode2 → Nat
  | .node bits isLeaf children =>
      let y := applyGenBits mbList X bits
      let xNext := X &&& y
      if xNext == 0 then surv
      else
        let s1 := if isLeaf then surv ||| xNext else surv
        evalTrieNodes2 mbList xNext children s1

def evalTrieNodes2 (mbList : List Nat) (X : Nat) : List TrieNode2 → Nat → Nat
  | [], surv => surv
  | node :: rest, surv =>
      let surv' := evalTrieNode2 mbList X surv node
      evalTrieNodes2 mbList X rest surv'
end

def evalTrie2 (U : Nat) (trie : List TrieNode2) (mbList : List Nat) : Nat :=
  if U == 0 then 0
  else evalTrieNodes2 mbList U trie 0

/-! ## 4. Precompiled `GenShifts` / `TrieNode3` & Unboxed `RingCtx` -/

inductive GenShifts where
  | nil
  | cons (bw mb : Nat) (rest : GenShifts)
  deriving Repr, Inhabited

inductive TrieNode3 where
  | node (shifts : GenShifts) (isLeaf : Bool) (children : List TrieNode3)
  deriving Inhabited

def compileGenBits (mbList : List Nat) : List Nat → GenShifts
  | [] => .nil
  | b :: bs => .cons (1 <<< b) (mbList.getD b 0) (compileGenBits mbList bs)

mutual
def compileTrieNode (mbList : List Nat) : TrieNode2 → TrieNode3
  | .node bits isLeaf children =>
      .node (compileGenBits mbList bits) isLeaf (compileTrieNodes mbList children)

def compileTrieNodes (mbList : List Nat) : List TrieNode2 → List TrieNode3
  | [] => []
  | n :: ns => compileTrieNode mbList n :: compileTrieNodes mbList ns
end

def applyGenShifts (y : Nat) : GenShifts → Nat
  | .nil => y
  | .cons bw mb rest =>
      let y' := ((y &&& mb) <<< bw) ||| ((y >>> bw) &&& mb)
      applyGenShifts y' rest

mutual
def evalTrieNode3 (X surv : Nat) : TrieNode3 → Nat
  | .node shifts isLeaf children =>
      let y := applyGenShifts X shifts
      let xNext := X &&& y
      if xNext == 0 then surv
      else
        let s1 := if isLeaf then surv ||| xNext else surv
        evalTrieNodes3 xNext children s1

def evalTrieNodes3 (X : Nat) : List TrieNode3 → Nat → Nat
  | [], surv => surv
  | node :: rest, surv =>
      let surv' := evalTrieNode3 X surv node
      evalTrieNodes3 X rest surv'
end

@[inline] def evalTrie3 (U : Nat) (trie : List TrieNode3) : Nat :=
  if U == 0 then 0
  else evalTrieNodes3 U trie 0

structure FwdRow where
  bw : Nat
  kShift : Nat
  ms : Nat
  packBw3 : PackSteps
  unpackU : PackSteps
  deriving Repr

structure FwdMerge where
  w0 : Nat
  unpack0 : PackSteps
  unpack1 : PackSteps
  deriving Repr

structure FwdStep where
  rows : List FwdRow
  merges : List FwdMerge
  deriving Repr

structure InvSplit where
  w0 : Nat
  mk0 : Nat
  mk1 : Nat
  pack0 : PackSteps
  pack1 : PackSteps
  deriving Repr

structure InvBuild where
  bw : Nat
  kShift : Nat
  mEven : Nat
  mOdd : Nat
  packU : PackSteps
  unpackBw3 : PackSteps
  deriving Repr

structure InvStep where
  t : Nat
  splits : List InvSplit
  builds : List InvBuild
  deriving Repr

structure ExLayer where
  kEx : Nat
  halfW : Nat
  pAll : Nat
  qAll : Nat
  packEx : PackSteps
  unpackEx : PackSteps
  trieEx : List TrieNode3

structure PLayer where
  kIn : Nat
  trieIn : List TrieNode3
  exOpt : Option ExLayer

structure RingCtx where
  r : Nat
  d : Nat
  cm : List (List Nat)
  prop : Nat
  swapSteps : SwapSteps
  fwdSteps : List FwdStep
  invSteps : List InvStep
  pLayers : List PLayer

def buildColMasksAux : Nat → Nat → Nat → List (List Nat) → List (List Nat)
  | 0, _, _, cm => cm.reverse
  | rem + 1, t, w, cm =>
      let prev := cm.headD [1, 0, 0, 0]
      let newT := [0, 1, 2, 3].map fun targetC =>
        [1, 2, 3].foldl (fun acc s =>
          let src := prev.getD (targetC ^^^ s) 0
          acc ||| (src <<< ((s - 1) * w))) 0
      let cm' := cm.map fun row =>
        row.map fun mm => mm ||| (mm <<< w) ||| (mm <<< (2 * w))
      buildColMasksAux rem (t + 1) (w * 3) (newT :: cm')

def buildColMasks (r : Nat) : List (List Nat) :=
  buildColMasksAux (r - 1) 1 1 [[1, 0, 0, 0]]

def buildRingCtx (r : Nat) : RingCtx :=
  let d := r - 1
  let prows := pascalRows d
  let cLast := prows.getD d []
  let cm := buildColMasks r
  let lastCm := cm.getD (r - 1) [0, 0, 0, 0]
  let prop := (lastCm.getD 1 0) ||| (lastCm.getD 2 0) ||| (lastCm.getD 3 0)
  let swapSteps := buildSwapSteps d
  let fwdSteps := (List.range d).map fun t =>
    let p3Rem := pow3 (d - 1 - t)
    let ckRow := prows.getD t []
    let rows := (List.range (t + 1)).map fun k =>
      let ck := ckRow.getD k 0
      let kShift := 1 <<< k
      let bw := kShift * ck
      let ms := combMask (3 * bw) bw p3Rem
      let packBw3 := buildPackSteps p3Rem bw (3 * bw)
      let nUnits := ck * p3Rem
      let unpackU := (buildPackSteps nUnits kShift (kShift * 2)).reverse
      { bw, kShift, ms, packBw3, unpackU }
    let merges := (List.range t).map fun kp0 =>
      let kp := kp0 + 1
      let w0 := (ckRow.getD kp 0) <<< kp
      let w1 := (ckRow.getD (kp - 1) 0) <<< kp
      let wtot := w0 + w1
      { w0
        unpack0 := (buildPackSteps p3Rem w0 wtot).reverse
        unpack1 := (buildPackSteps p3Rem w1 wtot).reverse }
    { rows, merges }
  let invSteps := (List.range d).map fun idx =>
    let t := d - 1 - idx
    let p3Rem := pow3 idx
    let prevC := prows.getD t []
    let splits := (List.range t).map fun kp0 =>
      let kp := kp0 + 1
      let w0 := (prevC.getD kp 0) <<< kp
      let w1 := (prevC.getD (kp - 1) 0) <<< kp
      let wtot := w0 + w1
      { w0
        mk0 := combMask wtot w0 p3Rem
        mk1 := combMask wtot w1 p3Rem <<< w0
        pack0 := buildPackSteps p3Rem w0 wtot
        pack1 := buildPackSteps p3Rem w1 wtot }
    let builds := (List.range (t + 1)).map fun k =>
      let ck := prevC.getD k 0
      let kShift := 1 <<< k
      let bw := kShift * ck
      let nUnits := ck * p3Rem
      let mEven := combMask (2 * kShift) kShift nUnits
      let mOdd := mEven <<< kShift
      { bw
        kShift
        mEven
        mOdd
        packU := buildPackSteps nUnits kShift (2 * kShift)
        unpackBw3 := (buildPackSteps p3Rem bw (3 * bw)).reverse }
    { t, splits, builds }
  let pLayers := (List.range (r / 2)).map fun p0 =>
    let p := p0 + 1
    let kBits := 2 * p - 1
    let kIn := 2 * p - 1
    let nIn := cLast.getD kIn 0
    let mbIn := (List.range kBits).map fun b =>
      combMask (2 * (1 <<< b)) (1 <<< b) (nIn <<< (kBits - 1 - b))
    let trieIn := compileTrieNodes mbIn (getStaticTrie2 p true)
    let kEx := 2 * p
    let exOpt :=
      if kEx <= d then
        let nEx := cLast.getD kEx 0
        let n1 := d - kEx
        let validPar := 1 - (n1 % 2)
        let pm := parityMaskEven kEx validPar
        let halfW := 1 <<< (kEx - 1)
        let fullW := 1 <<< kEx
        let qm := ((1 <<< halfW) - 1) ^^^ pm
        let ru := repUnit fullW nEx
        let pAll := ru * pm
        let qAll := ru * qm
        let packEx := buildPackSteps nEx halfW fullW
        let mbEx := (List.range kBits).map fun b =>
          combMask (2 * (1 <<< b)) (1 <<< b) (nEx <<< (kBits - 1 - b))
        let trieEx := compileTrieNodes mbEx (getStaticTrie2 p false)
        some { kEx, halfW, pAll, qAll, packEx, unpackEx := packEx.reverse, trieEx }
      else none
    { kIn, trieIn, exOpt }
  { r, d, cm, prop, swapSteps, fwdSteps, invSteps, pLayers }

/-! ## 5. Single-Pass Forward/Inverse Pascal & ButterflyXor Kempe Engine -/

@[inline] def fwdStepCell (row : FwdRow) (ak : Nat) : Nat × Nat :=
  if ak == 0 then (0, 0)
  else
    let x1 := applyPack row.packBw3 (ak &&& row.ms)
    let x2 := applyPack row.packBw3 ((ak >>> row.bw) &&& row.ms)
    let x3 := applyPack row.packBw3 ((ak >>> (2 * row.bw)) &&& row.ms)
    let yk := applyUnpack row.unpackU x2 ||| (applyUnpack row.unpackU x3 <<< row.kShift)
    (x1, yk)

def fwdStepTail (prevY : Nat) : List FwdRow → List FwdMerge → List Nat → List Nat
  | [], [], [] => [prevY]
  | row :: rows, mg :: merges, ak :: as =>
      let (x1, yk) := fwdStepCell row ak
      let mid := applyUnpack mg.unpack0 x1 ||| (applyUnpack mg.unpack1 prevY <<< mg.w0)
      mid :: fwdStepTail yk rows merges as
  | _, _, _ => [prevY]

def fwdStepExec (step : FwdStep) (A : List Nat) : List Nat :=
  match step.rows, A with
  | row0 :: rows, a0 :: as =>
      let (x10, y0) := fwdStepCell row0 a0
      x10 :: fwdStepTail y0 rows step.merges as
  | _, _ => []

def fwdLoop : List FwdStep → List Nat → List Nat
  | [], A => A
  | step :: steps, A => fwdLoop steps (fwdStepExec step A)

def forwardPascal (ctx : RingCtx) (B : Nat) : List Nat :=
  fwdLoop ctx.fwdSteps [B]

@[inline] def invBuildOne (bd : InvBuild) (x1 yk : Nat) : Nat :=
  let x2 := applyPack bd.packU (yk &&& bd.mEven)
  let x3 := applyPack bd.packU ((yk &&& bd.mOdd) >>> bd.kShift)
  applyUnpack bd.unpackBw3 x1 |||
    (applyUnpack bd.unpackBw3 x2 <<< bd.bw) |||
    (applyUnpack bd.unpackBw3 x3 <<< (2 * bd.bw))

def invStepLoop (x1 : Nat) : List InvBuild → List InvSplit → List Nat → List Nat
  | [bd], [], [aLast] => [invBuildOne bd x1 aLast]
  | bd :: bds, sp :: sps, aNext :: as =>
      let yk := applyPack sp.pack1 ((aNext &&& sp.mk1) >>> sp.w0)
      let x1Next := applyPack sp.pack0 (aNext &&& sp.mk0)
      invBuildOne bd x1 yk :: invStepLoop x1Next bds sps as
  | _, _, _ => []

def invStepExec (step : InvStep) (A : List Nat) : List Nat :=
  match A with
  | [] => []
  | a0 :: rest => invStepLoop a0 step.builds step.splits rest

def invLoop : List InvStep → List Nat → List Nat
  | [], A => A
  | step :: steps, A => invLoop steps (invStepExec step A)

def inversePascal (ctx : RingCtx) (A : List Nat) : Nat :=
  match invLoop ctx.invSteps A with
  | [] => 0
  | x :: _ => x

@[inline] def evalExLayer (ex : ExLayer) (ak : Nat) : Nat :=
  if ak == 0 then 0
  else
    let uEx := (ak &&& ex.pAll) ||| ((ak >>> ex.halfW) &&& ex.qAll)
    let uExPacked := applyPack ex.packEx uEx
    let sExPacked := evalTrie3 uExPacked ex.trieEx
    let sExUnpacked := applyUnpack ex.unpackEx sExPacked
    (sExUnpacked &&& ex.pAll) ||| ((sExUnpacked &&& ex.qAll) <<< ex.halfW)

def oneThetaLayers : List PLayer → List Nat → List Nat
  | [], _ => []
  | layer :: layers, aIn :: restA =>
      let sIn := evalTrie3 aIn layer.trieIn
      match layer.exOpt, restA with
      | some ex, aEx :: restA2 =>
          sIn :: evalExLayer ex aEx :: oneThetaLayers layers restA2
      | none, _ =>
          sIn :: oneThetaLayers layers restA
      | some _, [] => [sIn]
  | _, [] => []

def oneTheta (ctx : RingCtx) (B : Nat) : Nat :=
  match forwardPascal ctx B with
  | [] => 0
  | a0 :: aTail =>
      inversePascal ctx (a0 :: oneThetaLayers ctx.pLayers aTail)

def combSwap213Loop : SwapSteps → Nat → Nat
  | .nil, x => x
  | .cons w c0 _ c2 rest, x =>
      let x' := ((x &&& c0) <<< w) ||| ((x >>> w) &&& c0) ||| (x &&& c2)
      combSwap213Loop rest x'

@[inline] def combSwap213 (steps : SwapSteps) (X : Nat) : Nat :=
  if X == 0 then 0 else combSwap213Loop steps X

/-- Pure **2-cone** Kempe step (`θ ∈ {1, 2}` only, dropping `θ = 3` / `combSwap321`):
since `combSwap213` swaps `θ = 1 ↔ θ = 2` as an involution on `V₄`-normalized masks,
`B &&& s1 &&& combSwap213 s1` preserves `perm213`-invariance and computes exact `{1, 2}`-closure. -/
def kempeStep (ctx : RingCtx) (B : Nat) : Nat :=
  let s1 := oneTheta ctx B
  let s2 := combSwap213 ctx.swapSteps s1
  B &&& s1 &&& s2

def runKempeLoop (ctx : RingCtx) (target : Nat) : Nat → Nat → Bool
  | 0, B => (B &&& target) == 0
  | fuel + 1, B =>
      if (B &&& target) == 0 then true
      else
        let Bnext := kempeStep ctx B
        if Bnext == B then false
        else runKempeLoop ctx target fuel Bnext

def kempeStepN (ctx : RingCtx) : Nat → Nat → Nat
  | 0, B => B
  | n + 1, B => kempeStepN ctx n (kempeStep ctx B)

/-! ### 5.1 Fused `StrideOp` + `PeriodicPack` Fast Kempe Engine (`FastCtx`) -/

inductive StrideOp where
  | pack (steps : PackSteps)
  | unpack (revSteps : PackSteps)
  deriving Repr, Inhabited

def buildStrideOp (nb sIn sOut : Nat) : StrideOp :=
  if sOut <= sIn then .pack (buildPackSteps nb sOut sIn)
  else .unpack (buildPackSteps nb sIn sOut).reverse

@[inline] def applyStride (op : StrideOp) (X : Nat) : Nat :=
  match op with
  | .pack steps => applyPack steps X
  | .unpack revSteps => applyUnpack revSteps X

def buildPeriodicPackAux : Nat → Nat → Nat → Nat → Nat → Nat → PackSteps
  | 0, _, _, _, _, _ => .nil
  | fuel + 1, nb, curW, curStride, activeW, repBlock =>
      if nb <= 1 || curW == curStride then .nil
      else
        let gap := curStride - curW
        let nEven := (nb + 1) / 2
        let nOdd := nb / 2
        let mE0 := combMask (2 * curStride) curW nEven &&& ((1 <<< activeW) - 1)
        let mO0 := (combMask (2 * curStride) curW nOdd <<< curW) &&& ((1 <<< (activeW - gap)) - 1)
        .cons gap (repBlock * mE0) (repBlock * mO0)
          (buildPeriodicPackAux fuel ((nb + 1) / 2) (curW * 2) (curStride * 2) activeW repBlock)

def buildPeriodicPack (nb W stride activeW blockW nBlocks : Nat) : PackSteps :=
  if nb <= 1 || W == stride then .nil
  else buildPeriodicPackAux 32 nb W stride activeW (repUnit blockW nBlocks)

structure FwdRowS where
  bw : Nat
  kShift : Nat
  wPrev0 : Nat
  ms1 : Nat
  mLo3 : Nat
  mHi3 : Nat
  unpackCk3 : PackSteps
  stride1 : StrideOp
  stride23 : StrideOp
  deriving Repr

structure InvBuildS where
  bw : Nat
  kShift : Nat
  wPrev0 : Nat
  mk0 : Nat
  mk1 : Nat
  mEven3 : Nat
  mOdd3 : Nat
  packCk3 : PackSteps
  stride1 : StrideOp
  stride23 : StrideOp
  deriving Repr

structure FwdStepS where
  rows : List FwdRowS
  deriving Repr

structure InvStepS where
  t : Nat
  builds : List InvBuildS
  deriving Repr

structure FastCtx where
  base : RingCtx
  fwdS : List FwdStepS
  invS : List InvStepS

def buildFastCtx (r : Nat) : FastCtx :=
  let base := buildRingCtx r
  let d := r - 1
  let prows := pascalRows d
  let fwdS := (List.range d).map fun t =>
    let p3Rem := pow3 (d - 1 - t)
    let ckRow := prows.getD t []
    let nextRow := prows.getD (t + 1) []
    let rows := (List.range (t + 1)).map fun k =>
      let ck := ckRow.getD k 0
      let kShift := 1 <<< k
      let bw := kShift * ck
      let sIn := 3 * bw
      let wCurTot := (nextRow.getD k 0) <<< k
      let wNextTot := (nextRow.getD (k + 1) 0) <<< (k + 1)
      let wNext0 := (ckRow.getD (k + 1) 0) <<< (k + 1)
      let ms1 := combMask sIn bw p3Rem
      let mLo3 := combMask sIn bw p3Rem
      let mHi3 := mLo3 <<< bw
      let unpackCk3 := (buildPeriodicPack ck kShift (2 * kShift) (2 * bw) sIn p3Rem).reverse
      let stride1 := buildStrideOp p3Rem sIn wCurTot
      let stride23 := buildStrideOp p3Rem sIn wNextTot
      { bw, kShift, wPrev0 := wNext0, ms1, mLo3, mHi3, unpackCk3, stride1, stride23 }
    { rows }
  let invS := (List.range d).map fun idx =>
    let t := d - 1 - idx
    let p3Rem := pow3 idx
    let prevC := prows.getD t []
    let nextC := prows.getD (t + 1) []
    let builds := (List.range (t + 1)).map fun k =>
      let ck := prevC.getD k 0
      let kShift := 1 <<< k
      let bw := kShift * ck
      let sOut := 3 * bw
      let wCurTot := (nextC.getD k 0) <<< k
      let wNextTot := (nextC.getD (k + 1) 0) <<< (k + 1)
      let wNext0 := (prevC.getD (k + 1) 0) <<< (k + 1)
      let mk0 := combMask wCurTot bw p3Rem
      let mk1 := combMask wNextTot (2 * bw) p3Rem <<< wNext0
      let mE0 := combMask (2 * kShift) kShift ck &&& ((1 <<< (2 * bw)) - 1)
      let mEven3 := repUnit sOut p3Rem * mE0
      let mOdd3 := mEven3 <<< kShift
      let packCk3 := buildPeriodicPack ck kShift (2 * kShift) (2 * bw) sOut p3Rem
      let stride1 := buildStrideOp p3Rem wCurTot sOut
      let stride23 := buildStrideOp p3Rem wNextTot sOut
      { bw, kShift, wPrev0 := wNext0, mk0, mk1, mEven3, mOdd3, packCk3, stride1, stride23 }
    { t, builds }
  { base, fwdS, invS }

@[inline] def fwdCellS (row : FwdRowS) (ak : Nat) : Nat × Nat :=
  if ak == 0 then (0, 0)
  else
    let x1s := applyStride row.stride1 (ak &&& row.ms1)
    let akShift := ak >>> row.bw
    let yLoc :=
      match row.unpackCk3 with
      | .nil => akShift &&& (row.mLo3 ||| row.mHi3)
      | uCk =>
          let lo := akShift &&& row.mLo3
          let hi := (akShift &&& row.mHi3) >>> row.bw
          applyUnpack uCk lo ||| (applyUnpack uCk hi <<< row.kShift)
    let ys := applyStride row.stride23 yLoc <<< row.wPrev0
    (x1s, ys)

def fwdTailS (prevYs : Nat) : List FwdRowS → List Nat → List Nat
  | [], [] => [prevYs]
  | row :: rows, ak :: as =>
      let (x1s, ys) := fwdCellS row ak
      (x1s ||| prevYs) :: fwdTailS ys rows as
  | _, _ => [prevYs]

def fwdExecS (step : FwdStepS) (A : List Nat) : List Nat :=
  match step.rows, A with
  | row0 :: rows, a0 :: as =>
      let (x10, ys0) := fwdCellS row0 a0
      x10 :: fwdTailS ys0 rows as
  | _, _ => []

def fwdLoopS : List FwdStepS → List Nat → List Nat
  | [], A => A
  | step :: steps, A => fwdLoopS steps (fwdExecS step A)

def forwardPascalFast (fctx : FastCtx) (B : Nat) : List Nat :=
  fwdLoopS fctx.fwdS [B]

@[inline] def invBuildS (bd : InvBuildS) (aCur aNext : Nat) : Nat :=
  let x1s := applyStride bd.stride1 (aCur &&& bd.mk0)
  let ys := applyStride bd.stride23 ((aNext &&& bd.mk1) >>> bd.wPrev0)
  let p23 :=
    match bd.packCk3 with
    | .nil => ys
    | pCk =>
        let lo := applyPack pCk (ys &&& bd.mEven3)
        let hi := applyPack pCk ((ys &&& bd.mOdd3) >>> bd.kShift)
        lo ||| (hi <<< bd.bw)
  x1s ||| (p23 <<< bd.bw)

def invLoopSStep : List InvBuildS → List Nat → List Nat
  | [bd], [aCur, aLast] => [invBuildS bd aCur aLast]
  | bd :: bds, aCur :: aNext :: rest =>
      invBuildS bd aCur aNext :: invLoopSStep bds (aNext :: rest)
  | _, _ => []

def invLoopS : List InvStepS → List Nat → List Nat
  | [], A => A
  | step :: steps, A => invLoopS steps (invLoopSStep step.builds A)

def inversePascalFast (fctx : FastCtx) (A : List Nat) : Nat :=
  match invLoopS fctx.invS A with
  | [] => 0
  | x :: _ => x

def oneThetaFast (fctx : FastCtx) (B : Nat) : Nat :=
  match forwardPascalFast fctx B with
  | [] => 0
  | a0 :: aTail =>
      inversePascalFast fctx (a0 :: oneThetaLayers fctx.base.pLayers aTail)

def kempeStepFast (fctx : FastCtx) (B : Nat) : Nat :=
  let s1 := oneThetaFast fctx B
  let s2 := combSwap213 fctx.base.swapSteps s1
  B &&& s1 &&& s2

def runKempeLoopFast (fctx : FastCtx) (target : Nat) : Nat → Nat → Bool
  | 0, B => (B &&& target) == 0
  | fuel + 1, B =>
      if (B &&& target) == 0 then true
      else
        let Bnext := kempeStepFast fctx B
        if Bnext == B then false
        else runKempeLoopFast fctx target fuel Bnext

def kempeStepNFast (fctx : FastCtx) : Nat → Nat → Nat
  | 0, B => B
  | n + 1, B => kempeStepNFast fctx n (kempeStepFast fctx B)

/-! ## 6. Configuration Spec & Unified Bit-Parallel `SingleRuleK3.K3Prog` Evaluator -/

structure Conf where
  name : String
  r : Nat
  m : Nat
  ringAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  rsstExt : Nat := 0
  rsstContract : Nat := 0
  deriving Inhabited, Repr

def indexOfNat (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else (indexOfNat x ys).map (· + 1)

def eraseIdxNat : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseIdxNat xs i

def drop2Bits (pos code : Nat) : Nat :=
  let lo := code &&& ((1 <<< (2 * pos)) - 1)
  let hi := code >>> (2 * (pos + 1))
  lo ||| (hi <<< (2 * pos))

def mergeRow (code mask : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if mask == 0 then [] else [(code, mask)]
  | (c, m) :: rest =>
      if mask == 0 then (c, m) :: rest
      else if c == code then (c, m ||| mask) :: rest
      else if code < c then (code, mask) :: (c, m) :: rest
      else (c, m) :: mergeRow code mask rest

def expandRows (sh : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c, m) :: rest =>
      if m == 0 then expandRows sh rest
      else
        (c, m) :: (c ||| (1 <<< sh), m) ::
        (c ||| (2 <<< sh), m) :: (c ||| (3 <<< sh), m) :: expandRows sh rest

def expandVar (r x : Nat) (st : List Nat × List (Nat × Nat)) :
    List Nat × List (Nat × Nat) :=
  if x < r then st
  else
    match indexOfNat x st.1 with
    | some _ => st
    | none => (st.1 ++ [x], expandRows (2 * st.1.length) st.2)

@[inline] def vertColMask (cm : List (List Nat)) (r z : Nat) (fvars : List Nat)
    (code m c : Nat) : Nat :=
  if z < r then m &&& ((cm.getD z []).getD c 0)
  else
    match indexOfNat z fvars with
    | some pos => if ((code >>> (2 * pos)) % 4) == c then m else 0
    | none => if c == 0 then m else 0

@[inline] def restrictNeqMask (cm : List (List Nat)) (r x y : Nat) (fvars : List Nat)
    (code m : Nat) : Nat :=
  let mx0 := vertColMask cm r x fvars code m 0
  let mx1 := vertColMask cm r x fvars code m 1
  let mx2 := vertColMask cm r x fvars code m 2
  let mx3 := vertColMask cm r x fvars code m 3
  let my0 := vertColMask cm r y fvars code m 0
  let my1 := vertColMask cm r y fvars code m 1
  let my2 := vertColMask cm r y fvars code m 2
  let my3 := vertColMask cm r y fvars code m 3
  (mx0 &&& (my1 ||| my2 ||| my3)) |||
  (mx1 &&& (my0 ||| my2 ||| my3)) |||
  (mx2 &&& (my0 ||| my1 ||| my3)) |||
  (mx3 &&& (my0 ||| my1 ||| my2))

def restrictTriRows (cm : List (List Nat)) (r u v w : Nat) (fvars : List Nat) :
    List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (code, m) :: rest =>
      let m1 := restrictNeqMask cm r u v fvars code m
      let m2 := if m1 == 0 then 0 else restrictNeqMask cm r v w fvars code m1
      let m3 := if m2 == 0 then 0 else restrictNeqMask cm r u w fvars code m2
      if m3 == 0 then restrictTriRows cm r u v w fvars rest
      else (code, m3) :: restrictTriRows cm r u v w fvars rest

def applyTriStep (cm : List (List Nat)) (r u v w : Nat)
    (st : List Nat × List (Nat × Nat)) : List Nat × List (Nat × Nat) :=
  let st1 := expandVar r u (expandVar r v (expandVar r w st))
  (st1.1, restrictTriRows cm r u v w st1.1 st1.2)

def projectRows (pos : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c, m) :: rest => mergeRow (drop2Bits pos c) m (projectRows pos rest)

def forgetVar (h : Nat) (st : List Nat × List (Nat × Nat)) :
    List Nat × List (Nat × Nat) :=
  match indexOfNat h st.1 with
  | none => st
  | some pos => (eraseIdxNat st.1 pos, projectRows pos st.2)

def evalK3ProgAux (cm : List (List Nat)) (prop r : Nat) :
    K3Prog → List Nat × List (Nat × Nat)
  | .seedK3 u v w => applyTriStep cm r u v w ([], [(0, prop)])
  | .glueK3 p a b w => applyTriStep cm r a b w (evalK3ProgAux cm prop r p)
  | .forgetVertex p h => forgetVar h (evalK3ProgAux cm prop r p)

def lookupCode0 : List (Nat × Nat) → Nat
  | [] => 0
  | (c, m) :: rest => if c == 0 then m ||| lookupCode0 rest else lookupCode0 rest

def evalK3ProgMask (ctx : RingCtx) (p : K3Prog) : Nat :=
  let st := evalK3ProgAux ctx.cm ctx.prop ctx.r p
  if st.1.isEmpty then lookupCode0 st.2 else 0

/-! ## 7. Pure-`[propext]` Structural & `K3Prog` Coverage Checkers -/

def checkConfShape (cf : Conf) : Bool :=
  decide (0 < cf.m) && decide (cf.m < 500) &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 14) &&
  (cf.ringAdj.size == cf.m) &&
  (cf.intAdj.size == cf.m) &&
  (List.range cf.m).all (fun a => (cf.ringAdj[a]!).toList.all (fun t => decide (t < cf.r))) &&
  (List.range cf.m).all (fun a => (cf.intAdj[a]!).toList.all (fun b => decide (b < cf.m)))

def pureCheckSym (cf : Conf) : Bool :=
  (List.range cf.m).all fun a =>
    (List.range cf.m).all fun b =>
      !(cf.intAdj[a]!).toList.contains b || (cf.intAdj[b]!).toList.contains a

def pureCheckLoop (cf : Conf) : Bool :=
  (List.range cf.m).all fun a => !(cf.intAdj[a]!).toList.contains a

def pureCheckRR (cf : Conf) : Bool :=
  (List.range cf.m).all fun a => (cf.ringAdj[a]!).toList.all (fun t => decide (t < cf.r))

def pureAdmissibleXM (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let L : Nat → Nat := fun i => lbl.getD i 0
  decide (1 ≤ eqR.length + eqI.length) && decide (eqR.length + eqI.length ≤ 4) &&
  decide (lbl.length = cf.m + cf.r) &&
  eqR.all (fun p => decide (p.2 < cf.m) && (cf.ringAdj[p.2]!).toList.contains p.1) &&
  eqI.all (fun p => decide (p.2 < cf.m) && decide (p.1 < cf.m) && (cf.intAdj[p.2]!).toList.contains p.1) &&
  (List.range cf.m).all (fun a =>
    (cf.ringAdj[a]!).toList.all (fun t => decide (t < cf.r) &&
      (if eqR.contains (t, a) then L a == L (cf.m + t) else L a != L (cf.m + t))) &&
    (cf.intAdj[a]!).toList.all (fun b => decide (b < cf.m) &&
      (if eqI.contains (b, a) || eqI.contains (a, b) then L a == L b else L a != L b)))

def boundVerts : K3Prog → List Nat
  | .seedK3 _ _ _ => []
  | .glueK3 q _ _ _ => boundVerts q
  | .forgetVertex q h => h :: boundVerts q

def freeMention : K3Prog → Nat → Bool
  | .seedK3 u v w, z => (u == z) || (v == z) || (w == z)
  | .glueK3 q a b w, z => freeMention q z || (a == z) || (b == z) || (w == z)
  | .forgetVertex q h, z => (z != h) && freeMention q z

def wfProg (r : Nat) : K3Prog → Bool
  | .seedK3 _ _ _ => true
  | .glueK3 q a b w =>
      let bv := boundVerts q
      wfProg r q && !bv.contains a && !bv.contains b && !bv.contains w
  | .forgetVertex q h =>
      let bv := boundVerts q
      wfProg r q && decide (r ≤ h) && !bv.contains h

def triHasEdge (u v : Nat) (t : Nat × Nat × Nat) : Bool :=
  let (a, b, c) := t
  (a == u && b == v) || (b == u && a == v) ||
  (b == u && c == v) || (c == u && b == v) ||
  (a == u && c == v) || (c == u && a == v)

def checkDProg (cf : Conf) (p : K3Prog) : Bool :=
  let tris := trianglesOf p
  wfProg cf.r p &&
  (List.range cf.m).all fun a =>
    ((cf.ringAdj[a]!).toList.all fun t => tris.any (triHasEdge t (cf.r + a))) &&
    ((cf.intAdj[a]!).toList.all fun b => tris.any (triHasEdge (cf.r + a) (cf.r + b)))

def allForgottenGe (r : Nat) : K3Prog → Bool
  | .seedK3 _ _ _ => true
  | .glueK3 q _ _ _ => allForgottenGe r q
  | .forgetVertex q h => allForgottenGe r q && decide (r ≤ h)

def progMaxVert : K3Prog → Nat
  | .seedK3 u v w => max u (max v w)
  | .glueK3 q a b w => max (progMaxVert q) (max a (max b w))
  | .forgetVertex q h => max (progMaxVert q) h

def checkNoFreeGe (r : Nat) (p : K3Prog) : Bool :=
  let mx := progMaxVert p
  (List.range (mx + 1 - r)).all fun d => !freeMention p (r + d)

def mergeRepPair (rep : List Nat) (u v : Nat) : List Nat :=
  let ru := rep.getD u u
  let rv := rep.getD v v
  if ru == rv then rep
  else
    let lo := min ru rv
    let hi := max ru rv
    rep.map fun x => if x == hi then lo else x

def buildCRep (r m : Nat) (eqR eqI : List (Nat × Nat)) : List Nat :=
  let r0 := List.range (r + m)
  let r1 := eqR.foldl (fun acc (t, a) =>
    if t < r && a < m then mergeRepPair acc t (r + a) else acc) r0
  eqI.foldl (fun acc (b, a) =>
    if b < m && a < m then mergeRepPair acc (r + b) (r + a) else acc) r1

def buildCEdges (cf : Conf) (eqR eqI : List (Nat × Nat)) (rep : List Nat) :
    List (Nat × Nat) :=
  let ringE := (List.range cf.r).map fun t =>
    (rep.getD t 0, rep.getD ((t + 1) % cf.r) 0)
  let spokeE := (List.range cf.m).flatMap fun a =>
    ((cf.ringAdj[a]!).toList.filter fun t => !eqR.contains (t, a)).map fun t =>
      (rep.getD t 0, rep.getD (cf.r + a) 0)
  let intE := (List.range cf.m).flatMap fun a =>
    ((cf.intAdj[a]!).toList.filter fun b =>
      !eqI.contains (b, a) && !eqI.contains (a, b)).map fun b =>
      (rep.getD (cf.r + a) 0, rep.getD (cf.r + b) 0)
  ringE ++ spokeE ++ intE

def hasCEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any fun (x, y) => (x == u && y == v) || (x == v && y == u)

def findSpokeEdge (w : Nat) : List (Nat × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (a, b, c) :: rest =>
      if c == w then some (a, b) else findSpokeEdge w rest

def findEqAnchor (r z1 : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | (a, b, c) :: rest =>
      if a < r && b == z1 && c == z1 + 1 then some a else findEqAnchor r z1 rest

def checkCTri (r m : Nat) (rep : List Nat) (edges : List (Nat × Nat))
    (tris : List (Nat × Nat × Nat)) (tri : Nat × Nat × Nat) : Bool :=
  let (x, y, w) := tri
  if x < r + m && y < r + m && w < r + m then
    hasCEdge edges x y && hasCEdge edges y w && hasCEdge edges x w
  else if x < r + m && y < r + m && 1000 ≤ w && w < 2000 then
    hasCEdge edges x y && (findSpokeEdge w tris == some (x, y)) &&
    tris.all fun (a, b, c) =>
      (a != w) && (b != w) && (c != w || (a == x && b == y))
  else if 2000 ≤ x && (x - 2000) % 3 == 0 && y == x + 1 && w == x + 2 then
    (findEqAnchor r x tris).isSome
  else if x < r && 2000 ≤ y && (y - 2000) % 3 == 0 && w == y + 1 then
    match findEqAnchor r y tris with
    | some s => rep.getD x 0 == rep.getD s 0
    | none => false
  else if x < r && 2000 ≤ y && (y - 2000) % 3 == 1 && w == y + 1 then
    match findEqAnchor r (y - 1) tris with
    | some s => rep.getD x 0 == rep.getD s 0
    | none => false
  else false

def checkCProg (cf : Conf) (eqR eqI : List (Nat × Nat)) (p : K3Prog) : Bool :=
  let rep := buildCRep cf.r cf.m eqR eqI
  let edges := buildCEdges cf eqR eqI rep
  let tris := trianglesOf p
  allForgottenGe cf.r p &&
  checkNoFreeGe cf.r p &&
  tris.all (checkCTri cf.r cf.m rep edges tris)

/-! ## 8. In-Kernel Deterministic Min-Fill `K3Prog` Ear-Peeler -/

@[inline] def packE (u v : Nat) : Nat :=
  Nat.add (Nat.shiftLeft u 12) v

@[inline] def packEOrd (u v : Nat) : Nat :=
  match Nat.ble u v with
  | true => packE u v
  | false => packE v u

@[inline] def edgeU (e : Nat) : Nat := Nat.shiftRight e 12
@[inline] def edgeV (e : Nat) : Nat := Nat.land e 4095

@[inline] def packT (a b c : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 12) b) 12) c

@[inline] def triA (t : Nat) : Nat := Nat.shiftRight t 24
@[inline] def triB (t : Nat) : Nat := Nat.land (Nat.shiftRight t 12) 4095
@[inline] def triC (t : Nat) : Nat := Nat.land t 4095
@[inline] def triAB (t : Nat) : Nat := Nat.shiftRight t 12
@[inline] def triBC (t : Nat) : Nat := Nat.land t 16777215
@[inline] def triAC (t : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.shiftRight t 24) 12) (Nat.land t 4095)

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match Nat.beq x y with
      | true => y :: ys
      | false =>
          match Nat.ble x y with
          | true => x :: y :: ys
          | false => y :: insertSortedNat x ys

def memSortedNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
      match Nat.beq x y with
      | true => true
      | false =>
          match Nat.ble x y with
          | true => false
          | false => memSortedNat x ys

def removeSortedNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys =>
      match Nat.beq x y with
      | true => ys
      | false =>
          match Nat.ble x y with
          | true => y :: ys
          | false => y :: removeSortedNat x ys

def unionSortedNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => unionSortedNat xs (insertSortedNat x ys)

def interSortedNat (ys : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
      match memSortedNat x ys with
      | true => x :: interSortedNat ys xs
      | false => interSortedNat ys xs

def revAppendNat : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAppendNat xs (x :: acc)

def buildFwdAdjLoop (curU : Nat) (curVsRev : List Nat) :
    List Nat → List (Nat × List Nat)
  | [] => [(curU, revAppendNat curVsRev [])]
  | e :: rest =>
      let u := edgeU e
      let v := edgeV e
      match Nat.beq u curU with
      | true => buildFwdAdjLoop curU (v :: curVsRev) rest
      | false => (curU, revAppendNat curVsRev []) :: buildFwdAdjLoop u [v] rest

def buildFwdAdj : List Nat → List (Nat × List Nat)
  | [] => []
  | e :: rest => buildFwdAdjLoop (edgeU e) [edgeV e] rest

def lookupAdj (u : Nat) : List (Nat × List Nat) → List Nat
  | [] => []
  | (k, vs) :: rest =>
      match Nat.beq u k with
      | true => vs
      | false =>
          match Nat.ble u k with
          | true => []
          | false => lookupAdj u rest

def appendTrisForEdge (u v : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => appendTrisForEdge u v ws (packT u v w :: acc)

def buildTrisLoop (fwd : List (Nat × List Nat)) : List Nat → List Nat → List Nat
  | [], acc => revAppendNat acc []
  | e :: rest, acc =>
      let u := edgeU e
      let v := edgeV e
      let nu := lookupAdj u fwd
      let nv := lookupAdj v fwd
      let common := interSortedNat nu nv
      buildTrisLoop fwd rest (appendTrisForEdge u v common acc)

def scoreTriUncov (uncov : List Nat) (t : Nat) : Nat :=
  let s1 := match memSortedNat (triAB t) uncov with | true => 1 | false => 0
  let s2 := match memSortedNat (triBC t) uncov with | true => 1 | false => 0
  let s3 := match memSortedNat (triAC t) uncov with | true => 1 | false => 0
  Nat.add (Nat.add s1 s2) s3

def bestTriForEdge (e : Nat) (uncov : List Nat) :
    List Nat → Nat → Nat → Nat × Nat
  | [], bestScore, bestTri => (bestScore, bestTri)
  | t :: rest, bestScore, bestTri =>
      let hasE :=
        match Nat.beq e (triAB t) with
        | true => true
        | false =>
            match Nat.beq e (triBC t) with
            | true => true
            | false => Nat.beq e (triAC t)
      match hasE with
      | false => bestTriForEdge e uncov rest bestScore bestTri
      | true =>
          let sc := scoreTriUncov uncov t
          match Nat.ble sc bestScore with
          | true => bestTriForEdge e uncov rest bestScore bestTri
          | false =>
              match Nat.beq sc 3 with
              | true => (3, t)
              | false => bestTriForEdge e uncov rest sc t

def coverReqEdges (tris : List Nat) :
    List Nat → List Nat → List Nat → List Nat → Nat → List Nat × List Nat
  | [], _, selRev, ivsRev, _ => (selRev, ivsRev)
  | e :: rest, uncov, selRev, ivsRev, spokeK =>
      match memSortedNat e uncov with
      | false => coverReqEdges tris rest uncov selRev ivsRev spokeK
      | true =>
          let (bestScore, bestTri) := bestTriForEdge e uncov tris 0 0
          match Nat.beq bestScore 0 with
          | false =>
              let uncov1 := removeSortedNat (triAB bestTri) uncov
              let uncov2 := removeSortedNat (triBC bestTri) uncov1
              let uncov3 := removeSortedNat (triAC bestTri) uncov2
              coverReqEdges tris rest uncov3 (bestTri :: selRev) ivsRev spokeK
          | true =>
              let z := Nat.add 1000 spokeK
              let t := packT (edgeU e) (edgeV e) z
              let uncov1 := removeSortedNat e uncov
              coverReqEdges tris rest uncov1 (t :: selRev) (z :: ivsRev) (Nat.add spokeK 1)

def addEqGadgets : List Nat → Nat → List Nat → List Nat → List Nat × List Nat
  | [], _, selRev, ivsRev => (revAppendNat selRev [], revAppendNat ivsRev [])
  | st :: rest, eqK, selRev, ivsRev =>
      let s := edgeU st
      let t := edgeV st
      let z1 := Nat.add 2000 (Nat.mul 3 eqK)
      let z2 := Nat.add z1 1
      let z3 := Nat.add z1 2
      let selRev' :=
        packT t z2 z3 :: packT t z1 z2 :: packT s z2 z3 :: packT s z1 z2 :: packT z1 z2 z3 :: selRev
      let ivsRev' := z3 :: z2 :: z1 :: ivsRev
      addEqGadgets rest (Nat.add eqK 1) selRev' ivsRev'

def addIgDirected (x y : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (k, adj) :: rest =>
      match Nat.beq x k with
      | true => (k, insertSortedNat y adj) :: rest
      | false =>
          match Nat.ble x k with
          | true => (k, adj) :: rest
          | false => (k, adj) :: addIgDirected x y rest

def addIgTri (r : Nat) (t : Nat) (ig : List (Nat × List Nat)) : List (Nat × List Nat) :=
  let a := triA t
  let b := triB t
  let c := triC t
  let aInt := Nat.ble r a
  let bInt := Nat.ble r b
  let cInt := Nat.ble r c
  let ig1 := match aInt, bInt with
    | true, true =>
        match Nat.beq a b with
        | true => ig
        | false => addIgDirected b a (addIgDirected a b ig)
    | _, _ => ig
  let ig2 := match bInt, cInt with
    | true, true =>
        match Nat.beq b c with
        | true => ig1
        | false => addIgDirected c b (addIgDirected b c ig1)
    | _, _ => ig1
  match aInt, cInt with
  | true, true =>
      match Nat.beq a c with
      | true => ig2
      | false => addIgDirected c a (addIgDirected a c ig2)
  | _, _ => ig2

def buildIg (r : Nat) : List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], ig => ig
  | t :: rest, ig => buildIg r rest (addIgTri r t ig)

def countMissingFrom (adjX : List Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | y :: ys, acc =>
      match memSortedNat y adjX with
      | true => countMissingFrom adjX ys acc
      | false => countMissingFrom adjX ys (Nat.add acc 1)

def fillOfNb (g : List (Nat × List Nat)) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc =>
      let adjX := lookupAdj x g
      fillOfNb g xs (countMissingFrom adjX xs acc)

def pickMinFillLoop (g : List (Nat × List Nat)) :
    List (Nat × List Nat) → Nat → Nat → List Nat → Nat × List Nat
  | [], _, bestV, bestNb => (bestV, bestNb)
  | (v, nb) :: rest, bestKey, bestV, bestNb =>
      let deg := nb.length
      let fill := match Nat.ble deg 1 with
        | true => 0
        | false => fillOfNb g nb 0
      let key := packT fill deg v
      match Nat.ble bestKey key with
      | true => pickMinFillLoop g rest bestKey bestV bestNb
      | false => pickMinFillLoop g rest key v nb

def eliminateVert (v : Nat) (nb : List Nat) :
    List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (x, adjX) :: rest =>
      match Nat.beq x v with
      | true => eliminateVert v nb rest
      | false =>
          match memSortedNat x nb with
          | false => (x, adjX) :: eliminateVert v nb rest
          | true =>
              let adj1 := removeSortedNat v adjX
              let adj2 := unionSortedNat (removeSortedNat x nb) adj1
              (x, adj2) :: eliminateVert v nb rest

def buildElimOrderAux : Nat → List (Nat × List Nat) → List Nat → List Nat
  | 0, _, acc => revAppendNat acc []
  | fuel + 1, g, acc =>
      match g with
      | [] => revAppendNat acc []
      | (v0, nb0) :: rest =>
          let deg0 := nb0.length
          let fill0 := match Nat.ble deg0 1 with | true => 0 | false => fillOfNb g nb0 0
          let (v, nb) := pickMinFillLoop g rest (packT fill0 deg0 v0) v0 nb0
          let g' := eliminateVert v nb g
          buildElimOrderAux fuel g' (v :: acc)

def emitTriOpt (prog : Option K3Prog) (t : Nat) : Option K3Prog :=
  let a := triA t
  let b := triB t
  let c := triC t
  match prog with
  | none => some (.seedK3 a b c)
  | some p => some (.glueK3 p a b c)

def splitAllRing (r : Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | [], ringRev, remRev => (revAppendNat ringRev [], revAppendNat remRev [])
  | t :: rest, ringRev, remRev =>
      let allRing :=
        match Nat.ble r (triA t) with
        | true => false
        | false =>
            match Nat.ble r (triB t) with
            | true => false
            | false =>
                match Nat.ble r (triC t) with
                | true => false
                | false => true
      match allRing with
      | true => splitAllRing r rest (t :: ringRev) remRev
      | false => splitAllRing r rest ringRev (t :: remRev)

def emitRingTris : List Nat → Option K3Prog → Option K3Prog
  | [], prog => prog
  | t :: rest, prog => emitRingTris rest (emitTriOpt prog t)

def triHasVert (v t : Nat) : Bool :=
  match Nat.beq v (triA t) with
  | true => true
  | false =>
      match Nat.beq v (triB t) with
      | true => true
      | false => Nat.beq v (triC t)

def newActiveCount (r : Nat) (active : List Nat) (t : Nat) : Nat :=
  let a := triA t
  let b := triB t
  let c := triC t
  let c1 := match Nat.ble r a with
    | false => 0
    | true => match memSortedNat a active with | true => 0 | false => 1
  let c2 := match Nat.ble r b with
    | false => 0
    | true => match memSortedNat b active with | true => 0 | false => 1
  let c3 := match Nat.ble r c with
    | false => 0
    | true => match memSortedNat c active with | true => 0 | false => 1
  Nat.add (Nat.add c1 c2) c3

def splitIncAndBucket (r v : Nat) (active : List Nat) :
    List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
    List Nat × List Nat
  | [], b0Rev, b1Rev, b2Rev, b3Rev, restRev =>
      let inc :=
        revAppendNat b0Rev (revAppendNat b1Rev (revAppendNat b2Rev (revAppendNat b3Rev [])))
      (inc, revAppendNat restRev [])
  | t :: ts, b0Rev, b1Rev, b2Rev, b3Rev, restRev =>
      match triHasVert v t with
      | false => splitIncAndBucket r v active ts b0Rev b1Rev b2Rev b3Rev (t :: restRev)
      | true =>
          match newActiveCount r active t with
          | 0 => splitIncAndBucket r v active ts (t :: b0Rev) b1Rev b2Rev b3Rev restRev
          | 1 => splitIncAndBucket r v active ts b0Rev (t :: b1Rev) b2Rev b3Rev restRev
          | 2 => splitIncAndBucket r v active ts b0Rev b1Rev (t :: b2Rev) b3Rev restRev
          | _ => splitIncAndBucket r v active ts b0Rev b1Rev b2Rev (t :: b3Rev) restRev

def addTriActive (r : Nat) (t : Nat) (active : List Nat) : List Nat :=
  let a := triA t
  let b := triB t
  let c := triC t
  let act1 := match Nat.ble r a with | true => insertSortedNat a active | false => active
  let act2 := match Nat.ble r b with | true => insertSortedNat b act1 | false => act1
  match Nat.ble r c with | true => insertSortedNat c act2 | false => act2

def emitIncTris (r : Nat) : List Nat → Option K3Prog → List Nat → Option K3Prog × List Nat
  | [], prog, active => (prog, active)
  | t :: ts, prog, active =>
      emitIncTris r ts (emitTriOpt prog t) (addTriActive r t active)

def scheduleElim (r : Nat) :
    List Nat → List Nat → List Nat → Option K3Prog → Option K3Prog
  | [], _, _, prog => prog
  | v :: vs, unsched, active, prog =>
      let (inc, unsched') := splitIncAndBucket r v active unsched [] [] [] [] []
      let (prog1, active1) := emitIncTris r inc prog active
      match memSortedNat v active1 with
      | true =>
          let prog2 := match prog1 with
            | none => none
            | some p => some (.forgetVertex p v)
          scheduleElim r vs unsched' (removeSortedNat v active1) prog2
      | false =>
          scheduleElim r vs unsched' active1 prog1

def synthMinFillOps (r : Nat) (intVerts reqEdges optRingEdges eqRingPairs : List Nat) : K3Prog :=
  let availEdges := unionSortedNat optRingEdges reqEdges
  let fwd := buildFwdAdj availEdges
  let tris := buildTrisLoop fwd availEdges []
  let (selRev1, ivsRev1) := coverReqEdges tris reqEdges reqEdges [] (revAppendNat intVerts []) 0
  let (selTris, allIntVerts) := addEqGadgets eqRingPairs 0 selRev1 ivsRev1
  let ig0 := allIntVerts.map (fun v => (v, []))
  let ig := buildIg r selTris ig0
  let elimOrder := buildElimOrderAux ig.length ig []
  let (ringTris, remTris) := splitAllRing r selTris [] []
  let prog0 := emitRingTris ringTris none
  match scheduleElim r elimOrder remTris [] prog0 with
  | some p => p
  | none => .seedK3 0 0 0

def rangeFromAux (start : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => rangeFromAux start n (Nat.add start n :: acc)

def rangeFrom (start count : Nat) : List Nat :=
  rangeFromAux start count []

def buildOptRingEdgesDAux (r : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
      let t := n
      let t2 := match Nat.beq (Nat.add t 1) r with | true => 0 | false => Nat.add t 1
      let acc' := match Nat.beq t t2 with
        | true => acc
        | false => insertSortedNat (packEOrd t t2) acc
      buildOptRingEdgesDAux r n acc'

def addRingEdgesRow (ra : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | t :: ts, acc => addRingEdgesRow ra ts (insertSortedNat (packEOrd t ra) acc)

def addRingEdgesAll (r : Nat) : Nat → List (Array Nat) → List Nat → List Nat
  | _, [], acc => acc
  | a, row :: rows, acc =>
      addRingEdgesAll r (Nat.add a 1) rows (addRingEdgesRow (Nat.add r a) row.toList acc)

def addIntEdgesRow (r a ra : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
      match Nat.ble b a with
      | true => addIntEdgesRow r a ra bs acc
      | false => addIntEdgesRow r a ra bs (insertSortedNat (packE ra (Nat.add r b)) acc)

def addIntEdgesAll (r : Nat) : Nat → List (Array Nat) → List Nat → List Nat
  | _, [], acc => acc
  | a, row :: rows, acc =>
      addIntEdgesAll r (Nat.add a 1) rows (addIntEdgesRow r a (Nat.add r a) row.toList acc)

def synthDProg (cf : Conf) : K3Prog :=
  let r := cf.r
  let req1 := addRingEdgesAll r 0 cf.ringAdj.toList []
  let reqE := addIntEdgesAll r 0 cf.intAdj.toList req1
  let optRE := buildOptRingEdgesDAux r r []
  let intVerts := rangeFrom r cf.m
  synthMinFillOps r intVerts reqE optRE []

def hasNatPair (x y : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest =>
      match Nat.beq x a with
      | true => match Nat.beq y b with | true => true | false => hasNatPair x y rest
      | false => hasNatPair x y rest

def hasNatPairSym (x y : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest =>
      let m1 := match Nat.beq x a with | true => Nat.beq y b | false => false
      match m1 with
      | true => true
      | false =>
          let m2 := match Nat.beq x b with | true => Nat.beq y a | false => false
          match m2 with
          | true => true
          | false => hasNatPairSym x y rest

def listGetNat (idx : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
      match idx with
      | 0 => x
      | k + 1 => listGetNat k xs

def buildEqRingPairsAux (rep : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
      let rt := listGetNat n rep
      let acc' := match Nat.beq rt n with
        | true => acc
        | false => packE rt n :: acc
      buildEqRingPairsAux rep n acc'

def buildIntRepsAux (r : Nat) (rep : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
      let ra := listGetNat (Nat.add r n) rep
      let acc' := match Nat.ble r ra with
        | true => insertSortedNat ra acc
        | false => acc
      buildIntRepsAux r rep n acc'

def addCRingEdgesRow (rep : List Nat) (eqR : List (Nat × Nat)) (a ra : Nat) :
    List Nat → List Nat → List Nat
  | [], acc => acc
  | t :: ts, acc =>
      match hasNatPair t a eqR with
      | true => addCRingEdgesRow rep eqR a ra ts acc
      | false =>
          let rt := listGetNat t rep
          addCRingEdgesRow rep eqR a ra ts (insertSortedNat (packEOrd rt ra) acc)

def addCRingEdgesAll (r : Nat) (rep : List Nat) (eqR : List (Nat × Nat)) :
    Nat → List (Array Nat) → List Nat → List Nat
  | _, [], acc => acc
  | a, row :: rows, acc =>
      let ra := listGetNat (Nat.add r a) rep
      addCRingEdgesAll r rep eqR (Nat.add a 1) rows
        (addCRingEdgesRow rep eqR a ra row.toList acc)

def addCIntEdgesRow (r : Nat) (rep : List Nat) (eqI : List (Nat × Nat)) (a ra : Nat) :
    List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
      match Nat.ble b a with
      | true => addCIntEdgesRow r rep eqI a ra bs acc
      | false =>
          match hasNatPairSym a b eqI with
          | true => addCIntEdgesRow r rep eqI a ra bs acc
          | false =>
              let rb := listGetNat (Nat.add r b) rep
              addCIntEdgesRow r rep eqI a ra bs (insertSortedNat (packEOrd ra rb) acc)

def addCIntEdgesAll (r : Nat) (rep : List Nat) (eqI : List (Nat × Nat)) :
    Nat → List (Array Nat) → List Nat → List Nat
  | _, [], acc => acc
  | a, row :: rows, acc =>
      let ra := listGetNat (Nat.add r a) rep
      addCIntEdgesAll r rep eqI (Nat.add a 1) rows
        (addCIntEdgesRow r rep eqI a ra row.toList acc)

def buildOptRingEdgesCAux (r : Nat) (rep : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
      let t := n
      let t2 := match Nat.beq (Nat.add t 1) r with | true => 0 | false => Nat.add t 1
      let r1 := listGetNat t rep
      let r2 := listGetNat t2 rep
      let acc' := match Nat.beq r1 r2 with
        | true => acc
        | false => insertSortedNat (packEOrd r1 r2) acc
      buildOptRingEdgesCAux r rep n acc'

def synthCProg (cf : Conf) (eqR eqI : List (Nat × Nat)) : K3Prog :=
  let r := cf.r
  let rep := buildCRep r cf.m eqR eqI
  let eqRingPairs := buildEqRingPairsAux rep r []
  let intReps := buildIntRepsAux r rep cf.m []
  let req1 := addCRingEdgesAll r rep eqR 0 cf.ringAdj.toList []
  let reqE := addCIntEdgesAll r rep eqI 0 cf.intAdj.toList req1
  let optRE := buildOptRingEdgesCAux r rep r []
  synthMinFillOps r intReps reqE optRE eqRingPairs

/-! ## 9. Unified Top-Level Certificate Checkers (`D` and `C`) -/

def checkPureDCert (cf : Conf) : Bool :=
  let dprog := synthDProg cf
  if checkConfShape cf && pureCheckSym cf && pureCheckLoop cf && checkDProg cf dprog then
    let fctx := buildFastCtx cf.r
    let ctx := fctx.base
    let initG0 := evalK3ProgMask ctx dprog
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    runKempeLoopFast fctx ctx.prop 200 initB
  else false

def checkPureCCert (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let dprog := synthDProg cf
  let cprog := synthCProg cf eqR eqI
  if checkConfShape cf && pureCheckSym cf && pureCheckLoop cf && pureCheckRR cf &&
     pureAdmissibleXM cf eqR eqI lbl &&
     checkDProg cf dprog && checkCProg cf eqR eqI cprog then
    let fctx := buildFastCtx cf.r
    let ctx := fctx.base
    let initG0 := evalK3ProgMask ctx dprog
    let target := evalK3ProgMask ctx cprog
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    runKempeLoopFast fctx target 200 initB
  else false

end PureTangleKempe
