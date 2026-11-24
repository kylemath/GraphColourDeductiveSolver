import FastTangleExec

/-!
# PureTangleKempe: Zero-Snapshot Pure-Kernel Bit-Parallel Kempe & Tangle Certificate Engine

Implements a purely structural-recursive (`[propext]`-only under `decide +kernel`)
GMP `Nat` Pascal-Comb + `StrideOp` + `PeriodicPack` + `ButterflyXor` Kempe evaluator,
static `TrieNode2` -> `TrieNode3` matching tries (`p = 1..7`), and all 5 configuration
evaluators (`LinearD`, `BowtieD`, `TraceD` over `wheelDict4Exec`, `LinearCF`, `LinearCM`)
parameterized over `SingleRuleK3.K3Prog.seedK3`-synthesized dictionaries with zero checkpoint
snapshots and zero hexadecimal literals.
-/

namespace PureTangleKempe

open FastTangleExec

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

inductive TrieNode where
  | node (gen : Nat) (isLeaf : Bool) (children : List TrieNode)
  deriving Inhabited

def insertTrieChild (insertNext : List Nat → List TrieNode → List TrieNode)
    (g : Nat) (gs : List Nat) : List TrieNode → List TrieNode
  | [] =>
      match gs with
      | [] => [TrieNode.node g true []]
      | _ => [TrieNode.node g false (insertNext gs [])]
  | TrieNode.node g0 leaf sub :: rest =>
      if g == g0 then
        match gs with
        | [] => TrieNode.node g0 true sub :: rest
        | _ => TrieNode.node g0 leaf (insertNext gs sub) :: rest
      else if g < g0 then
        let newNode := match gs with
          | [] => TrieNode.node g true []
          | _ => TrieNode.node g false (insertNext gs [])
        newNode :: TrieNode.node g0 leaf sub :: rest
      else
        TrieNode.node g0 leaf sub :: insertTrieChild insertNext g gs rest

def insertTrieSeqAux : Nat → List Nat → List TrieNode → List TrieNode
  | 0, _, nodes => nodes
  | _, [], nodes => nodes
  | fuel + 1, g :: gs, nodes => insertTrieChild (insertTrieSeqAux fuel) g gs nodes

def insertTrieSeq (gs : List Nat) (nodes : List TrieNode) : List TrieNode :=
  insertTrieSeqAux (gs.length + 1) gs nodes

def buildMatchTrie (p : Nat) (isIn0 : Bool) : List TrieNode :=
  let n := 2 * p
  let ms := ncm (n + 1) (List.range n)
  ms.foldl (fun trie M =>
    let sigs := arcSigs n M
    let faces := uniqSigs sigs []
    let lab := sigs.map fun s => indexOfSig faces s 0
    let gens := (List.range p).map fun b1 =>
      let b := b1 + 1
      (List.range n).foldl (fun acc j =>
        let prev := if j == 0 then n - 1 else j - 1
        let lPrev := lab.getD prev 0
        let lCur := lab.getD j 0
        if (lPrev == b) != (lCur == b) then
          if isIn0 then
            if j >= 1 then acc ||| (1 <<< (j - 1)) else acc
          else
            if j < n - 1 then acc ||| (1 <<< j) else acc
        else acc) 0
    let basis := gens.foldl (fun acc g => rrefInsert g acc) []
    let seq := sortNatsByLsb basis
    insertTrieSeq seq trie) []

/-! ## 3. Static `TrieNode2` Literals (`p = 1..7`, `in`/`ex`) -/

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

mutual
def trieNodeToTrie2 : TrieNode → TrieNode2
  | .node g isLeaf children =>
      .node (natToBits g) isLeaf (trieListToTrie2 children)

def trieListToTrie2 : List TrieNode → List TrieNode2
  | [] => []
  | n :: ns => trieNodeToTrie2 n :: trieListToTrie2 ns
end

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

def combSwap321Loop : SwapSteps → Nat → Nat
  | .nil, x => x
  | .cons w c0 c1 _ rest, x =>
      let x' := ((x &&& c0) <<< (2 * w)) ||| (x &&& c1) ||| ((x >>> (2 * w)) &&& c0)
      combSwap321Loop rest x'

@[inline] def combSwap321 (steps : SwapSteps) (X : Nat) : Nat :=
  if X == 0 then 0 else combSwap321Loop steps X

def combSwapLoop (p1 p2 p3 : Nat) : SwapSteps → Nat → Nat
  | .nil, x => x
  | .cons w c0 _ _ rest, x =>
      let s1 := x &&& c0
      let s2 := (x >>> w) &&& c0
      let s3 := (x >>> (2 * w)) &&& c0
      let x' := (s1 <<< ((p1 - 1) * w)) ||| (s2 <<< ((p2 - 1) * w)) ||| (s3 <<< ((p3 - 1) * w))
      combSwapLoop p1 p2 p3 rest x'

@[inline] def combSwap (p1 p2 p3 : Nat) (steps : SwapSteps) (X : Nat) : Nat :=
  if X == 0 then 0 else combSwapLoop p1 p2 p3 steps X

def kempeStep (ctx : RingCtx) (B : Nat) : Nat :=
  let s1 := oneTheta ctx B
  let s2 := combSwap213 ctx.swapSteps s1
  let s3 := combSwap321 ctx.swapSteps s1
  B &&& s1 &&& s2 &&& s3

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

def checkS3Invariant (ctx : RingCtx) (X : Nat) : Bool :=
  (combSwap213 ctx.swapSteps X == X) && (combSwap321 ctx.swapSteps X == X)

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
  let s3 := combSwap321 fctx.base.swapSteps s1
  B &&& s1 &&& s2 &&& s3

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

/-! ## 6. All 5 Bit-Parallel Configuration & Word Evaluators + Bounds Checks -/

def setNth {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | n + 1, v, x :: xs => x :: setNth n v xs

def containsPair (ps : List (Nat × Nat)) (a b : Nat) : Bool :=
  ps.any fun (x, y) => x == a && y == b

def symContainsPair (ps : List (Nat × Nat)) (a b : Nat) : Bool :=
  ps.any fun (x, y) => (x == a && y == b) || (x == b && y == a)

def capForbid (cm : List (List Nat)) (prop : Nat) (ringMap : List Nat)
    (eqR : List (Nat × Nat)) (ringAdj : List (List Nat)) : List (List Nat) :=
  ringAdj.zipIdx.map fun (adj, a) =>
    [0, 1, 2, 3].map fun c =>
      adj.foldl (fun acc t =>
        let gt := ringMap.getD t 0
        let mask := (cm.getD gt []).getD c 0
        if containsPair eqR t a then acc &&& mask else acc &&& (prop ^^^ mask)) prop

def capDfs (poleU poleV : Nat) (intAdj : List (List Nat)) (eqI : List (Nat × Nat))
    (forbid : List (List Nat)) : Nat → List Nat → Nat → List Nat → List Nat
  | _, _, 0, res => res
  | 0, cols, cur, res =>
      let idx := (cols.getD poleU 0) * 4 + (cols.getD poleV 0)
      setNth idx (res.getD idx 0 ||| cur) res
  | rem + 1, cols, cur, res =>
      let a := cols.length
      let adj := intAdj.getD a []
      let forbA := forbid.getD a []
      [0, 1, 2, 3].foldl (fun rAcc c =>
        let okInt := adj.all fun b =>
          b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
        if okInt then
          capDfs poleU poleV intAdj eqI forbid rem (cols ++ [c]) (cur &&& forbA.getD c 0) rAcc
        else rAcc) res

def capMaskVec (ctx : RingCtx) (C : CapAtomSpec) (tau : Bool) (ringMap : List Nat)
    (eqR eqI : List (Nat × Nat)) : List Nat :=
  let Co := C.orient tau
  let forbid := capForbid ctx.cm ctx.prop ringMap eqR (Co.ringAdj.toList.map Array.toList)
  let intAdjL := Co.intAdj.toList.map Array.toList
  capDfs Co.poleU Co.poleV intAdjL eqI forbid Co.mLocal [] ctx.prop (List.replicate 16 0)

def bimodForbid (cm : List (List Nat)) (prop : Nat) (topMap botMap : List Nat)
    (eqT eqB : List (Nat × Nat)) (topAdj botAdj : List (List Nat)) : List (List Nat) :=
  (topAdj.zip botAdj).zipIdx.map fun ((tAdj, bAdj), a) =>
    [0, 1, 2, 3].map fun c =>
      let a1 := tAdj.foldl (fun acc t =>
        let gt := topMap.getD t 0
        let mask := (cm.getD gt []).getD c 0
        if containsPair eqT t a then acc &&& mask else acc &&& (prop ^^^ mask)) prop
      bAdj.foldl (fun acc t =>
        let gt := botMap.getD t 0
        let mask := (cm.getD gt []).getD c 0
        if containsPair eqB t a then acc &&& mask else acc &&& (prop ^^^ mask)) a1

def bimodDfs (lu1 lv1 lu2 lv2 cu1 cv1 : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) :
    Nat → List Nat → Nat → List Nat → List Nat
  | _, _, 0, res => res
  | 0, cols, cur, res =>
      let idx := (cols.getD lu2 0) * 4 + (cols.getD lv2 0)
      setNth idx (res.getD idx 0 ||| cur) res
  | rem + 1, cols, cur, res =>
      let a := cols.length
      let adj := intAdj.getD a []
      let forbA := forbid.getD a []
      let cands :=
        if a == lu1 && a == lv1 then if cu1 == cv1 then [cu1] else []
        else if a == lu1 then [cu1]
        else if a == lv1 then [cv1]
        else [0, 1, 2, 3]
      cands.foldl (fun rAcc c =>
        let okInt := adj.all fun b =>
          b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
        if okInt then
          bimodDfs lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid rem (cols ++ [c]) (cur &&& forbA.getD c 0) rAcc
        else rAcc) res

def bimodStepVec (ctx : RingCtx) (M : BimodAtomSpec) (tau : Bool)
    (topMap botMap : List Nat) (inMask : List Nat)
    (eqT eqB eqI : List (Nat × Nat)) : List Nat :=
  let Mo := M.orient tau
  let forbid := bimodForbid ctx.cm ctx.prop topMap botMap eqT eqB
    (Mo.topAdj.toList.map Array.toList) (Mo.botAdj.toList.map Array.toList)
  let intAdjL := Mo.intAdj.toList.map Array.toList
  inMask.zipIdx.foldl (fun outAcc (cur1, idx1) =>
    if cur1 == 0 then outAcc
    else
      let cu1 := idx1 / 4
      let cv1 := idx1 % 4
      bimodDfs Mo.lu1 Mo.lv1 Mo.lu2 Mo.lv2 cu1 cv1 intAdjL eqI forbid Mo.mLocal [] cur1 outAcc)
    (List.replicate 16 0)

def foldGluingMids (ctx : RingCtx) (dict : PrimeDict) :
    List (Nat × Bool) → List (Array Nat) → List (Array Nat) → List Nat → List Nat
  | (mIdx, mTau) :: ms, topMap :: tms, botMap :: bms, mask =>
      let M := dict.bimods.getD mIdx default
      let mask' := bimodStepVec ctx M mTau topMap.toList botMap.toList mask [] [] []
      foldGluingMids ctx dict ms tms bms mask'
  | _, _, _, mask => mask

def foldMarkedMids (ctx : RingCtx) (dict : PrimeDict) :
    List (Nat × Bool) → List (Array Nat) → List (Array Nat) →
    List (List (Nat × Nat)) → List (List (Nat × Nat)) → List (List (Nat × Nat)) →
    List Nat → List Nat
  | (mIdx, mTau) :: ms, topMap :: tms, botMap :: bms, eqT :: eqTs, eqB :: eqBs, eqI :: eqIs, mask =>
      let M := dict.bimods.getD mIdx default
      let mask' := bimodStepVec ctx M mTau topMap.toList botMap.toList mask eqT eqB eqI
      foldMarkedMids ctx dict ms tms bms eqTs eqBs eqIs mask'
  | _, _, _, _, _, _, mask => mask

def evalGluingWordMask (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) : Nat :=
  let CL := dict.capsL.getD W.lIdx default
  let initM := capMaskVec ctx CL W.lTau W.emb.lRingMap.toList [] []
  let finalM := foldGluingMids ctx dict W.mids.toList W.emb.mTopMaps.toList W.emb.mBotMaps.toList initM
  let CR := dict.capsR.getD W.rIdx default
  let rM := capMaskVec ctx CR W.rTau W.emb.rRingMap.toList [] []
  (finalM.zip rM).foldl (fun acc (a, b) => acc ||| (a &&& b)) 0

def evalMarkedWordMask (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) : Nat :=
  let CL := dict.capsL.getD W.lIdx default
  let initM := capMaskVec ctx CL W.lTau W.emb.lRingMap.toList ms.lEqR ms.lEqI
  let finalM := foldMarkedMids ctx dict W.mids.toList W.emb.mTopMaps.toList W.emb.mBotMaps.toList
    ms.mEqT.toList ms.mEqB.toList ms.mEqI.toList initM
  let CR := dict.capsR.getD W.rIdx default
  let rM := capMaskVec ctx CR W.rTau W.emb.rRingMap.toList ms.rEqR ms.rEqI
  (finalM.zip rM).foldl (fun acc (a, b) => acc ||| (a &&& b)) 0

def capPinchDfs (intAdj : List (List Nat)) (forbid : List (List Nat)) :
    Nat → List Nat → Nat → List Nat → List Nat
  | _, _, 0, res => res
  | 0, cols, cur, res =>
      let idx := cols.getD 2 0
      setNth idx (res.getD idx 0 ||| cur) res
  | rem + 1, cols, cur, res =>
      let a := cols.length
      let adj := intAdj.getD a []
      let forbA := forbid.getD a []
      [0, 1, 2, 3].foldl (fun rAcc c =>
        let okInt := adj.all fun b => b >= a || cols.getD b 4 != c
        if okInt then
          capPinchDfs intAdj forbid rem (cols ++ [c]) (cur &&& forbA.getD c 0) rAcc
        else rAcc) res

def capPinchVec (ctx : RingCtx) (C : CapAtomSpec) (tau : Bool) (ringMap : List Nat) : List Nat :=
  let Co := C.orient tau
  let forbid := capForbid ctx.cm ctx.prop ringMap [] (Co.ringAdj.toList.map Array.toList)
  let intAdjL := Co.intAdj.toList.map Array.toList
  capPinchDfs intAdjL forbid Co.mLocal [] ctx.prop (List.replicate 4 0)

def evalBowtieWordMask (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec) : Nat :=
  let C1 := dict.capsR.getD B.rIdx1 default
  let C2 := dict.capsR.getD B.rIdx2 default
  let p1 := capPinchVec ctx C1 B.tau1 B.rRingMap1.toList
  let p2 := capPinchVec ctx C2 B.tau2 B.rRingMap2.toList
  (p1.zip p2).foldl (fun acc (a, b) => acc ||| (a &&& b)) 0

def wheelBimodExec_0 : BimodAtomSpec :=
  { idName := "W_piv0", nTop := 0, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 2, lv2 := 1,
    topAdj := #[#[], #[], #[]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(0, #[0, 8704, 16448, 2176, 4352, 0, 16388, 2056, 4112, 8194, 0, 136, 272, 514, 68, 0])] }

def wheelBimodExec_1 : BimodAtomSpec :=
  { idName := "W_fan1", nTop := 1, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(0, #[0, 12, 10, 6, 192, 0, 128, 64, 2560, 2048, 0, 512, 24576, 16384, 8192, 0])] }

def wheelBimodExec_2 : BimodAtomSpec :=
  { idName := "W_fan2", nTop := 2, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0, 1]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(4, #[0, 12, 8, 4, 192, 0, 128, 64, 2048, 2048, 0, 0, 16384, 16384, 0, 0])] }

def wheelBimodExec_3 : BimodAtomSpec :=
  { idName := "W_fan3", nTop := 3, nBot := 0, mLocal := 3,
    lu1 := 0, lv1 := 1, lu2 := 0, lv2 := 2,
    topAdj := #[#[], #[], #[0, 1, 2]],
    botAdj := #[#[], #[], #[]],
    intAdj := #[#[1, 2], #[0, 2], #[0, 1]],
    canonTable := #[(4, #[0, 12, 8, 4, 192, 0, 128, 64, 2048, 2048, 0, 0, 16384, 16384, 0, 0]),
                    (36, #[0, 8, 8, 0, 128, 0, 128, 0, 2048, 2048, 0, 0, 0, 0, 0, 0])] }

def wheelDict4Exec : Array BimodAtomSpec :=
  #[wheelBimodExec_0, wheelBimodExec_1, wheelBimodExec_2, wheelBimodExec_3]

structure TraceStep where
  bIdx : Nat
  topMap : Array Nat
  intMap : Array Nat
  deriving Repr, Inhabited

structure TraceWordSpec where
  steps : Array TraceStep
  owner : Array (Nat × Nat)
  deriving Repr, Inhabited

def tword_11 : TraceWordSpec :=
  { steps := #[⟨3, #[1, 2, 3], #[0, 1, 2]⟩, ⟨3, #[3, 4, 5], #[0, 2, 3]⟩,
               ⟨3, #[5, 6, 7], #[0, 3, 4]⟩, ⟨3, #[7, 8, 0], #[0, 4, 5]⟩,
               ⟨2, #[0, 1], #[0, 5, 1]⟩],
    owner := #[(0, 0), (4, 2), (0, 2), (1, 2), (2, 2), (3, 2)] }

def tword_20 : TraceWordSpec :=
  { steps := #[⟨3, #[1, 2, 3], #[0, 1, 2]⟩, ⟨3, #[3, 4, 5], #[0, 2, 3]⟩,
               ⟨3, #[5, 6, 7], #[0, 3, 4]⟩, ⟨3, #[7, 8, 9], #[0, 4, 5]⟩,
               ⟨3, #[9, 10, 0], #[0, 5, 6]⟩, ⟨2, #[0, 1], #[0, 6, 1]⟩],
    owner := #[(0, 0), (5, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2)] }

def tword_99 : TraceWordSpec :=
  { steps := #[⟨2, #[1, 2], #[0, 1, 2]⟩, ⟨3, #[2, 3, 4], #[0, 2, 3]⟩,
               ⟨3, #[4, 5, 6], #[0, 3, 4]⟩, ⟨3, #[6, 7, 8], #[0, 4, 5]⟩,
               ⟨3, #[8, 9, 10], #[0, 5, 6]⟩, ⟨3, #[10, 11, 0], #[0, 6, 7]⟩,
               ⟨2, #[0, 1], #[0, 7, 1]⟩],
    owner := #[(0, 0), (6, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] }

def tword_104 : TraceWordSpec :=
  { steps := #[⟨3, #[0, 1, 2], #[0, 1, 2]⟩, ⟨3, #[2, 3, 4], #[0, 2, 3]⟩,
               ⟨3, #[4, 5, 6], #[0, 3, 4]⟩, ⟨3, #[6, 7, 8], #[0, 4, 5]⟩,
               ⟨0, #[], #[0, 5, 6]⟩, ⟨3, #[8, 9, 10], #[6, 5, 7]⟩,
               ⟨2, #[10, 0], #[6, 7, 8]⟩, ⟨1, #[0], #[6, 8, 1]⟩,
               ⟨0, #[], #[6, 1, 0]⟩],
    owner := #[(8, 2), (7, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] }

def tword_108 : TraceWordSpec :=
  { steps := #[⟨3, #[1, 2, 3], #[0, 2, 3]⟩, ⟨3, #[3, 4, 5], #[0, 3, 4]⟩,
               ⟨3, #[5, 6, 7], #[0, 4, 5]⟩, ⟨3, #[7, 8, 9], #[0, 5, 6]⟩,
               ⟨0, #[], #[0, 6, 1]⟩, ⟨3, #[9, 10, 11], #[1, 6, 8]⟩,
               ⟨2, #[11, 0], #[1, 8, 7]⟩, ⟨2, #[0, 1], #[1, 7, 2]⟩,
               ⟨0, #[], #[1, 2, 0]⟩],
    owner := #[(8, 2), (4, 2), (7, 2), (0, 2), (1, 2), (2, 2), (3, 2), (6, 2), (5, 2)] }

def tword_240 : TraceWordSpec :=
  { steps := #[⟨2, #[0, 1], #[0, 1, 2]⟩, ⟨2, #[1, 2], #[0, 2, 3]⟩,
               ⟨3, #[2, 3, 4], #[0, 3, 4]⟩, ⟨3, #[4, 5, 6], #[0, 4, 5]⟩,
               ⟨3, #[6, 7, 8], #[0, 5, 6]⟩, ⟨0, #[], #[0, 6, 7]⟩,
               ⟨3, #[8, 9, 10], #[7, 6, 8]⟩, ⟨3, #[10, 11, 12], #[7, 8, 10]⟩,
               ⟨3, #[12, 13, 0], #[7, 10, 9]⟩, ⟨1, #[0], #[7, 9, 1]⟩,
               ⟨0, #[], #[7, 1, 0]⟩],
    owner := #[(10, 2), (9, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (7, 2)] }

def foldTraceSteps (ctx : RingCtx) (wdict : Array BimodAtomSpec) :
    List TraceStep → List Nat → List Nat
  | [], mask => mask
  | st :: sts, mask =>
      let M := wdict.getD st.bIdx default
      let mask' := bimodStepVec ctx M false st.topMap.toList [] mask [] [] []
      foldTraceSteps ctx wdict sts mask'

def evalTraceWordMask (ctx : RingCtx) (wdict : Array BimodAtomSpec) (T : TraceWordSpec) : Nat :=
  let stepsL := T.steps.toList
  (List.range 16).foldl (fun acc p0 =>
    let initM := setNth p0 ctx.prop (List.replicate 16 0)
    let outM := foldTraceSteps ctx wdict stepsL initM
    acc ||| outM.getD p0 0) 0

def checkCapAtomBounds (C : CapAtomSpec) : Bool :=
  decide (C.mLocal ≤ C.ringAdj.size) &&
  decide (C.mLocal ≤ C.intAdj.size) &&
  decide (C.poleU < C.mLocal) &&
  decide (C.poleV < C.mLocal) &&
  (List.range C.mLocal).all fun a =>
    (C.ringAdj[a]!).toList.all (fun t => decide (t < C.nRing)) &&
    (C.intAdj[a]!).toList.all (fun b => decide (b < C.mLocal))

def checkBimodAtomBounds (M : BimodAtomSpec) : Bool :=
  decide (M.mLocal ≤ M.topAdj.size) &&
  decide (M.mLocal ≤ M.botAdj.size) &&
  decide (M.mLocal ≤ M.intAdj.size) &&
  decide (M.lu1 < M.mLocal) && decide (M.lv1 < M.mLocal) &&
  decide (M.lu2 < M.mLocal) && decide (M.lv2 < M.mLocal) &&
  (List.range M.mLocal).all fun a =>
    (M.topAdj[a]!).toList.all (fun t => decide (t < M.nTop)) &&
    (M.botAdj[a]!).toList.all (fun t => decide (t < M.nBot)) &&
    (M.intAdj[a]!).toList.all (fun b => decide (b < M.mLocal))

def checkWordBounds (dict : PrimeDict) (W : GluingWordSpec) : Bool :=
  decide (W.lIdx < dict.capsL.size) &&
  decide (W.rIdx < dict.capsR.size) &&
  W.mids.toList.all (fun p => decide (p.1 < dict.bimods.size)) &&
  checkCapAtomBounds (dict.capsL[W.lIdx]!) &&
  checkCapAtomBounds (dict.capsR[W.rIdx]!) &&
  W.mids.toList.all (fun p => checkBimodAtomBounds (dict.bimods[p.1]!))

def checkWordContigArcs (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  let emb := W.emb
  let CL := (dict.capsL.getD W.lIdx default).orient W.lTau
  let CR := (dict.capsR.getD W.rIdx default).orient W.rTau
  checkContigRingArc cf.r emb.lRingMap CL.nRing &&
  checkContigRingArc cf.r emb.rRingMap CR.nRing &&
  (List.range W.mids.size).all fun i =>
    let (mIdx, mTau) := W.mids[i]!
    let Mo := (dict.bimods.getD mIdx default).orient mTau
    checkContigRingArc cf.r (emb.mTopMaps[i]!) Mo.nTop &&
    checkContigRingArc cf.r (emb.mBotMaps[i]!) Mo.nBot

def checkBowtieBounds (dict : PrimeDict) (B : BowtieWordSpec) : Bool :=
  decide (B.rIdx1 < dict.capsR.size) &&
  decide (B.rIdx2 < dict.capsR.size) &&
  checkCapAtomBounds (dict.capsR[B.rIdx1]!) &&
  checkCapAtomBounds (dict.capsR[B.rIdx2]!)

def checkCapIsolatedEar (C : CapAtomSpec) : Bool :=
  decide (3 ≤ C.mLocal) && decide (2 ≤ C.nRing) &&
  (C.poleU == 0) && (C.poleV == 1) &&
  (C.ringAdj[0]! == #[0]) && (C.ringAdj[1]! == #[C.nRing - 1]) &&
  (C.intAdj[0]!).toList.contains 1 && (C.intAdj[0]!).toList.contains 2 &&
  ((C.intAdj[0]!).toList.all fun b => b == 1 || b == 2) &&
  (C.intAdj[1]!).toList.contains 0 && (C.intAdj[1]!).toList.contains 2 &&
  ((C.intAdj[1]!).toList.all fun b => b == 0 || b == 2) &&
  ((List.range (C.mLocal - 3)).all fun d =>
    let a := d + 3
    !(C.intAdj[a]!).toList.contains 0 && !(C.intAdj[a]!).toList.contains 1)

def checkBowtieContigAndEar (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  (!B.tau1) && (!B.tau2) &&
  (let C1 := dict.capsR.getD B.rIdx1 default
   let C2 := dict.capsR.getD B.rIdx2 default
   checkCapIsolatedEar C1 && checkCapIsolatedEar C2 &&
   checkContigRingArc cf.r B.rRingMap1 C1.nRing &&
   checkContigRingArc cf.r B.rRingMap2 C2.nRing)

def checkTraceBounds (wdict : Array BimodAtomSpec) (T : TraceWordSpec) : Bool :=
  decide (1 ≤ T.steps.size) &&
  T.steps.toList.all fun st =>
    decide (st.bIdx < wdict.size) &&
    checkBimodAtomBounds (wdict[st.bIdx]!) &&
    (wdict[st.bIdx]!.nBot == 0)

def traceFollowBack (wdict : Array BimodAtomSpec) (steps : Array TraceStep)
    (target : Nat × Nat) : Nat → Nat × Nat → Bool
  | 0, cur => cur == target
  | fuel + 1, (i, x) =>
      if (i, x) == target then true
      else
        let L := steps.size
        let M := wdict[steps[i]!.bIdx]!
        let prev := (i + L - 1) % L
        let Mprev := wdict[steps[prev]!.bIdx]!
        if x == M.lu1 then traceFollowBack wdict steps target fuel (prev, Mprev.lu2)
        else if x == M.lv1 then traceFollowBack wdict steps target fuel (prev, Mprev.lv2)
        else false

def checkTraceEmbed (wdict : Array BimodAtomSpec) (T : TraceWordSpec) (cf : Conf) : Bool :=
  let L := T.steps.size
  decide (1 ≤ L) &&
  (T.owner.size == cf.m) &&
  ((List.range L).all fun i =>
    let st := T.steps[i]!
    decide (st.bIdx < wdict.size) &&
    let M := wdict[st.bIdx]!
    (M.nBot == 0) &&
    checkContigRingArc cf.r st.topMap M.nTop &&
    (st.intMap.size == M.mLocal) &&
    (st.intMap.toList.all fun a => decide (a < cf.m)) &&
    ((List.range M.mLocal).all fun x =>
      traceFollowBack wdict T.steps (T.owner[st.intMap[x]!]!) L (i, x))) &&
  ((List.range cf.m).all fun a =>
    let (s, x) := T.owner[a]!
    decide (s < L) &&
    let st := T.steps[s]!
    let M := wdict[st.bIdx]!
    decide (x < M.mLocal) && (st.intMap[x]! == a)) &&
  ((List.range cf.m).all fun a =>
    ((cf.ringAdj[a]!).toList.all fun t =>
      (List.range L).any fun i =>
        let st := T.steps[i]!
        let M := wdict[st.bIdx]!
        checkRingEdgeInSlot st.intMap st.topMap M.topAdj a t) &&
    ((cf.intAdj[a]!).toList.all fun b =>
      decide (b ≥ a) ||
      (List.range L).any fun i =>
        let st := T.steps[i]!
        let M := wdict[st.bIdx]!
        checkIntEdgeInSlot st.intMap M.intAdj a b))

/-! ## 7. Pure-`[propext]` Structural Checks -/

def checkConfShape (cf : Conf) : Bool :=
  decide (0 < cf.m) &&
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

def pureExclB (cf : Conf) (p q : Nat) : Bool :=
  q == (p + 1) % cf.r || p == (q + 1) % cf.r ||
  (List.range cf.m).any (fun c => (cf.ringAdj[c]!).toList.contains p &&
    ((cf.ringAdj[c]!).toList.contains q ||
      (cf.intAdj[c]!).toList.any (fun a => decide (a < cf.m) && (cf.ringAdj[a]!).toList.contains q)))

def pairwiseNe : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && pairwiseNe xs

def pureCycCertB (cf : Conf) (p q : Nat) (path : List Nat) (j : Nat) : Bool :=
  decide (2 ≤ path.length) && decide (path.length ≤ 4) && pairwiseNe path &&
  path.all (fun i => decide (i < cf.m)) &&
  (cf.ringAdj[path.getD 0 0]!).toList.contains p &&
  (cf.ringAdj[path.getD (path.length - 1) 0]!).toList.contains q &&
  (List.range (path.length - 1)).all (fun i =>
    (cf.intAdj[path.getD i 0]!).toList.contains (path.getD (i + 1) 0)) &&
  decide (j + 1 < path.length) &&
  (cf.ringAdj[path.getD j 0]!).toList.all (fun s =>
    !(cf.ringAdj[path.getD (j + 1) 0]!).toList.contains s) &&
  (cf.intAdj[path.getD j 0]!).toList.all (fun e =>
    !(cf.intAdj[path.getD (j + 1) 0]!).toList.contains e ||
    (!path.contains e && (decide (path.length < 4) ||
      (cf.intAdj[e]!).toList.any (fun f => decide (f < cf.m) && !path.contains f))))

def pureExtendP (cf : Conf) (ps : List (List Nat)) : List (List Nat) :=
  ps.flatMap (fun p =>
    match p.getLast? with
    | some last => (cf.intAdj[last]!).toList.map (fun x => p ++ [x])
    | none => [])

def pureCandP (cf : Conf) : List (List Nat) :=
  let p1 := (List.range cf.m).map (fun c => [c])
  let p2 := pureExtendP cf p1
  let p3 := pureExtendP cf p2
  p2 ++ p3 ++ pureExtendP cf p3

def pureCycEx (cf : Conf) (p q : Nat) : Bool :=
  (pureCandP cf).any (fun path => (List.range 3).any (fun j => pureCycCertB cf p q path j))

def pureFoldSafeX (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let L : Nat → Nat := fun i => lbl.getD i 0
  (List.range cf.m).all (fun a =>
    (cf.ringAdj[a]!).toList.all (fun s => eqR.contains (s, a) ||
      (List.range cf.r).all (fun t =>
        !FastTangleExec.touchedB eqR t || L (cf.m + t) != L a || s == t || pureExclB cf s t || pureCycEx cf s t)) &&
    (cf.intAdj[a]!).toList.all (fun b => eqI.contains (b, a) || eqI.contains (a, b) ||
      (List.range cf.r).all (fun t => (List.range cf.r).all (fun t' =>
        !FastTangleExec.touchedB eqR t || !FastTangleExec.touchedB eqR t' ||
          L (cf.m + t) != L a || L (cf.m + t') != L b ||
          t == t' || pureExclB cf t t' || pureCycEx cf t t'))))

/-! ## 8. Zero-Snapshot Top-Level Certificate Checkers -/

/-! ### 8.1 `LinearD` -/

def checkStaticLinearD (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  checkWordContigArcs dict W cf &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureLinearDCertWithCtx (fctx : FastCtx) (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  let ctx := fctx.base
  if checkStaticLinearD ctx dict W cf then
    let initG0 := evalGluingWordMask ctx dict W
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoopFast fctx ctx.prop 200 initB
  else false

def checkPureLinearDCert (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureLinearDCertWithCtx (buildFastCtx cf.r) dict W cf else false

/-! ### 8.2 `BowtieD` -/

def checkStaticBowtieD (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkBowtieBounds dict B && checkBowtieEmbed dict B cf &&
  checkBowtieContigAndEar dict B cf &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureBowtieDCertWithCtx (fctx : FastCtx) (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  let ctx := fctx.base
  if checkStaticBowtieD ctx dict B cf then
    let initG0 := evalBowtieWordMask ctx dict B
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoopFast fctx ctx.prop 200 initB
  else false

def checkPureBowtieDCert (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureBowtieDCertWithCtx (buildFastCtx cf.r) dict B cf else false

/-! ### 8.3 `TraceD` (Closed Cyclic Wheel-Sector Traces) -/

def checkStaticTraceD (ctx : RingCtx) (wdict : Array BimodAtomSpec) (T : TraceWordSpec) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkTraceBounds wdict T && checkTraceEmbed wdict T cf &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureTraceDCertWithCtx (fctx : FastCtx) (wdict : Array BimodAtomSpec) (T : TraceWordSpec) (cf : Conf) : Bool :=
  let ctx := fctx.base
  if checkStaticTraceD ctx wdict T cf then
    let initG0 := evalTraceWordMask ctx wdict T
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoopFast fctx ctx.prop 200 initB
  else false

def checkPureTraceDCert (wdict : Array BimodAtomSpec) (T : TraceWordSpec) (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureTraceDCertWithCtx (buildFastCtx cf.r) wdict T cf else false

/-! ### 8.4 `LinearC` -/

def checkStaticLinearC (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  admissibleX cf eqR eqI lbl &&
  pureCheckSym cf && pureCheckLoop cf && pureCheckRR cf

def checkPureLinearCCertWithCtx (fctx : FastCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let ctx := fctx.base
  if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoopFast fctx target 200 initB
  else false

def checkPureLinearCCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCCertWithCtx (buildFastCtx cf.r) dict W ms cf eqR eqI lbl
  else false

/-! ### 8.5 `LinearCF` -/

def checkStaticLinearCF (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkStaticLinearC ctx dict W ms cf eqR eqI lbl &&
  pureFoldSafeX cf eqR eqI lbl

def checkPureLinearCFCertWithCtx (fctx : FastCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let ctx := fctx.base
  if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoopFast fctx target 200 initB
  else false

def checkPureLinearCFCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCFCertWithCtx (buildFastCtx cf.r) dict W ms cf eqR eqI lbl
  else false

/-! ### 8.6 `LinearCM` -/

def checkStaticLinearCM (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  admissibleXM cf eqR eqI lbl &&
  pureCheckSym cf && pureCheckLoop cf && pureCheckRR cf

def checkPureLinearCMCertWithCtx (fctx : FastCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let ctx := fctx.base
  if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoopFast fctx target 200 initB
  else false

def checkPureLinearCMCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCMCertWithCtx (buildFastCtx cf.r) dict W ms cf eqR eqI lbl
  else false

end PureTangleKempe
