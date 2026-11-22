import FastTangleExec

/-!
# PureTangleKempe: Pure-Kernel Bit-Parallel Kempe & Tangle Certificate Engine

Implements a purely structural-recursive (`[propext]`-only under `decide +kernel`)
GMP `Nat` Pascal-Comb + `ButterflyXor` Kempe evaluator, static `TrieNode2` -> `TrieNode3`
matching tries (`p = 1..7`), all 5 configuration evaluators (`LinearD`, `BowtieD`, `WheelD`,
`LinearCF`, `LinearCM`) parameterized over `dict : FastTangleExec.PrimeDict`, pure-`[propext]`
structural checks, and `NTree` + `KempeChunkChain` checkpoint soundness bridges.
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

def confForbid (cm : List (List Nat)) (prop : Nat) (ringAdj : List (List Nat)) : List (List Nat) :=
  ringAdj.map fun adj =>
    [0, 1, 2, 3].map fun c =>
      adj.foldl (fun acc t =>
        let mask := (cm.getD t []).getD c 0
        acc &&& (prop ^^^ mask)) prop

def confDfs (intAdj forbid : List (List Nat)) : Nat → List Nat → Nat → Nat
  | _, _, 0 => 0
  | 0, _, cur => cur
  | rem + 1, cols, cur =>
      let a := cols.length
      let adj := intAdj.getD a []
      let forbA := forbid.getD a []
      [0, 1, 2, 3].foldl (fun acc c =>
        let okInt := adj.all fun b => b >= a || cols.getD b 4 != c
        if okInt then
          acc ||| confDfs intAdj forbid rem (cols ++ [c]) (cur &&& forbA.getD c 0)
        else acc) 0

def evalConfG0 (ctx : RingCtx) (cf : Conf) : Nat :=
  let forbid := confForbid ctx.cm ctx.prop (cf.ringAdj.toList.map Array.toList)
  let intAdjL := cf.intAdj.toList.map Array.toList
  confDfs intAdjL forbid cf.m [] ctx.prop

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

def checkBowtieBounds (dict : PrimeDict) (B : BowtieWordSpec) : Bool :=
  decide (B.rIdx1 < dict.capsR.size) &&
  decide (B.rIdx2 < dict.capsR.size) &&
  checkCapAtomBounds (dict.capsR[B.rIdx1]!) &&
  checkCapAtomBounds (dict.capsR[B.rIdx2]!)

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

/-! ## 8. `NTree` Checkpoints & Constructive Kempe Soundness Bridge -/

inductive NTree where
  | v (n : Nat)
  | j (sh : Nat) (l r : NTree)
  deriving Repr, Inhabited

def NTree.eval : NTree → Nat
  | .v n => n
  | .j sh l r => l.eval ||| (r.eval <<< sh)

def kempeStepLoopChunk (ctx : RingCtx) (n : Nat) (init : Nat) (snap : NTree) : Bool :=
  kempeStepN ctx n init == snap.eval

def checkKempeChunks (ctx : RingCtx) (target initB : Nat) : List (Nat × NTree) → Nat → Bool
  | [], lastN => (kempeStepN ctx lastN initB &&& target) == 0
  | (n, snap) :: rest, lastN =>
      kempeStepLoopChunk ctx n initB snap &&
      checkKempeChunks ctx target snap.eval rest lastN

def chunkTotalSteps : List (Nat × NTree) → Nat → Nat
  | [], lastN => lastN
  | (n, _) :: rest, lastN => n + chunkTotalSteps rest lastN

inductive KempeChunkChain (ctx : RingCtx) : Nat → Nat → Nat → Prop where
  | done (n B target : Nat)
      (h : ((kempeStepN ctx n B &&& target) == 0) = true) :
      KempeChunkChain ctx B target n
  | step (n : Nat) (B : Nat) (snap : NTree) (target totalRest : Nat)
      (hStep : kempeStepLoopChunk ctx n B snap = true)
      (hRest : KempeChunkChain ctx snap.eval target totalRest) :
      KempeChunkChain ctx B target (n + totalRest)

theorem kempeStepN_add (ctx : RingCtx) : ∀ m n B,
    kempeStepN ctx (m + n) B = kempeStepN ctx n (kempeStepN ctx m B)
  | 0, n, B => by rw [Nat.zero_add]; rfl
  | m + 1, n, B => by
      rw [Nat.succ_add]
      exact kempeStepN_add ctx m n (kempeStep ctx B)

theorem kempeStepN_fixed (ctx : RingCtx) {B : Nat} (hfix : kempeStep ctx B = B) :
    ∀ n, kempeStepN ctx n B = B
  | 0 => rfl
  | n + 1 => by
      change kempeStepN ctx n (kempeStep ctx B) = B
      rw [hfix]
      exact kempeStepN_fixed ctx hfix n

theorem runKempeLoop_fixed_false (ctx : RingCtx) (target : Nat) {B : Nat}
    (hfix : kempeStep ctx B = B) (hne : ((B &&& target) == 0) = false) :
    ∀ fuel, runKempeLoop ctx target fuel B = false
  | 0 => hne
  | fuel + 1 => by
      change (if ((B &&& target) == 0) = true then true
        else if (kempeStep ctx B == B) = true then false
        else runKempeLoop ctx target fuel (kempeStep ctx B)) = false
      rw [hne]
      have hbfix : (kempeStep ctx B == B) = true := by
        rw [hfix]; exact Nat.beq_refl B
      rw [hbfix]; rfl

theorem runKempeLoop_of_kempeStepN (ctx : RingCtx) (target : Nat) :
    ∀ (n fuel B : Nat), n ≤ fuel → ((kempeStepN ctx n B &&& target) == 0) = true →
      runKempeLoop ctx target fuel B = true
  | 0, 0, B, _, h => h
  | 0, fuel + 1, B, _, h => by
      change ((B &&& target) == 0) = true at h
      change (if ((B &&& target) == 0) = true then true else _) = true
      rw [h]; rfl
  | n + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero n)
  | n + 1, fuel + 1, B, hle, h => by
      change (if ((B &&& target) == 0) = true then true
        else if (kempeStep ctx B == B) = true then false
        else runKempeLoop ctx target fuel (kempeStep ctx B)) = true
      cases hdone : (B &&& target) == 0
      · cases hfix : (kempeStep ctx B == B)
        · exact runKempeLoop_of_kempeStepN ctx target n fuel (kempeStep ctx B)
            (Nat.le_of_succ_le_succ hle) h
        · have hEq : kempeStep ctx B = B := Nat.eq_of_beq_eq_true hfix
          have hN : kempeStepN ctx (n + 1) B = B := kempeStepN_fixed ctx hEq (n + 1)
          rw [hN] at h
          rw [h] at hdone
          cases hdone
      · rfl

theorem runKempeLoop_mono (ctx : RingCtx) (target : Nat) :
    ∀ (fuel1 fuel2 B : Nat), fuel1 ≤ fuel2 →
      runKempeLoop ctx target fuel1 B = true →
      runKempeLoop ctx target fuel2 B = true
  | 0, 0, B, _, h => h
  | 0, fuel2 + 1, B, _, h => by
      change ((B &&& target) == 0) = true at h
      change (if ((B &&& target) == 0) = true then true else _) = true
      rw [h]; rfl
  | fuel1 + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero fuel1)
  | fuel1 + 1, fuel2 + 1, B, hle, h => by
      change (if ((B &&& target) == 0) = true then true
        else if (kempeStep ctx B == B) = true then false
        else runKempeLoop ctx target fuel1 (kempeStep ctx B)) = true at h
      change (if ((B &&& target) == 0) = true then true
        else if (kempeStep ctx B == B) = true then false
        else runKempeLoop ctx target fuel2 (kempeStep ctx B)) = true
      cases hdone : ((B &&& target) == 0)
      · rw [hdone] at h
        cases hfix : (kempeStep ctx B == B)
        · rw [hfix] at h
          exact runKempeLoop_mono ctx target fuel1 fuel2 (kempeStep ctx B)
            (Nat.le_of_succ_le_succ hle) h
        · rw [hfix] at h; cases h
      · rfl

theorem kempeChunkChain_imp_kempeStepN (ctx : RingCtx) :
    ∀ {B target total : Nat}, KempeChunkChain ctx B target total →
      ((kempeStepN ctx total B &&& target) == 0) = true
  | _, _, _, .done _ _ _ h => h
  | B, target, _, .step n _ snap _ totalRest hStep hRest => by
      have hEq : kempeStepN ctx n B = snap.eval := Nat.eq_of_beq_eq_true hStep
      rw [kempeStepN_add, hEq]
      exact kempeChunkChain_imp_kempeStepN ctx hRest

theorem runKempeLoop_chunk_sound (ctx : RingCtx) (target fuel initB total : Nat)
    (hChain : KempeChunkChain ctx initB target total)
    (hFuel : total ≤ fuel) :
    runKempeLoop ctx target fuel initB = true :=
  runKempeLoop_of_kempeStepN ctx target total fuel initB hFuel
    (kempeChunkChain_imp_kempeStepN ctx hChain)

theorem checkKempeChunks_imp_kempeStepN (ctx : RingCtx) (target : Nat) :
    ∀ (chunks : List (Nat × NTree)) (lastN initB : Nat),
      checkKempeChunks ctx target initB chunks lastN = true →
      ((kempeStepN ctx (chunkTotalSteps chunks lastN) initB &&& target) == 0) = true
  | [], lastN, initB, hOk => hOk
  | (n, snap) :: rest, lastN, initB, hOk => by
      change (kempeStepLoopChunk ctx n initB snap &&
        checkKempeChunks ctx target snap.eval rest lastN) = true at hOk
      cases hStep : kempeStepLoopChunk ctx n initB snap
      · rw [hStep] at hOk; cases hOk
      · rw [hStep] at hOk
        have hEq : kempeStepN ctx n initB = snap.eval := Nat.eq_of_beq_eq_true hStep
        change ((kempeStepN ctx (n + chunkTotalSteps rest lastN) initB &&& target) == 0) = true
        rw [kempeStepN_add, hEq]
        exact checkKempeChunks_imp_kempeStepN ctx target rest lastN snap.eval hOk

theorem runKempeLoop_chunks_sound (ctx : RingCtx) (target fuel : Nat)
    (chunks : List (Nat × NTree)) (lastN initB : Nat)
    (hOk : checkKempeChunks ctx target initB chunks lastN = true)
    (hFuel : chunkTotalSteps chunks lastN ≤ fuel) :
    runKempeLoop ctx target fuel initB = true :=
  runKempeLoop_of_kempeStepN ctx target (chunkTotalSteps chunks lastN) fuel initB hFuel
    (checkKempeChunks_imp_kempeStepN ctx target chunks lastN initB hOk)

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## 9. Top-Level Certificate Checkers, `WithCtx`, `Pre`, & Chunk Bridges -/

/-! ### 9.1 `LinearD` -/

def checkStaticLinearD (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureLinearDCertWithCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  if checkStaticLinearD ctx dict W cf then
    let initG0 := evalGluingWordMask ctx dict W
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoop ctx ctx.prop 200 initB
  else false

def checkPureLinearDCert (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureLinearDCertWithCtx (buildRingCtx cf.r) dict W cf else false

def checkPureLinearDPre (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (cf : Conf) (initSnap : NTree) : Bool :=
  if checkStaticLinearD ctx dict W cf then
    let initG0 := evalGluingWordMask ctx dict W
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && checkS3Invariant ctx initSnap.eval
  else false

theorem checkPureLinearDCert_of_withCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (cf : Conf) (r : Nat) (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureLinearDCertWithCtx ctx dict W cf = true) :
    checkPureLinearDCert dict W cf = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticLinearD ctx dict W cf then _ else false) = true at h
    have hSt : checkStaticLinearD ctx dict W cf = false := by
      change (((((checkConfShape cf && (ctx.r == cf.r)) && checkWordBounds dict W) &&
        checkWordEmbed dict W cf) && pureCheckSym cf) && pureCheckLoop cf) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then checkPureLinearDCertWithCtx (buildRingCtx cf.r) dict W cf else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureLinearDCertWithCtx_of_parts (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (cf : Conf) (initSnap : NTree)
    (hPre : checkPureLinearDPre ctx dict W cf initSnap = true)
    (hLoop : runKempeLoop ctx ctx.prop 200 initSnap.eval = true) :
    checkPureLinearDCertWithCtx ctx dict W cf = true := by
  change (if checkStaticLinearD ctx dict W cf then _ else false) = true at hPre
  cases hSt : checkStaticLinearD ctx dict W cf
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨hEqB, hS3⟩ := bool_and_elim hPre
    have hEq : (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    change (if checkStaticLinearD ctx dict W cf then _ else false) = true
    rw [hSt]
    change (checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) &&
      runKempeLoop ctx ctx.prop 200 (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W))) = true
    rw [hEq]
    exact bool_and_intro hS3 hLoop

theorem checkPureLinearDCertWithCtx_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (cf : Conf) (initSnap : NTree) (total : Nat)
    (hPre : checkPureLinearDPre ctx dict W cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureLinearDCertWithCtx ctx dict W cf = true :=
  checkPureLinearDCertWithCtx_of_parts ctx dict W cf initSnap hPre
    (runKempeLoop_chunk_sound ctx ctx.prop 200 initSnap.eval total hChain hFuel)

theorem checkPureLinearDCert_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (cf : Conf) (r : Nat) (initSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearDPre ctx dict W cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureLinearDCert dict W cf = true :=
  checkPureLinearDCert_of_withCtx ctx dict W cf r hr hctx
    (checkPureLinearDCertWithCtx_of_chunks ctx dict W cf initSnap total hPre hChain hFuel)

theorem checkPureLinearDCert_of_chunkList (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (cf : Conf) (r : Nat) (initSnap : NTree)
    (chunks : List (Nat × NTree)) (lastN : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearDPre ctx dict W cf initSnap = true)
    (hOk : checkKempeChunks ctx ctx.prop initSnap.eval chunks lastN = true)
    (hFuel : chunkTotalSteps chunks lastN ≤ 200) :
    checkPureLinearDCert dict W cf = true :=
  checkPureLinearDCert_of_withCtx ctx dict W cf r hr hctx
    (checkPureLinearDCertWithCtx_of_parts ctx dict W cf initSnap hPre
      (runKempeLoop_chunks_sound ctx ctx.prop 200 chunks lastN initSnap.eval hOk hFuel))

/-! ### 9.2 `BowtieD` -/

def checkStaticBowtieD (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkBowtieBounds dict B && checkBowtieEmbed dict B cf &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureBowtieDCertWithCtx (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  if checkStaticBowtieD ctx dict B cf then
    let initG0 := evalBowtieWordMask ctx dict B
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoop ctx ctx.prop 200 initB
  else false

def checkPureBowtieDCert (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureBowtieDCertWithCtx (buildRingCtx cf.r) dict B cf else false

def checkPureBowtieDPre (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec)
    (cf : Conf) (initSnap : NTree) : Bool :=
  if checkStaticBowtieD ctx dict B cf then
    let initG0 := evalBowtieWordMask ctx dict B
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && checkS3Invariant ctx initSnap.eval
  else false

theorem checkPureBowtieDCert_of_withCtx (ctx : RingCtx) (dict : PrimeDict) (B : BowtieWordSpec)
    (cf : Conf) (r : Nat) (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureBowtieDCertWithCtx ctx dict B cf = true) :
    checkPureBowtieDCert dict B cf = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticBowtieD ctx dict B cf then _ else false) = true at h
    have hSt : checkStaticBowtieD ctx dict B cf = false := by
      change (((((checkConfShape cf && (ctx.r == cf.r)) && checkBowtieBounds dict B) &&
        checkBowtieEmbed dict B cf) && pureCheckSym cf) && pureCheckLoop cf) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then checkPureBowtieDCertWithCtx (buildRingCtx cf.r) dict B cf else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureBowtieDCertWithCtx_of_parts (ctx : RingCtx) (dict : PrimeDict)
    (B : BowtieWordSpec) (cf : Conf) (initSnap : NTree)
    (hPre : checkPureBowtieDPre ctx dict B cf initSnap = true)
    (hLoop : runKempeLoop ctx ctx.prop 200 initSnap.eval = true) :
    checkPureBowtieDCertWithCtx ctx dict B cf = true := by
  change (if checkStaticBowtieD ctx dict B cf then _ else false) = true at hPre
  cases hSt : checkStaticBowtieD ctx dict B cf
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨hEqB, hS3⟩ := bool_and_elim hPre
    have hEq : (ctx.prop &&& (ctx.prop ^^^ evalBowtieWordMask ctx dict B)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    change (if checkStaticBowtieD ctx dict B cf then _ else false) = true
    rw [hSt]
    change (checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalBowtieWordMask ctx dict B)) &&
      runKempeLoop ctx ctx.prop 200 (ctx.prop &&& (ctx.prop ^^^ evalBowtieWordMask ctx dict B))) = true
    rw [hEq]
    exact bool_and_intro hS3 hLoop

theorem checkPureBowtieDCertWithCtx_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (B : BowtieWordSpec) (cf : Conf) (initSnap : NTree) (total : Nat)
    (hPre : checkPureBowtieDPre ctx dict B cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureBowtieDCertWithCtx ctx dict B cf = true :=
  checkPureBowtieDCertWithCtx_of_parts ctx dict B cf initSnap hPre
    (runKempeLoop_chunk_sound ctx ctx.prop 200 initSnap.eval total hChain hFuel)

theorem checkPureBowtieDCert_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (B : BowtieWordSpec) (cf : Conf) (r : Nat) (initSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureBowtieDPre ctx dict B cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureBowtieDCert dict B cf = true :=
  checkPureBowtieDCert_of_withCtx ctx dict B cf r hr hctx
    (checkPureBowtieDCertWithCtx_of_chunks ctx dict B cf initSnap total hPre hChain hFuel)

/-! ### 9.3 `WheelD` -/

def checkStaticWheelD (ctx : RingCtx) (cf : Conf) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  pureCheckSym cf && pureCheckLoop cf

def checkPureWheelDCertWithCtx (ctx : RingCtx) (cf : Conf) : Bool :=
  if checkStaticWheelD ctx cf then
    let initG0 := evalConfG0 ctx cf
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB &&
    runKempeLoop ctx ctx.prop 200 initB
  else false

def checkPureWheelDCert (cf : Conf) : Bool :=
  if checkConfShape cf then checkPureWheelDCertWithCtx (buildRingCtx cf.r) cf else false

def checkPureWheelDPre (ctx : RingCtx) (cf : Conf) (initSnap : NTree) : Bool :=
  if checkStaticWheelD ctx cf then
    let initG0 := evalConfG0 ctx cf
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && checkS3Invariant ctx initSnap.eval
  else false

theorem checkPureWheelDCert_of_withCtx (ctx : RingCtx) (cf : Conf) (r : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureWheelDCertWithCtx ctx cf = true) :
    checkPureWheelDCert cf = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticWheelD ctx cf then _ else false) = true at h
    have hSt : checkStaticWheelD ctx cf = false := by
      change (((checkConfShape cf && (ctx.r == cf.r)) && pureCheckSym cf) && pureCheckLoop cf) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then checkPureWheelDCertWithCtx (buildRingCtx cf.r) cf else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureWheelDCertWithCtx_of_parts (ctx : RingCtx) (cf : Conf) (initSnap : NTree)
    (hPre : checkPureWheelDPre ctx cf initSnap = true)
    (hLoop : runKempeLoop ctx ctx.prop 200 initSnap.eval = true) :
    checkPureWheelDCertWithCtx ctx cf = true := by
  change (if checkStaticWheelD ctx cf then _ else false) = true at hPre
  cases hSt : checkStaticWheelD ctx cf
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨hEqB, hS3⟩ := bool_and_elim hPre
    have hEq : (ctx.prop &&& (ctx.prop ^^^ evalConfG0 ctx cf)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    change (if checkStaticWheelD ctx cf then _ else false) = true
    rw [hSt]
    change (checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalConfG0 ctx cf)) &&
      runKempeLoop ctx ctx.prop 200 (ctx.prop &&& (ctx.prop ^^^ evalConfG0 ctx cf))) = true
    rw [hEq]
    exact bool_and_intro hS3 hLoop

theorem checkPureWheelDCertWithCtx_of_chunks (ctx : RingCtx) (cf : Conf)
    (initSnap : NTree) (total : Nat)
    (hPre : checkPureWheelDPre ctx cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureWheelDCertWithCtx ctx cf = true :=
  checkPureWheelDCertWithCtx_of_parts ctx cf initSnap hPre
    (runKempeLoop_chunk_sound ctx ctx.prop 200 initSnap.eval total hChain hFuel)

theorem checkPureWheelDCert_of_chunks (ctx : RingCtx) (cf : Conf) (r : Nat)
    (initSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureWheelDPre ctx cf initSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval ctx.prop total)
    (hFuel : total ≤ 200) :
    checkPureWheelDCert cf = true :=
  checkPureWheelDCert_of_withCtx ctx cf r hr hctx
    (checkPureWheelDCertWithCtx_of_chunks ctx cf initSnap total hPre hChain hFuel)

/-! ### 9.4 `LinearC` -/

def checkStaticLinearC (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  admissibleX cf eqR eqI lbl &&
  pureCheckSym cf && pureCheckLoop cf && pureCheckRR cf

def checkPureLinearCCertWithCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoop ctx target 200 initB
  else false

def checkPureLinearCCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl
  else false

def checkPureLinearCPre (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) : Bool :=
  if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && (target == targetSnap.eval) &&
    checkS3Invariant ctx initSnap.eval && checkS3Invariant ctx targetSnap.eval
  else false

theorem checkPureLinearCCert_of_withCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureLinearCCertWithCtx ctx dict W ms cf eqR eqI lbl = true) :
    checkPureLinearCCert dict W ms cf eqR eqI lbl = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then _ else false) = true at h
    have hSt : checkStaticLinearC ctx dict W ms cf eqR eqI lbl = false := by
      change ((((((((checkConfShape cf && (ctx.r == cf.r)) && checkWordBounds dict W) &&
        checkWordEmbed dict W cf) && checkMarkedWordEmbed dict W ms eqR eqI cf) &&
        admissibleX cf eqR eqI lbl) && pureCheckSym cf) && pureCheckLoop cf) &&
        pureCheckRR cf) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then
      checkPureLinearCCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureLinearCCertWithCtx_of_parts (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat) (initSnap targetSnap : NTree)
    (hPre : checkPureLinearCPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hLoop : runKempeLoop ctx targetSnap.eval 200 initSnap.eval = true) :
    checkPureLinearCCertWithCtx ctx dict W ms cf eqR eqI lbl = true := by
  change (if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then _ else false) = true at hPre
  cases hSt : checkStaticLinearC ctx dict W ms cf eqR eqI lbl
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨h123, hS3t⟩ := bool_and_elim hPre
    have ⟨h12, hS3i⟩ := bool_and_elim h123
    have ⟨hEqB, hEqT⟩ := bool_and_elim h12
    have hB : (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    have hT : evalMarkedWordMask ctx dict W ms = targetSnap.eval :=
      Nat.eq_of_beq_eq_true hEqT
    change (if checkStaticLinearC ctx dict W ms cf eqR eqI lbl then _ else false) = true
    rw [hSt]
    change ((checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) &&
      checkS3Invariant ctx (evalMarkedWordMask ctx dict W ms)) &&
      runKempeLoop ctx (evalMarkedWordMask ctx dict W ms) 200
        (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W))) = true
    rw [hB, hT]
    exact bool_and_intro (bool_and_intro hS3i hS3t) hLoop

theorem checkPureLinearCCertWithCtx_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) (total : Nat)
    (hPre : checkPureLinearCPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCCertWithCtx ctx dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCCertWithCtx_of_parts ctx dict W ms cf eqR eqI lbl initSnap targetSnap hPre
    (runKempeLoop_chunk_sound ctx targetSnap.eval 200 initSnap.eval total hChain hFuel)

theorem checkPureLinearCCert_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (initSnap targetSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearCPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCCert dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCCert_of_withCtx ctx dict W ms cf eqR eqI lbl r hr hctx
    (checkPureLinearCCertWithCtx_of_chunks ctx dict W ms cf eqR eqI lbl initSnap targetSnap total
      hPre hChain hFuel)

/-! ### 9.5 `LinearCF` -/

def checkStaticLinearCF (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkStaticLinearC ctx dict W ms cf eqR eqI lbl &&
  pureFoldSafeX cf eqR eqI lbl

def checkPureLinearCFCertWithCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoop ctx target 200 initB
  else false

def checkPureLinearCFCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCFCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl
  else false

def checkPureLinearCFPre (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) : Bool :=
  if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && (target == targetSnap.eval) &&
    checkS3Invariant ctx initSnap.eval && checkS3Invariant ctx targetSnap.eval
  else false

theorem checkPureLinearCFCert_of_withCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureLinearCFCertWithCtx ctx dict W ms cf eqR eqI lbl = true) :
    checkPureLinearCFCert dict W ms cf eqR eqI lbl = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then _ else false) = true at h
    have hSt : checkStaticLinearCF ctx dict W ms cf eqR eqI lbl = false := by
      change (((((((((checkConfShape cf && (ctx.r == cf.r)) && checkWordBounds dict W) &&
        checkWordEmbed dict W cf) && checkMarkedWordEmbed dict W ms eqR eqI cf) &&
        admissibleX cf eqR eqI lbl) && pureCheckSym cf) && pureCheckLoop cf) &&
        pureCheckRR cf) && pureFoldSafeX cf eqR eqI lbl) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then
      checkPureLinearCFCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureLinearCFCertWithCtx_of_parts (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat) (initSnap targetSnap : NTree)
    (hPre : checkPureLinearCFPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hLoop : runKempeLoop ctx targetSnap.eval 200 initSnap.eval = true) :
    checkPureLinearCFCertWithCtx ctx dict W ms cf eqR eqI lbl = true := by
  change (if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then _ else false) = true at hPre
  cases hSt : checkStaticLinearCF ctx dict W ms cf eqR eqI lbl
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨h123, hS3t⟩ := bool_and_elim hPre
    have ⟨h12, hS3i⟩ := bool_and_elim h123
    have ⟨hEqB, hEqT⟩ := bool_and_elim h12
    have hB : (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    have hT : evalMarkedWordMask ctx dict W ms = targetSnap.eval :=
      Nat.eq_of_beq_eq_true hEqT
    change (if checkStaticLinearCF ctx dict W ms cf eqR eqI lbl then _ else false) = true
    rw [hSt]
    change ((checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) &&
      checkS3Invariant ctx (evalMarkedWordMask ctx dict W ms)) &&
      runKempeLoop ctx (evalMarkedWordMask ctx dict W ms) 200
        (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W))) = true
    rw [hB, hT]
    exact bool_and_intro (bool_and_intro hS3i hS3t) hLoop

theorem checkPureLinearCFCertWithCtx_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) (total : Nat)
    (hPre : checkPureLinearCFPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCFCertWithCtx ctx dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCFCertWithCtx_of_parts ctx dict W ms cf eqR eqI lbl initSnap targetSnap hPre
    (runKempeLoop_chunk_sound ctx targetSnap.eval 200 initSnap.eval total hChain hFuel)

theorem checkPureLinearCFCert_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (initSnap targetSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearCFPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCFCert dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCFCert_of_withCtx ctx dict W ms cf eqR eqI lbl r hr hctx
    (checkPureLinearCFCertWithCtx_of_chunks ctx dict W ms cf eqR eqI lbl initSnap targetSnap total
      hPre hChain hFuel)

theorem checkPureLinearCFCert_of_chunkList (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (initSnap targetSnap : NTree)
    (chunks : List (Nat × NTree)) (lastN : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearCFPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hOk : checkKempeChunks ctx targetSnap.eval initSnap.eval chunks lastN = true)
    (hFuel : chunkTotalSteps chunks lastN ≤ 200) :
    checkPureLinearCFCert dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCFCert_of_withCtx ctx dict W ms cf eqR eqI lbl r hr hctx
    (checkPureLinearCFCertWithCtx_of_parts ctx dict W ms cf eqR eqI lbl initSnap targetSnap hPre
      (runKempeLoop_chunks_sound ctx targetSnap.eval 200 chunks lastN initSnap.eval hOk hFuel))

/-! ### 9.6 `LinearCM` -/

def checkStaticLinearCM (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkConfShape cf && (ctx.r == cf.r) &&
  checkWordBounds dict W && checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  admissibleXM cf eqR eqI lbl &&
  pureCheckSym cf && pureCheckLoop cf && pureCheckRR cf

def checkPureLinearCMCertWithCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    checkS3Invariant ctx initB && checkS3Invariant ctx target &&
    runKempeLoop ctx target 200 initB
  else false

def checkPureLinearCMCert (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  if checkConfShape cf then
    checkPureLinearCMCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl
  else false

def checkPureLinearCMPre (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) : Bool :=
  if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then
    let initG0 := evalGluingWordMask ctx dict W
    let target := evalMarkedWordMask ctx dict W ms
    let initB := ctx.prop &&& (ctx.prop ^^^ initG0)
    (initB == initSnap.eval) && (target == targetSnap.eval) &&
    checkS3Invariant ctx initSnap.eval && checkS3Invariant ctx targetSnap.eval
  else false

theorem checkPureLinearCMCert_of_withCtx (ctx : RingCtx) (dict : PrimeDict) (W : GluingWordSpec)
    (ms : MarkedSlotArgs) (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (h : checkPureLinearCMCertWithCtx ctx dict W ms cf eqR eqI lbl = true) :
    checkPureLinearCMCert dict W ms cf eqR eqI lbl = true := by
  cases hShape : checkConfShape cf
  · change (if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then _ else false) = true at h
    have hSt : checkStaticLinearCM ctx dict W ms cf eqR eqI lbl = false := by
      change ((((((((checkConfShape cf && (ctx.r == cf.r)) && checkWordBounds dict W) &&
        checkWordEmbed dict W cf) && checkMarkedWordEmbed dict W ms eqR eqI cf) &&
        admissibleXM cf eqR eqI lbl) && pureCheckSym cf) && pureCheckLoop cf) &&
        pureCheckRR cf) = false
      rw [hShape]; rfl
    rw [hSt] at h; cases h
  · change (if checkConfShape cf then
      checkPureLinearCMCertWithCtx (buildRingCtx cf.r) dict W ms cf eqR eqI lbl else false) = true
    rw [hShape, hr, ← hctx]; exact h

theorem checkPureLinearCMCertWithCtx_of_parts (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat) (initSnap targetSnap : NTree)
    (hPre : checkPureLinearCMPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hLoop : runKempeLoop ctx targetSnap.eval 200 initSnap.eval = true) :
    checkPureLinearCMCertWithCtx ctx dict W ms cf eqR eqI lbl = true := by
  change (if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then _ else false) = true at hPre
  cases hSt : checkStaticLinearCM ctx dict W ms cf eqR eqI lbl
  · rw [hSt] at hPre; cases hPre
  · rw [hSt] at hPre
    have ⟨h123, hS3t⟩ := bool_and_elim hPre
    have ⟨h12, hS3i⟩ := bool_and_elim h123
    have ⟨hEqB, hEqT⟩ := bool_and_elim h12
    have hB : (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) = initSnap.eval :=
      Nat.eq_of_beq_eq_true hEqB
    have hT : evalMarkedWordMask ctx dict W ms = targetSnap.eval :=
      Nat.eq_of_beq_eq_true hEqT
    change (if checkStaticLinearCM ctx dict W ms cf eqR eqI lbl then _ else false) = true
    rw [hSt]
    change ((checkS3Invariant ctx (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W)) &&
      checkS3Invariant ctx (evalMarkedWordMask ctx dict W ms)) &&
      runKempeLoop ctx (evalMarkedWordMask ctx dict W ms) 200
        (ctx.prop &&& (ctx.prop ^^^ evalGluingWordMask ctx dict W))) = true
    rw [hB, hT]
    exact bool_and_intro (bool_and_intro hS3i hS3t) hLoop

theorem checkPureLinearCMCertWithCtx_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (initSnap targetSnap : NTree) (total : Nat)
    (hPre : checkPureLinearCMPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCMCertWithCtx ctx dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCMCertWithCtx_of_parts ctx dict W ms cf eqR eqI lbl initSnap targetSnap hPre
    (runKempeLoop_chunk_sound ctx targetSnap.eval 200 initSnap.eval total hChain hFuel)

theorem checkPureLinearCMCert_of_chunks (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (initSnap targetSnap : NTree) (total : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearCMPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hChain : KempeChunkChain ctx initSnap.eval targetSnap.eval total)
    (hFuel : total ≤ 200) :
    checkPureLinearCMCert dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCMCert_of_withCtx ctx dict W ms cf eqR eqI lbl r hr hctx
    (checkPureLinearCMCertWithCtx_of_chunks ctx dict W ms cf eqR eqI lbl initSnap targetSnap total
      hPre hChain hFuel)

theorem checkPureLinearCMCert_of_chunkList (ctx : RingCtx) (dict : PrimeDict)
    (W : GluingWordSpec) (ms : MarkedSlotArgs) (cf : Conf)
    (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (r : Nat) (initSnap targetSnap : NTree)
    (chunks : List (Nat × NTree)) (lastN : Nat)
    (hr : cf.r = r) (hctx : ctx = buildRingCtx r)
    (hPre : checkPureLinearCMPre ctx dict W ms cf eqR eqI lbl initSnap targetSnap = true)
    (hOk : checkKempeChunks ctx targetSnap.eval initSnap.eval chunks lastN = true)
    (hFuel : chunkTotalSteps chunks lastN ≤ 200) :
    checkPureLinearCMCert dict W ms cf eqR eqI lbl = true :=
  checkPureLinearCMCert_of_withCtx ctx dict W ms cf eqR eqI lbl r hr hctx
    (checkPureLinearCMCertWithCtx_of_parts ctx dict W ms cf eqR eqI lbl initSnap targetSnap hPre
      (runKempeLoop_chunks_sound ctx targetSnap.eval 200 chunks lastN initSnap.eval hOk hFuel))

end PureTangleKempe
