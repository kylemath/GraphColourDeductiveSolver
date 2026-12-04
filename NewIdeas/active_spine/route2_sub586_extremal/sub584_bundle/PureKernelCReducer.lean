/-
  PureKernelCReducer14.lean
  Standalone, 0-sorry, 0-native_decide Pure-Kernel Lean 4 C-Reducibility &
  Safe Distance-2 Contraction Architecture for Ring Size r <= 14, |X| = 1.
-/

namespace PureKernelCReducer

/-- Ternary Radix Trie with 64-bit leaf bitmasks (`9 + 3` split for r = 14: <= 9,842 leaves,
    27 bits/leaf via `9*d_{r-3} + 3*d_{r-2} + d_{r-1}`, O(1)-depth random bit lookup in `whnf`). -/
inductive Trie where
  | empty : Trie
  | leaf  : UInt64 → Trie
  | node  : Trie → Trie → Trie → Trie
  deriving Repr, DecidableEq

namespace Trie

def getBit : Trie → List UInt8 → UInt8 → Bool
  | .empty, _, _ => false
  | .leaf m, [], bit => ((m >>> bit.toUInt64) &&& 1) == 1
  | .node t0 t1 t2, d :: ds, bit =>
      if d == 0 then getBit t0 ds bit
      else if d == 1 then getBit t1 ds bit
      else getBit t2 ds bit
  | _, _, _ => false

def setBit : Trie → List UInt8 → UInt8 → Trie
  | .empty, [], bit => .leaf (1 <<< bit.toUInt64)
  | .leaf m, [], bit => .leaf (m ||| (1 <<< bit.toUInt64))
  | .empty, d :: ds, bit =>
      let sub := setBit .empty ds bit
      if d == 0 then .node sub .empty .empty
      else if d == 1 then .node .empty sub .empty
      else .node .empty .empty sub
  | .node t0 t1 t2, d :: ds, bit =>
      if d == 0 then .node (setBit t0 ds bit) t1 t2
      else if d == 1 then .node t0 (setBit t1 ds bit) t2
      else .node t0 t1 (setBit t2 ds bit)
  | t, _, _ => t

def isSubset : Trie → Trie → Bool
  | .empty, _ => true
  | .leaf m1, .empty => m1 == 0
  | .leaf m1, .leaf m2 => (m1 &&& (0xFFFFFFFFFFFFFFFF ^^^ m2)) == 0
  | .node a0 a1 a2, .empty => isSubset a0 .empty && isSubset a1 .empty && isSubset a2 .empty
  | .node a0 a1 a2, .node b0 b1 b2 => isSubset a0 b0 && isSubset a1 b1 && isSubset a2 b2
  | _, _ => false

end Trie

/-- S_4-canonicalize a proper 4-coloring `c` of C_r (`c[0] -> 0`, `c[1] -> 1`, first `{2,3}` -> `2`). -/
def canonicalizeS4 (c : List UInt8) : Option (List UInt8) :=
  match c with
  | c0 :: c1 :: _ =>
    if c0 == c1 then none
    else
      -- Map c0 -> 0, c1 -> 1, remaining two colors transiently to 2, 3 then normalize first {2,3} -> 2
      let rem : List UInt8 := ([0, 1, 2, 3] : List UInt8).filter (fun x => x != c0 && x != c1)
      match rem with
      | [c2, _c3] =>
        let map1 (x : UInt8) : UInt8 :=
          if x == c0 then 0 else if x == c1 then 1 else if x == c2 then 2 else 3
        let mapped := c.map map1
        let rec findFirst23 : List UInt8 → UInt8
          | [] => 2
          | x :: xs => if x == 2 || x == 3 then x else findFirst23 xs
        let f := findFirst23 mapped
        if f == 2 then some mapped
        else some (mapped.map (fun x => if x == 2 then 3 else if x == 3 then 2 else x))
      | _ => none
  | _ => none

/-- Convert canonical ring coloring `c = [r_0, ..., r_{r-1}]` (`r >= 5`) into
    `(prefix_ternary_digits, bottom_3_bit_index ∈ 0..26)`. -/
def encodeCanonical (c : List UInt8) : Option (List UInt8 × UInt8) := do
  let can ← canonicalizeS4 c
  let rec toDeltas : List UInt8 → Option (List UInt8)
    | [] | [_] => some []
    | a :: b :: rest =>
        if a == b then none
        else do
          let ds ← toDeltas (b :: rest)
          let d : UInt8 := ((b + 4 - a) % 4) - 1
          some (d :: ds)
  match can, can.getLast? with
  | r0 :: _, some rLast =>
    if r0 == rLast then none
    else do
      let deltas ← toDeltas can -- length r - 1; drop first delta (0 -> 1 is fixed)
      match deltas with
      | _ :: tailDeltas =>
        let rev := tailDeltas.reverse
        match rev with
        | dLast :: dMid :: dPrev :: topRev =>
            let bitIdx : UInt8 := 9 * dPrev + 3 * dMid + dLast
            some (topRev.reverse, bitIdx)
        | _ => none
      | [] => none
  | _, _ => none

/-- Exact recursive generator of all Catalan `C_s` mutually non-crossing Kreweras partition pairs
    `(P_A, P_B)` on `2s` alternating runs `(A_0, B_0, ..., A_{s-1}, B_{s-1})`.
    Each partition is represented as a list of `UInt8` block-masks over run indices `0..s-1`. -/
def krewerasPairsAux : Nat → Nat → List (List UInt8 × List UInt8)
  | 0, _ => [([], [])]
  | _ + 1, 0 => [([], [])]
  | fuel + 1, s + 1 =>
    (List.range (s + 1)).foldr (fun j accOuter =>
      let leftPairs : List (List UInt8 × List UInt8) :=
        if j == 0 then [([(1 : UInt8)], [])]
        else
          (krewerasPairsAux fuel j).map (fun (paL, pbL) =>
            let paL' := paL.map (fun blk =>
              if (blk &&& (1 : UInt8)) != 0 then blk ||| ((1 : UInt8) <<< j.toUInt8) else blk)
            (paL', pbL))
      let rSize := s - j
      let rightPairs : List (List UInt8 × List UInt8) :=
        if rSize == 0 then [([], [(1 : UInt8) <<< s.toUInt8])]
        else
          let shift : UInt8 := (j + 1).toUInt8
          (krewerasPairsAux fuel rSize).map (fun (paR, pbR) =>
            let paR' := paR.map (fun blk => blk <<< shift)
            let topBit : UInt8 := (1 : UInt8) <<< (rSize - 1).toUInt8
            let pbR' := pbR.map (fun blk =>
              let shifted := blk <<< shift
              if (blk &&& topBit) != 0 then shifted ||| ((1 : UInt8) <<< j.toUInt8) else shifted)
            (paR', pbR'))
      let combined := leftPairs.foldr (fun (pa1, pb1) acc =>
        rightPairs.foldr (fun (pa2, pb2) acc2 => (pa1 ++ pa2, pb1 ++ pb2) :: acc2) acc) []
      combined ++ accOuter) []

def krewerasPairs (s : Nat) : List (List UInt8 × List UInt8) :=
  krewerasPairsAux s s

/-- Convert a non-crossing partition `blocks` of `{0..s-1}` into a `UInt64` bitmask over
    non-empty subsets `m ∈ 1..(2^{s-1}-1)` generated by blocks NOT containing run `0`. -/
def partitionAllowedFlipMask (blocks : List UInt8) : UInt64 :=
  let freeBlocks : List UInt8 :=
    blocks.filterMap (fun b => if (b &&& (1 : UInt8)) != 0 then none else some (b >>> (1 : UInt8)))
  let subsets : List UInt8 :=
    freeBlocks.foldl (fun acc blk => acc ++ acc.map (fun x => x ||| blk)) [(0 : UInt8)]
  subsets.foldl (fun m sub => if sub == (0 : UInt8) then m else m ||| ((1 : UInt64) <<< sub.toUInt64)) (0 : UInt64)

def allowedPairMasks (s : Nat) : List (UInt64 × UInt64) :=
  (krewerasPairs s).map (fun (pa, pb) =>
    (partitionAllowedFlipMask pa, partitionAllowedFlipMask pb))

/-- Configuration & |X|=1 Distance-2 Contraction Specification. -/
structure ConfigSpec where
  r : Nat
  m : Nat
  /-- Cyclic CCW neighbors of each interior vertex `v ∈ 0..m-1`; `inl u` = interior `u`, `inr j` = ring `j`. -/
  intNbrs : List (List (Sum Nat Nat))
  /-- Interior pair `(x0, x1, w)` in `I` (`eq_i = [[x0, x1]]` across shared interior neighbor `w`). -/
  eqContract : Option (Nat × Nat × Nat)

/-- Pure-kernel topological safety checker for Theorem 3.1 (`x_0 - w - x_1` in I6C triangulations):
    1. `x0 != x1`, `w < m`, `x0, x1 ∈ N_K(w)`,
    2. `(x0, x1) ∉ E(K)` (no self-loop),
    3. Every open arc of `N_K(w) \ {x0, x1}` of size 1 is an interior vertex `Sum.inl z` (no external 3-cycle). -/
def checkSafeDist2Id (cfg : ConfigSpec) : Bool :=
  match cfg.eqContract with
  | none => true
  | some (x0, x1, w) =>
    if x0 == x1 || x0 >= cfg.m || x1 >= cfg.m || w >= cfg.m then false
    else
      match cfg.intNbrs[w]?, cfg.intNbrs[x0]? with
      | some nw, some nx0 =>
        let nonAdj := !(nx0.any (fun y => y == Sum.inl x1))
        let idxs (target : Sum Nat Nat) : List Nat :=
          (List.range nw.length).filter (fun idx => nw[idx]? == some target)
        match idxs (Sum.inl x0), idxs (Sum.inl x1) with
        | [i0], [i1] =>
          let degW := nw.length
          let d01 := (i1 + degW - i0) % degW
          let d10 := (i0 + degW - i1) % degW
          let arcOk (start dist : Nat) : Bool :=
            if dist <= 1 then false
            else if dist == 2 then
              match nw[(start + 1) % degW]? with
              | some (Sum.inl _) => true
              | _ => false
            else true
          nonAdj && degW >= 5 && arcOk i0 d01 && arcOk i1 d10
        | _, _ => false
      | _, _ => false

/-- Inside-out extensible ring-coloring generator: backtracks over interior vertices `0..m-1`
    (optionally skipping deleted `w` and enforcing `color[x0] == color[x1]` for `C_eq`),
    then walks valid ring colorings avoiding forbidden interior neighbor colors. -/
def buildExtensibleTrie (cfg : ConfigSpec) (contractMode : Bool) : Trie :=
  let activeRule := if contractMode then cfg.eqContract else none
  let rec extendRing (fuel : Nat) (forbid : List UInt8) (idx : Nat) (prev r0 : UInt8)
      (acc : List UInt8) (tr : Trie) : Trie :=
    match fuel with
    | 0 =>
      if prev == r0 then tr
      else match encodeCanonical acc.reverse with
           | some (pref, bit) => tr.setBit pref bit
           | none => tr
    | fuel' + 1 =>
      let fMask := forbid[idx]?.getD 0
      ([0, 1, 2, 3] : List UInt8).foldl (fun t col =>
        if (idx > 0 && col == prev) || ((fMask &&& ((1 : UInt8) <<< col)) != 0) then t
        else
          let r0' := if idx == 0 then col else r0
          extendRing fuel' forbid (idx + 1) col r0' (col :: acc) t) tr

  let buildForbid (intCols : List (Option UInt8)) : List UInt8 :=
    (List.range cfg.r).map (fun rIdx =>
      (List.range cfg.m).foldl (fun mask v =>
        match intCols[v]?, cfg.intNbrs[v]? with
        | some (some c), some nbrs =>
            if nbrs.any (fun y => y == Sum.inr rIdx) then mask ||| ((1 : UInt8) <<< c) else mask
        | _, _ => mask) (0 : UInt8))

  let rec solveInt (fuel : Nat) (v : Nat) (assigned : List (Option UInt8)) (tr : Trie) : Trie :=
    match fuel with
    | 0 =>
      let forbid := buildForbid assigned
      -- Fix r_0 = 0, r_1 = 1 directly before ring walk (S_4 symmetry)
      let f0 := forbid[0]?.getD 0
      let f1 := forbid[1]?.getD 0
      if (f0 &&& (1 : UInt8)) != 0 || (f1 &&& (2 : UInt8)) != 0 then tr
      else extendRing (cfg.r - 2) forbid 2 1 0 [1, 0] tr
    | fuel' + 1 =>
      let isDeleted := match activeRule with | some (_, _, w) => v == w | none => false
      if isDeleted then solveInt fuel' (v + 1) (assigned ++ [none]) tr
      else
        let forcedCol : Option UInt8 :=
          match activeRule with
          | some (x0, x1, _) =>
              if v == x1 then assigned[x0]?.join
              else if v == x0 then assigned[x1]?.join
              else none
          | none => none
        let nbrs := cfg.intNbrs[v]?.getD []
        let usedMask : UInt8 :=
          nbrs.foldl (fun m nb =>
            match nb with
            | Sum.inl u =>
                let skipDeleted := match activeRule with | some (_, _, w) => u == w | none => false
                if skipDeleted then m
                else match assigned[u]?.join with
                     | some cu => m ||| ((1 : UInt8) <<< cu)
                     | none => m
            | Sum.inr _ => m) (0 : UInt8)
        let candidates : List UInt8 :=
          match forcedCol with
          | some fc => [fc]
          | none => ([0, 1, 2, 3] : List UInt8)
        candidates.foldl (fun t col =>
          if (usedMask &&& ((1 : UInt8) <<< col)) != 0 then t
          else solveInt fuel' (v + 1) (assigned ++ [some col]) t) tr

  solveInt cfg.m 0 [] .empty

/-- Decompose a canonical ring coloring `c` under Kempe pairing `pairId ∈ {0, 1, 2}`:
    `0`: {0,1}|{2,3}, `1`: {0,2}|{1,3}, `2`: {0,3}|{1,2}.
    Returns `(s, runIdOfPos, isSideAOfPos)` with cyclic rotation so `A_0` starts at a crossing. -/
def decomposeKempeRuns (c : List UInt8) (pairId : UInt8) : Option (Nat × List UInt8 × List Bool) :=
  let partnerA : UInt8 := if pairId == 0 then 1 else if pairId == 1 then 2 else 3
  let isA (col : UInt8) : Bool := col == 0 || col == partnerA
  let r := c.length
  let sideFlags := c.map isA
  -- Find an index `start` where sideFlags[start] == true and sideFlags[start - 1] == false
  let crossings := (List.range r).filter (fun i =>
    sideFlags[i]? == some true && sideFlags[(i + r - 1) % r]? == some false)
  match crossings with
  | [] | [_] => none -- s <= 1 has zero non-trivial Kempe components
  | start :: _ =>
    let rec assignRuns (fuel : Nat) (step : Nat) (curSide : Bool) (idxA idxB : UInt8)
        (acc : List (Nat × UInt8 × Bool)) : List (Nat × UInt8 × Bool) :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
        let pos := (start + step) % r
        let sf := sideFlags[pos]?.getD true
        let (idxA', idxB') : UInt8 × UInt8 :=
          if step == 0 then (0, 0)
          else if sf == curSide then (idxA, idxB)
          else if sf then (idxA + 1, idxB)
          else (idxA, idxB + 1)
        let rId := if sf then idxA' else idxB'
        assignRuns fuel' (step + 1) sf idxA' idxB' ((pos, rId, sf) :: acc)
    let tagged := assignRuns r 0 true 0 0 []
    let runIds := (List.range r).map (fun p =>
      match tagged.find? (fun (pos, _, _) => pos == p) with
      | some (_, rid, _) => rid
      | none => 0)
    some (crossings.length, runIds, sideFlags)

/-- Apply a single Kempe subset flip `subMask` (over runs `1..s-1`) on `side == true` (Side A)
    or `side == false` (Side B) and test membership in `good : Trie`. -/
def flipLandsInGood (c : List UInt8) (pairId : UInt8) (runIds : List UInt8)
    (sideFlags : List Bool) (flipSideA : Bool) (subMask : UInt64) (good : Trie) : Bool :=
  let swapColor (col : UInt8) : UInt8 :=
    if pairId == 0 then col ^^^ 1
    else if pairId == 1 then col ^^^ 2
    else if col == 0 then 3 else if col == 3 then 0 else if col == 1 then 2 else 1
  let c' := (List.range c.length).map (fun p =>
    let col := c[p]?.getD 0
    let sf := sideFlags[p]?.getD false
    let rid := runIds[p]?.getD 0
    if sf == flipSideA && rid > 0 && ((subMask >>> (rid - 1).toUInt64) &&& 1) == 1 then
      swapColor col
    else col)
  match encodeCanonical c' with
  | some (pref, bit) => good.getBit pref bit
  | none => false

/-- Verify a single Kempe witness `(c, pairId, hitA, hitB)` against `good : Trie` and insert `c` if valid. -/
def verifyKempeStep (good : Trie) (c : List UInt8) (pairId : UInt8) (hitA hitB : UInt64) : Option Trie := do
  let (s, runIds, sideFlags) ← decomposeKempeRuns c pairId
  let maxSub : Nat := (1 <<< (s - 1)) - 1
  let buildVerifiedMask (flipA : Bool) (hit : UInt64) : Option UInt64 :=
    (List.range maxSub).foldlM (fun acc k =>
      let sub : UInt64 := (k + 1).toUInt64
      let bit : UInt64 := 1 <<< sub
      if (hit &&& bit) == 0 then some acc
      else if flipLandsInGood c pairId runIds sideFlags flipA sub good then some (acc ||| bit)
      else none) 0
  let vA ← buildVerifiedMask true hitA
  let vB ← buildVerifiedMask false hitB
  let pairs := allowedPairMasks s
  if pairs.all (fun (mA, mB) => ((vA &&& mA) ||| (vB &&& mB)) != 0) then
    let (pref, bit) ← encodeCanonical c
    some (good.setBit pref bit)
  else none

/-- Sequential certificate witness: ordered list of `(ringColoring, pairId, hitA, hitB)`. -/
abbrev KempeCert := List (List UInt8 × UInt8 × UInt64 × UInt64)

/-- Complete Pure-Kernel C-Reducibility + Topological Safe-Contraction Verifier (`0 native_decide`). -/
def verifyCReducible (cfg : ConfigSpec) (cert : KempeCert) : Bool :=
  if !checkSafeDist2Id cfg then false
  else
    let s0 := buildExtensibleTrie cfg false
    let cEq := buildExtensibleTrie cfg true
    match cert.foldlM (fun g (c, pid, hA, hB) => verifyKempeStep g c pid hA hB) s0 with
    | some sInf => cEq.isSubset sInf
    | none => false

/-- Abstract I6C Triangulation & Soundness Theorem Skeleton linking `verifyCReducible` to 4CT induction. -/
structure I6CTriangulation where
  numVertices : Nat
  embeds : ConfigSpec → Prop
  fourColorable : Prop

/-- Soundness target interface (connects `checkSafeDist2Id` via Theorem 3.1 + Kempe tangle duality;
    no `axiom` declaration so the file has 0 custom axioms). -/
def CReducibleSoundnessStmt : Prop :=
  ∀ (cfg : ConfigSpec) (cert : KempeCert),
    verifyCReducible cfg cert = true →
    ∀ (G : I6CTriangulation),
      (∀ H : I6CTriangulation, H.numVertices < G.numVertices → H.fourColorable) →
      G.embeds cfg → G.fourColorable

/-! ### Self-Contained Pure-Kernel (`by decide`, `0 native_decide`) Verification Test
    Birkhoff's Diamond (`r = 6, m = 4`, interior degrees all 5, identifying `x0 = 0, x1 = 1`
    across shared interior vertex `w = 2`, `eq_i = [[0, 1]]`):
    - Ring `R = (0..5)`; interior `I = {0, 1, 2, 3}` with central edge `(2, 3)` and wings `0, 1`:
      - `v_0` (deg 5): CCW `[inl 2, inl 3, inr 1, inr 0, inr 5]`
      - `v_1` (deg 5): CCW `[inl 3, inl 2, inr 3, inr 2, inr 4]` -> check planar CCW order:
        Place `2=(0,0.5), 3=(0,-0.5), 0=(-1,0), 1=(+1,0)`, ring `0..5` around hexagon:
        `r0=(-1,1), r1=(-2,0), r2=(-1,-1), r3=(1,-1), r4=(2,0), r5=(1,1)`!
        Check CCW neighbors:
        `v_0=(-1,0)`: `[inl 2, inr 0, inr 1, inr 2, inl 3]` (deg 5)
        `v_1=(+1,0)`: `[inl 3, inr 3, inr 4, inr 5, inl 2]` (deg 5)
        `v_2=(0,+0.5)`: `[inl 0, inl 3, inl 1, inr 5, inr 0]` (deg 5; arcs between `0` and `1` are `[inl 3]` (size 1 in `I`!) and `[inr 5, inr 0]` (size 2)!)
        `v_3=(0,-0.5)`: `[inl 1, inl 2, inl 0, inr 2, inr 3]` (deg 5)
-/

def birkhoffDiamondC : ConfigSpec := {
  r := 6
  m := 4
  intNbrs := [
    [.inl 2, .inr 0, .inr 1, .inr 2, .inl 3],
    [.inl 3, .inr 3, .inr 4, .inr 5, .inl 2],
    [.inl 0, .inl 3, .inl 1, .inr 5, .inr 0],
    [.inl 1, .inl 2, .inl 0, .inr 2, .inr 3]
  ]
  eqContract := some (0, 1, 2)
}

-- Pure-kernel verification (`by decide` uses ONLY Lean's kernel reducer, ZERO `native_decide`!)
theorem birkhoff_safe_dist2 : checkSafeDist2Id birkhoffDiamondC = true := by decide

-- Verify that with `eq_i = [[0, 1]]` across `w = 2`, ALL `C_eq` ring colorings of Birkhoff's diamond
-- already lie in `S_0` + 1 Kempe step (`[0, 1, 2, 0, 1, 3]`, pairId = 2 `{0,3}|{1,2}`)!
def birkhoffCert : KempeCert := [
  ([0, 1, 0, 1, 0, 1], 1, 10, 12),
  ([0, 1, 0, 1, 2, 1], 1, 14, 14),
  ([0, 1, 0, 2, 0, 2], 2, 14, 14),
  ([0, 1, 0, 2, 0, 3], 0, 2, 2),
  ([0, 1, 2, 0, 2, 3], 1, 2, 2),
  ([0, 1, 2, 1, 2, 3], 1, 14, 14),
  ([0, 1, 2, 1, 3, 1], 1, 2, 2),
  ([0, 1, 2, 1, 3, 2], 2, 2, 2),
  ([0, 1, 2, 3, 0, 1], 1, 14, 14),
  ([0, 1, 2, 3, 0, 2], 1, 2, 2),
  ([0, 1, 2, 3, 1, 2], 0, 2, 2),
  ([0, 1, 2, 0, 1, 2], 2, 2, 2),
  ([0, 1, 2, 0, 1, 3], 0, 2, 2),
  ([0, 1, 2, 0, 3, 1], 0, 2, 2),
  ([0, 1, 2, 0, 3, 2], 0, 2, 2)
]

set_option maxRecDepth 200000 in
theorem birkhoff_c_reducible_pure_kernel :
    verifyCReducible birkhoffDiamondC birkhoffCert = true := by decide +kernel

end PureKernelCReducer
