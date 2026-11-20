import K3SynthExec

/-!
# K3SynthPure79: Pure-Kernel `seedK3` Synthesis & Bit-for-Bit Table Verification (`79 / 79` Atoms)

Executes triangle-gluing and vertex-forgetting frontier synthesis (`evalFast4`), 1-pass boundary
canonicalization (`canonRingPass` + `completePerms`), and MSB radix-trie bitmask accumulation
(`ArcTrie`) across all `79` prime tangles (`6 L + 42 M + 31 R`) inside Lean 4's pure C++ kernel
(`by decide +kernel`, zero `native_decide`, zero `@[extern]`).
-/

namespace K3SynthPure79

open SingleRuleK3 FastTangleExec FastTangleData633 K3SynthExec

inductive KCol4 where | c0 | c1 | c2 | c3
deriving DecidableEq

def kcolToFin : KCol4 → Color4
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

def finToKCol (c : Color4) : KCol4 :=
  if c.val == 0 then .c0
  else if c.val == 1 then .c1
  else if c.val == 2 then .c2
  else .c3

def colNe : KCol4 → KCol4 → Bool
  | .c0, .c0 | .c1, .c1 | .c2, .c2 | .c3, .c3 => false
  | _, _ => true

def otherTwo : KCol4 → KCol4 → Option (KCol4 × KCol4)
  | .c0, .c1 | .c1, .c0 => some (.c2, .c3)
  | .c0, .c2 | .c2, .c0 => some (.c1, .c3)
  | .c0, .c3 | .c3, .c0 => some (.c1, .c2)
  | .c1, .c2 | .c2, .c1 => some (.c0, .c3)
  | .c1, .c3 | .c3, .c1 => some (.c0, .c2)
  | .c2, .c3 | .c3, .c2 => some (.c0, .c1)
  | _, _ => none

inductive FTrie4 where
  | empty : FTrie4
  | node (here : Bool) (c0 c1 c2 c3 : FTrie4) : FTrie4

def ftInsSkip : Nat → FTrie4 → List KCol4 → FTrie4
  | _, .empty, [] => .node true .empty .empty .empty .empty
  | 0, tr, _ :: cs => ftInsSkip 999999 tr cs
  | k + 1, .empty, c :: cs =>
      match c with
      | .c0 => .node false (ftInsSkip k .empty cs) .empty .empty .empty
      | .c1 => .node false .empty (ftInsSkip k .empty cs) .empty .empty
      | .c2 => .node false .empty .empty (ftInsSkip k .empty cs) .empty
      | .c3 => .node false .empty .empty .empty (ftInsSkip k .empty cs)
  | _, .node _ c0 c1 c2 c3, [] => .node true c0 c1 c2 c3
  | k + 1, .node h c0 c1 c2 c3, c :: cs =>
      match c with
      | .c0 => .node h (ftInsSkip k c0 cs) c1 c2 c3
      | .c1 => .node h c0 (ftInsSkip k c1 cs) c2 c3
      | .c2 => .node h c0 c1 (ftInsSkip k c2 cs) c3
      | .c3 => .node h c0 c1 c2 (ftInsSkip k c3 cs)

def revStrict : List KCol4 → List KCol4 → List KCol4
  | [], acc => acc
  | .c0 :: cs, acc => revStrict cs (.c0 :: acc)
  | .c1 :: cs, acc => revStrict cs (.c1 :: acc)
  | .c2 :: cs, acc => revStrict cs (.c2 :: acc)
  | .c3 :: cs, acc => revStrict cs (.c3 :: acc)

def ftToListAux : FTrie4 → List KCol4 → List (List KCol4) → List (List KCol4)
  | .empty, _, acc => acc
  | .node h c0 c1 c2 c3, revPfx, acc =>
      ftToListAux c0 (.c0 :: revPfx)
        (ftToListAux c1 (.c1 :: revPfx)
          (ftToListAux c2 (.c2 :: revPfx)
            (ftToListAux c3 (.c3 :: revPfx)
              (if h then revStrict revPfx [] :: acc else acc))))

def findVarIdx : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | v :: vs, u, idx => if Nat.beq v u then some idx else findVarIdx vs u (idx + 1)

def getAtC : List KCol4 → Nat → KCol4
  | [], _ => .c0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => getAtC cs k

def dropAtVar : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: vs => vs
  | k + 1, v :: vs => v :: dropAtVar k vs

def glueNewW (ia ib : Nat) : List (List KCol4) → List (List KCol4) → List (List KCol4)
  | [], acc => acc
  | st :: rest, acc =>
      match otherTwo (getAtC st ia) (getAtC st ib) with
      | none => glueNewW ia ib rest acc
      | some (d1, d2) => glueNewW ia ib rest ((d2 :: st) :: (d1 :: st) :: acc)

def glueOldW (ia ib iw : Nat) : List (List KCol4) → List (List KCol4) → List (List KCol4)
  | [], acc => acc
  | st :: rest, acc =>
      match getAtC st ia, getAtC st ib, getAtC st iw with
      | ca, cb, cw =>
          if colNe ca cb && colNe ca cw && colNe cb cw then
            glueOldW ia ib iw rest (st :: acc)
          else
            glueOldW ia ib iw rest acc

def forgetInsertAll (ih : Nat) : List (List KCol4) → FTrie4 → FTrie4
  | [], tr => tr
  | st :: rest, tr => forgetInsertAll ih rest (ftInsSkip ih tr st)

def evalFast4 : K3Prog → List Nat × List (List KCol4)
  | .seedK3 u v w =>
      if !Nat.beq u v && !Nat.beq v w && !Nat.beq u w then
        ([w, v, u], [[.c2, .c1, .c0]])
      else ([], [])
  | .glueK3 p a b w =>
      match evalFast4 p with
      | (vars, sts) =>
          match findVarIdx vars a 0, findVarIdx vars b 0 with
          | some ia, some ib =>
              match findVarIdx vars w 0 with
              | some iw => (vars, glueOldW ia ib iw sts [])
              | none    => (w :: vars, glueNewW ia ib sts [])
          | _, _ => ([], [])
  | .forgetVertex p h =>
      match evalFast4 p with
      | (vars, sts) =>
          match findVarIdx vars h 0 with
          | none => (vars, sts)
          | some ih => (dropAtVar ih vars, ftToListAux (forgetInsertAll ih sts .empty) [] [])

inductive ArcTrie where
  | empty : ArcTrie
  | leaf (mask : Nat) : ArcTrie
  | branch (lo hi : ArcTrie) : ArcTrie

def arcTrieOr : Nat → ArcTrie → Nat → Nat → ArcTrie
  | 0, .empty, _, bit => .leaf bit
  | 0, .leaf m, _, bit => .leaf (Nat.lor m bit)
  | 0, .branch l r, _, _ => .branch l r
  | d + 1, .empty, key, bit =>
      if key.testBit d then .branch .empty (arcTrieOr d .empty key bit)
      else .branch (arcTrieOr d .empty key bit) .empty
  | d + 1, .branch l r, key, bit =>
      if key.testBit d then .branch l (arcTrieOr d r key bit)
      else .branch (arcTrieOr d l key bit) r
  | _ + 1, .leaf m, _, bit => .leaf (Nat.lor m bit)

def arcTrieToList : Nat → Nat → ArcTrie → List (Nat × Nat) → List (Nat × Nat)
  | _, _, .empty, acc => acc
  | _, pfx, .leaf m, acc => (pfx, m) :: acc
  | 0, _, .branch _ _, acc => acc
  | d + 1, pfx, .branch l r, acc =>
      arcTrieToList d pfx l (arcTrieToList d (Nat.lor pfx (1 <<< d)) r acc)

def canonRingPass : List Nat → List KCol4 → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat)
  | [], _, _, m0, m1, m2, m3, used, out => (out, m0, m1, m2, m3, used)
  | idx :: rest, st, shift, m0, m1, m2, m3, used, out =>
      match getAtC st idx with
      | .c0 =>
          if Nat.beq m0 4 then
            canonRingPass rest st (shift + 2) used m1 m2 m3 (used + 1) (Nat.lor out (used <<< shift))
          else
            canonRingPass rest st (shift + 2) m0 m1 m2 m3 used (Nat.lor out (m0 <<< shift))
      | .c1 =>
          if Nat.beq m1 4 then
            canonRingPass rest st (shift + 2) m0 used m2 m3 (used + 1) (Nat.lor out (used <<< shift))
          else
            canonRingPass rest st (shift + 2) m0 m1 m2 m3 used (Nat.lor out (m1 <<< shift))
      | .c2 =>
          if Nat.beq m2 4 then
            canonRingPass rest st (shift + 2) m0 m1 used m3 (used + 1) (Nat.lor out (used <<< shift))
          else
            canonRingPass rest st (shift + 2) m0 m1 m2 m3 used (Nat.lor out (m2 <<< shift))
      | .c3 =>
          if Nat.beq m3 4 then
            canonRingPass rest st (shift + 2) m0 m1 m2 used (used + 1) (Nat.lor out (used <<< shift))
          else
            canonRingPass rest st (shift + 2) m0 m1 m2 m3 used (Nat.lor out (m3 <<< shift))

def completePerms (m0 m1 m2 m3 used : Nat) : List (Nat × Nat × Nat × Nat) :=
  if Nat.beq used 4 then [(m0, m1, m2, m3)]
  else if Nat.beq used 3 then
    [(if Nat.beq m0 4 then 3 else m0,
      if Nat.beq m1 4 then 3 else m1,
      if Nat.beq m2 4 then 3 else m2,
      if Nat.beq m3 4 then 3 else m3)]
  else if Nat.beq used 2 then
    if Nat.beq m0 4 then
      if Nat.beq m1 4 then [(2, 3, m2, m3), (3, 2, m2, m3)]
      else if Nat.beq m2 4 then [(2, m1, 3, m3), (3, m1, 2, m3)]
      else [(2, m1, m2, 3), (3, m1, m2, 2)]
    else if Nat.beq m1 4 then
      if Nat.beq m2 4 then [(m0, 2, 3, m3), (m0, 3, 2, m3)]
      else [(m0, 2, m2, 3), (m0, 3, m2, 2)]
    else [(m0, m1, 2, 3), (m0, m1, 3, 2)]
  else
    let perms3 : List (Nat × Nat × Nat) := [(1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)]
    if !Nat.beq m0 4 then perms3.map fun (a,b,c) => (0, a, b, c)
    else if !Nat.beq m1 4 then perms3.map fun (a,b,c) => (a, 0, b, c)
    else if !Nat.beq m2 4 then perms3.map fun (a,b,c) => (a, b, 0, c)
    else perms3.map fun (a,b,c) => (a, b, c, 0)

def appPerm4 (σ : Nat × Nat × Nat × Nat) : KCol4 → Nat
  | .c0 => σ.1 | .c1 => σ.2.1 | .c2 => σ.2.2.1 | .c3 => σ.2.2.2

def orCapPerms (nbits arcCode : Nat) (cu0 cv0 : KCol4) : List (Nat × Nat × Nat × Nat) → ArcTrie → ArcTrie
  | [], tr => tr
  | σ :: rest, tr =>
      orCapPerms nbits arcCode cu0 cv0 rest
        (arcTrieOr nbits tr arcCode (1 <<< (4 * appPerm4 σ cu0 + appPerm4 σ cv0)))

def accumCapStates (nRing nbits iu iv : Nat) (rIdxs : List Nat) : List (List KCol4) → ArcTrie → ArcTrie
  | [], tr => tr
  | st :: rest, tr =>
      match canonRingPass rIdxs st 0 4 4 4 4 0 0 with
      | (arcCode, m0, m1, m2, m3, used) =>
          if isProperOpenArc nRing arcCode then
            accumCapStates nRing nbits iu iv rIdxs rest
              (orCapPerms nbits arcCode (getAtC st iu) (getAtC st iv) (completePerms m0 m1 m2 m3 used) tr)
          else
            accumCapStates nRing nbits iu iv rIdxs rest tr

def mapVarIdxs (vars : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => (findVarIdx vars v 0).getD 999 :: mapVarIdxs vars vs

def synthCapFast (nRing : Nat) (pts : List Nat) (p : K3Prog) : List (Nat × Nat) :=
  match evalFast4 p with
  | (vars, sts) =>
      match mapVarIdxs vars pts with
      | iu :: iv :: rIdxs =>
          arcTrieToList (2 * nRing) 0 (accumCapStates nRing (2 * nRing) iu iv rIdxs sts .empty) []
      | _ => []

def orBimodPerms (nbits arcCode : Nat) (cu1 cv1 cu2 cv2 : KCol4) :
    List (Nat × Nat × Nat × Nat) → ArcTrie → ArcTrie
  | [], tr => tr
  | σ :: rest, tr =>
      orBimodPerms nbits arcCode cu1 cv1 cu2 cv2 rest
        (arcTrieOr nbits tr arcCode
          (1 <<< (16 * (4 * appPerm4 σ cu1 + appPerm4 σ cv1) + (4 * appPerm4 σ cu2 + appPerm4 σ cv2))))

def accumBimodStates (nTop nBot nbits iu1 iv1 iu2 iv2 : Nat) (rIdxs : List Nat) :
    List (List KCol4) → ArcTrie → ArcTrie
  | [], tr => tr
  | st :: rest, tr =>
      match canonRingPass rIdxs st 0 4 4 4 4 0 0 with
      | (arcCode, m0, m1, m2, m3, used) =>
          if isProperBimodPair nTop nBot arcCode then
            accumBimodStates nTop nBot nbits iu1 iv1 iu2 iv2 rIdxs rest
              (orBimodPerms nbits arcCode (getAtC st iu1) (getAtC st iv1) (getAtC st iu2) (getAtC st iv2)
                (completePerms m0 m1 m2 m3 used) tr)
          else
            accumBimodStates nTop nBot nbits iu1 iv1 iu2 iv2 rIdxs rest tr

def decodeRow16List (m256 : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (m256 % 65536) :: decodeRow16List (m256 >>> 16) k

def synthBimodFast (nTop nBot : Nat) (pts : List Nat) (p : K3Prog) : List (Nat × List Nat) :=
  match evalFast4 p with
  | (vars, sts) =>
      match mapVarIdxs vars pts with
      | iu1 :: iv1 :: iu2 :: iv2 :: rIdxs =>
          (arcTrieToList (2 * (nTop + nBot)) 0
            (accumBimodStates nTop nBot (2 * (nTop + nBot)) iu1 iv1 iu2 iv2 rIdxs sts .empty) []).map
            fun (k, m256) => (k, decodeRow16List m256 16)
      | _ => []

def checkCapsLM : List (Array Nat × K3Prog) → List CapAtomSpec → Bool
  | [], [] => true
  | (pts, p) :: ps, C :: Cs =>
      startsFromSeedK3 p && (synthCapFast C.nRing pts.toList p == C.canonTable.toList) &&
      checkCapsLM ps Cs
  | _, _ => false

def checkBimodsM : List (Array Nat × K3Prog) → List BimodAtomSpec → Bool
  | [], [] => true
  | (pts, p) :: ps, M :: Ms =>
      startsFromSeedK3 p &&
      (synthBimodFast M.nTop M.nBot pts.toList p == (M.canonTable.toList.map fun (k, r) => (k, r.toList))) &&
      checkBimodsM ps Ms
  | _, _ => false

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 200000000 in
theorem capsL6_synth_ok :
    checkCapsLM capsL_progs.toList dict79Exec.capsL.toList = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 200000000 in
theorem bimods42_synth_ok :
    checkBimodsM bimods79_progs.toList dict79Exec.bimods.toList = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 200000000 in
theorem capsR31_synth_ok :
    checkCapsLM capsR_progs.toList dict79Exec.capsR.toList = true := by decide +kernel

end K3SynthPure79
