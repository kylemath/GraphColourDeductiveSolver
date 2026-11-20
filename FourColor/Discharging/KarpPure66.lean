import DischargingPure
import SphericalKirchhoffKarp
import DischargingData633

/-!
# KarpPure66: Pure-Kernel Verification of the 66-Rule 3-Gram Karp Ceiling

Proves `checkKarpPure DischargingExec.rules66.toList = true` inside Lean 4's pure
definitional kernel (`by decide +kernel`, zero `native_decide`, zero bitmasks).
-/

namespace KarpPure66

open DischargingExec DischargingPure

set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000

def sumWeightsNat : List (Nat × List Cond) → Nat → Nat
  | [], acc => acc
  | (w, _) :: rest, acc => sumWeightsNat rest (acc + w)

def condAllowsVal (vc val : Nat) : List Cond → Bool
  | [] => true
  | cd :: rest =>
      if Nat.beq cd.varCode vc then
        if Nat.ble cd.lo val && Nat.ble val cd.hi then condAllowsVal vc val rest
        else false
      else
        condAllowsVal vc val rest

def filterKarpAt (vc val : Nat) : List (Nat × List Cond) → List (Nat × List Cond)
  | [] => []
  | p :: rest =>
      if condAllowsVal vc val p.2 then p :: filterKarpAt vc val rest
      else filterKarpAt vc val rest

def exceedsCapFast (cap : Nat) : List (Nat × List Cond) → List Nat → Bool
  | ps, [] => !Nat.ble (sumWeightsNat ps 0) cap
  | ps, vc :: rest =>
      if Nat.ble (sumWeightsNat ps 0) cap then false
      else
        exceedsCapFast cap (filterKarpAt vc 5 ps) rest ||
        exceedsCapFast cap (filterKarpAt vc 6 ps) rest ||
        exceedsCapFast cap (filterKarpAt vc 7 ps) rest ||
        exceedsCapFast cap (filterKarpAt vc 8 ps) rest ||
        exceedsCapFast cap (filterKarpAt vc 9 ps) rest

def insertVarFast (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.beq x y then y :: ys else y :: insertVarFast x ys

def collectVarsFast : List (Nat × List Cond) → List Nat → List Nat
  | [], acc => acc
  | (_, cs) :: rest, acc =>
      collectVarsFast rest (cs.foldl (fun a cd => insertVarFast cd.varCode a) acc)

def buildPosSectorFast (link : List Nat) : List Part3B → List (Nat × List Cond)
  | [] => []
  | p :: ps =>
      match fitRulePure 10 link false 2 p with
      | none => buildPosSectorFast link ps
      | some cs =>
          if p.weight > 0 then (p.weight.toNat, cs) :: buildPosSectorFast link ps
          else buildPosSectorFast link ps

def hasNoNegRules : List Part3B → Bool
  | [] => true
  | p :: ps => decide (0 < p.weight) && hasNoNegRules ps

def cp3Nat (b c dd : Nat) : Nat :=
  let beta5 (x : Nat) : Nat := if Nat.beq x 0 then 2 else if Nat.beq x 1 then 1 else 0
  let beta6 (x : Nat) : Nat := if Nat.beq x 0 then 3 else if Nat.beq x 1 then 2 else 0
  if Nat.beq c 0 then 2 + beta5 b + beta5 dd
  else if Nat.beq c 1 then beta6 b + beta6 dd
  else if Nat.beq c 2 then
    if Nat.ble b 1 && Nat.ble dd 1 then beta6 b + beta6 dd
    else if (Nat.beq b 0 && Nat.beq dd 2) || (Nat.beq b 2 && Nat.beq dd 0) then 3
    else if Nat.ble b 1 || Nat.ble dd 1 then 2
    else 0
  else if Nat.beq c 3 then
    if Nat.beq b 0 && Nat.beq dd 0 then 4 else 0
  else 0

def runKarp5Gram (cap : Nat) : List (Nat × List Cond) → Bool
  | [] => true
  | p :: ps => !exceedsCapFast cap (p :: ps) (collectVarsFast (p :: ps) [])

def checkKarpPure (ps : List Part3B) : Bool :=
  hasNoNegRules ps &&
  [0, 1, 2, 3, 4].all fun a =>
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
  [0, 1, 2, 3, 4].all fun e =>
    runKarp5Gram (cp3Nat b c dd)
      (buildPosSectorFast [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] ps)

theorem karp_pure_kernel_ok :
    checkKarpPure rules66.toList = true := by decide +kernel

end KarpPure66
