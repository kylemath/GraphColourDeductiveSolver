import Std.Data.HashMap
/-!
# DCheck: Ring Colourings, Canonicalisation, Backtracking, and Non-Crossing Matchings

Core executable primitives shared across the D- and C-reducibility soundness proofs.
-/
namespace DCheck

structure Conf where
  name : String
  r : Nat
  m : Nat
  /-- ring neighbours (positions `0..r-1`) of each interior vertex -/
  ringAdj : Array (Array Nat)
  /-- interior neighbours (`0..m-1`) of each interior vertex -/
  intAdj : Array (Array Nat)
  rsstExt : Nat := 0
  rsstContract : Nat := 0
deriving Inhabited, Repr

@[inline] def col (k i : Nat) : Nat := (k >>> (2 * i)) % 4

/-- Rename colours in order of first appearance. -/
def canon (r k : Nat) : Nat := Id.run do
  let mut mp : Array Nat := #[4, 4, 4, 4]
  let mut nxt := 0
  let mut out := 0
  for i in [0:r] do
    let c := col k i
    let d := mp[c]!
    if d == 4 then
      mp := mp.set! c nxt
      out := out ||| (nxt <<< (2 * i))
      nxt := nxt + 1
    else
      out := out ||| (d <<< (2 * i))
  return out

/-- All canonical proper colourings of the `r`-ring (`r ≥ 2`). -/
def ringColourings (r : Nat) : Array Nat := Id.run do
  let mut cur : Array (Nat × Nat) := #[(0, 1)]
  for i in [1:r] do
    let mut nxt : Array (Nat × Nat) := #[]
    for (k, used) in cur do
      for c in [0:(min 4 (used + 1))] do
        if c != col k (i - 1) && (i + 1 != r || c != col k 0) then
          nxt := nxt.push (k ||| (c <<< (2 * i)), if c == used then used + 1 else used)
    cur := nxt
  return cur.map (·.1)

/-- Backtracking: interior vertices `a = cols.size, …` get colours avoiding ring colours of `k`
and the colours of earlier interior neighbours. Fuel = number of vertices still to colour. -/
def extAux (cf : Conf) (k : Nat) : Nat → Array Nat → Bool
  | 0, _ => true
  | f + 1, cols =>
    let a := cols.size
    let ra := cf.ringAdj[a]!
    let ia := cf.intAdj[a]!
    [0, 1, 2, 3].any fun x =>
      ra.all (fun t => col k t != x) && ia.all (fun b => b ≥ a || cols[b]! != x) &&
      extAux cf k f (cols.push x)

def extendsQ (cf : Conf) (k : Nat) : Bool := extAux cf k cf.m #[]

/-- Non-crossing perfect matchings of the points `pts` (in cyclic order); fuel = length. -/
def ncm : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ => []
  | f + 1, a :: rest =>
    (List.range rest.length).flatMap fun j =>
      if j % 2 == 0 then
        (ncm f (rest.take j)).flatMap fun m1 =>
          (ncm f (rest.drop (j + 1))).map fun m2 => (a, rest[j]!) :: m1 ++ m2
      else []

/-- Whether arcs `i` and `j` lie on the same side of every chord `(s, t) ∈ M`. -/
def sameFaceArcB (M : List (Nat × Nat)) (i j : Nat) : Bool :=
  M.all fun st => decide (st.1 ≤ i ∧ i < st.2) == decide (st.1 ≤ j ∧ j < st.2)

/-- First-appearance index of `j`'s face among representative arcs `rs`. -/
def faceIdx (M : List (Nat × Nat)) (j : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => if sameFaceArcB M r j then 0 else faceIdx M j rs + 1

/-- Representatives of distinct faces among arcs `0 .. k - 1`, in order of first appearance. -/
def faceReps (M : List (Nat × Nat)) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let rs := faceReps M k
    if rs.any (fun r => sameFaceArcB M r k) then rs else rs ++ [k]

/-- Region label (`0..p`, region of arc 0 is 0) of each of the `n = 2p` arcs. -/
def arcRegions (n : Nat) (M : List (Nat × Nat)) : Array Nat :=
  let rs := faceReps M n
  (Array.range n).map fun j => faceIdx M j rs

/-- The matching table for `p < N` (`p` = half the number of transitions). -/
def matchTableN (N : Nat) : Array (Array (Array Nat)) :=
  (Array.range N).map fun p =>
    ((ncm (2 * p) (List.range (2 * p))).map (arcRegions (2 * p))).toArray

end DCheck

namespace DCheck18
abbrev Conf := DCheck.Conf
abbrev col := DCheck.col
abbrev extAux := DCheck.extAux
abbrev extendsQ := DCheck.extendsQ
end DCheck18

namespace DCheck
abbrev Conf.of18 (cf : DCheck18.Conf) : Conf := cf

theorem extAux18_eq (cf : DCheck18.Conf) (k : Nat) (f : Nat) (cols : Array Nat) :
    DCheck18.extAux cf k f cols = DCheck.extAux (Conf.of18 cf) k f cols := rfl

theorem extendsQ18_eq (cf : DCheck18.Conf) :
    DCheck18.extendsQ cf = DCheck.extendsQ (Conf.of18 cf) := rfl
end DCheck
