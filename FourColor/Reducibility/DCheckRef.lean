import DCheck
/-!
# DCheckRef: Inner Loop Primitives of the Kempe Closure Checker
-/
namespace DCheck.Ref

def mkIndex (ks : Array Nat) : Std.HashMap Nat Nat := Id.run do
  let mut index : Std.HashMap Nat Nat := {}
  for i in [0:ks.size] do
    index := index.insert ks[i]! i
  return index

def mkT (r k th : Nat) : Array Nat := Id.run do
  let mut T : Array Nat := #[]
  for v in [0:r] do
    let x := col k v ^^^ col k ((v + 1) % r)
    if x != 0 && x != th then T := T.push v
  return T

def mkRm (r n th : Nat) (arcOf lab : Array Nat) : Array Nat := Id.run do
  let mut rm : Array Nat := Array.replicate (n / 2 + 1) 0
  for v in [0:r] do
    let g := lab[arcOf[v]!]!
    rm := rm.set! g (rm[g]! ||| (th <<< (2 * v)))
  return rm

def xorSel (k n s : Nat) (rm : Array Nat) : Nat := Id.run do
  let mut k2 := k
  for b in [0:n / 2] do
    if (s >>> b) % 2 == 1 then k2 := k2 ^^^ rm[b + 1]!
  return k2

def satLoop (r n k : Nat) (index : Std.HashMap Nat Nat) (good : Array Bool) (rm : Array Nat) :
    Bool := Id.run do
  let mut sat := false
  for s in [1:(1 <<< (n / 2))] do
    let k2 := xorSel k n s rm
    match index[canon r k2]? with
    | some j =>
      if good[j]! then
        sat := true
        break
    | none => pure ()
  return sat

def ptrLoop (r n k th : Nat) (index : Std.HashMap Nat Nat) (good : Array Bool)
    (arcOf : Array Nat) (mats : Array (Array Nat)) (pi : Nat) : Nat := Id.run do
  let mut ptr := pi
  for _ in [0:mats.size] do
    if ptr < mats.size then
      let lab := mats[ptr]!
      let rm := mkRm r n th arcOf lab
      let sat := satLoop r n k index good rm
      if sat then ptr := ptr + 1 else break
    else
      break
  return ptr

end DCheck.Ref
