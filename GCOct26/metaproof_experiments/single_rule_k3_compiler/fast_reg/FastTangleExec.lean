import Std.Data.HashMap

/-!
# FastTangleExec: Pure `Std.Data.HashMap`-Only Computational Tangle & Kempe Engine

Contains verbatim copies of the pure computational definitions from `DCheck`, `DCheck18`,
`DCheckRef`, `DCheckT`, `DCheckRefT`, `DCheck.R2`, `CGlue`, `CGlueM`, and `TangleCore`,
with **zero** Mathlib imports so that `lean -c` + `clang -O2 -shared` compiles the entire
engine into a native ARM64 `.dylib` for `--load-dynlib` execution.
-/

namespace FastTangleExec

/-! ## 1. Configuration & `DCheck` / `DCheckRefT` Core -/

structure Conf where
  name : String
  r : Nat
  m : Nat
  ringAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  rsstExt : Nat := 0
  rsstContract : Nat := 0
deriving Inhabited, Repr

@[inline] def col (k i : Nat) : Nat := (k >>> (2 * i)) % 4

@[inline] def shlFast (x s : Nat) : Nat :=
  if x < 16 && s < 48 then (x.toUInt64 <<< s.toUInt64).toNat
  else x <<< s

def code (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => code f t ||| shlFast (f t) (2 * t)

def canonLoop (k : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, out => out
  | fuel + 1, i, m0, m1, m2, m3, nxt, out =>
      let c := col k i
      let d := if c == 0 then m0 else if c == 1 then m1 else if c == 2 then m2 else m3
      if d == 4 then
        let m0' := if c == 0 then nxt else m0
        let m1' := if c == 1 then nxt else m1
        let m2' := if c == 2 then nxt else m2
        let m3' := if c == 3 then nxt else m3
        canonLoop k fuel (i + 1) m0' m1' m2' m3' (nxt + 1) (out ||| shlFast nxt (2 * i))
      else
        canonLoop k fuel (i + 1) m0 m1 m2 m3 nxt (out ||| shlFast d (2 * i))

@[inline] def canon (r k : Nat) : Nat :=
  canonLoop k r 0 4 4 4 4 0 0

def ringColourings (r : Nat) : Array Nat := Id.run do
  let mut cur : Array (Nat × Nat) := #[(0, 1)]
  for i in [1:r] do
    let mut nxt : Array (Nat × Nat) := #[]
    for (k, used) in cur do
      for c in [0:(min 4 (used + 1))] do
        if c != col k (i - 1) && (i + 1 != r || c != col k 0) then
          nxt := nxt.push (k ||| shlFast c (2 * i), if c == used then used + 1 else used)
    cur := nxt
  return cur.map (·.1)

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

def extCAux (cf : Conf) (eqR : List (Nat × Nat)) (eqI : List (Nat × Nat)) (k : Nat) :
    Nat → Array Nat → Bool
  | 0, _ => true
  | f + 1, cols =>
    let a := cols.size
    [0, 1, 2, 3].any fun x =>
      (cf.ringAdj[a]!).all (fun t => if eqR.contains (t, a) then col k t == x else col k t != x) &&
      (cf.intAdj[a]!).all (fun b => b >= a || (if eqI.contains (b, a) || eqI.contains (a, b) then cols[b]! == x else cols[b]! != x)) &&
      extCAux cf eqR eqI k f (cols.push x)

def ncm : Nat → List Nat → List (List (Nat × Nat))
  | _, [] => [[]]
  | 0, _ => []
  | f + 1, a :: rest =>
    (List.range rest.length).flatMap fun j =>
      if j % 2 == 0 then
        (ncm f (rest.take j)).flatMap fun m1 =>
          (ncm f (rest.drop (j + 1))).map fun m2 => (a, rest[j]!) :: m1 ++ m2
      else []

def arcRegions (n : Nat) (M : List (Nat × Nat)) : Array Nat := Id.run do
  let mut lab : Array Nat := Array.range n
  for (s, t) in M do
    let i := min s t
    let j := max s t
    for (x, y) in [((i + n - 1) % n, j), (i, (j + n - 1) % n)] do
      let lx := lab[x]!
      let ly := lab[y]!
      lab := lab.map fun l => if l == ly then lx else l
  let mut mp : Array Nat := Array.replicate n n
  let mut nxt := 0
  let mut out : Array Nat := #[]
  for j in [0:n] do
    let l := lab[j]!
    if mp[l]! == n then
      mp := mp.set! l nxt
      nxt := nxt + 1
    out := out.push mp[l]!
  return out

def matchTableN (N : Nat) : Array (Array (Array Nat)) :=
  (Array.range N).map fun p =>
    ((ncm (2 * p) (List.range (2 * p))).map (arcRegions (2 * p))).toArray

structure Result where
  classes : Nat
  ext : Nat
  reached : Nat
  depth : Nat
deriving Repr, DecidableEq

def runT (mt : Array (Array (Array Nat))) (cf : Conf) : Result := Id.run do
  let r := cf.r
  let ks := ringColourings r
  let N := ks.size
  let mut index : Std.HashMap Nat Nat := {}
  for i in [0:N] do
    index := index.insert ks[i]! i
  let mut good : Array Bool := ks.map (extendsQ cf)
  let ext := (good.filter id).size
  let mut reached := ext
  let dead := 1000000
  let mut prog : Array Nat := Array.replicate (3 * N) 0
  let mut depth := 0
  for _ in [0:N + 1] do
    let mut new : Array Nat := #[]
    for i in [0:N] do
      if good[i]! then continue
      let k := ks[i]!
      let mut done := false
      for th in [1:4] do
        if done then break
        let pi := prog[3 * i + th - 1]!
        if pi == dead then continue
        let mut T : Array Nat := #[]
        for v in [0:r] do
          let x := col k v ^^^ col k ((v + 1) % r)
          if x != 0 && x != th then T := T.push v
        let n := T.size
        if n == 0 then
          prog := prog.set! (3 * i + th - 1) dead
          continue
        let arcOf : Array Nat := (Array.range r).map fun v =>
          ((T.filter (· < v)).size + n - 1) % n
        let mats := mt[n / 2]!
        let mut ptr := pi
        let mut stuck := false
        while ptr < mats.size && !stuck do
          let lab := mats[ptr]!
          let mut rm : Array Nat := Array.replicate (n / 2 + 1) 0
          for v in [0:r] do
            let g := lab[arcOf[v]!]!
            rm := rm.set! g (rm[g]! ||| (th <<< (2 * v)))
          let mut sat := false
          for s in [1:(1 <<< (n / 2))] do
            let mut k2 := k
            for b in [0:n / 2] do
              if (s >>> b) % 2 == 1 then k2 := k2 ^^^ rm[b + 1]!
            match index[canon r k2]? with
            | some j =>
              if good[j]! then
                sat := true
                break
            | none => pure ()
          if sat then ptr := ptr + 1 else stuck := true
        prog := prog.set! (3 * i + th - 1) ptr
        if ptr == mats.size then done := true
      if done then new := new.push i
    if new.isEmpty then break
    for i in new do good := good.set! i true
    reached := reached + new.size
    depth := depth + 1
  return { classes := N, ext := ext, reached := reached, depth := depth }

def dReducibleT (mt : Array (Array (Array Nat))) (cf : Conf) : Bool :=
  let res := runT mt cf
  res.reached == res.classes

namespace Ref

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

def mkArc (r : Nat) (T : Array Nat) : Array Nat :=
  (Array.range r).map fun v => ((T.filter (· < v)).size + T.size - 1) % T.size

def mkRm (r n th : Nat) (arcOf lab : Array Nat) : Array Nat := Id.run do
  let mut rm : Array Nat := Array.replicate (n / 2 + 1) 0
  for v in [0:r] do
    let g := lab[arcOf[v]!]!
    rm := rm.set! g (rm[g]! ||| shlFast th (2 * v))
  return rm

def xorSel (k n s : Nat) (rm : Array Nat) : Nat := Id.run do
  let mut k2 := k
  for b in [0:n / 2] do
    if (s >>> b) % 2 == 1 then k2 := k2 ^^^ rm[b + 1]!
  return k2

def satLoop (r n k : Nat) (index : Std.HashMap Nat Nat) (good : Array Bool) (rm : Array Nat) :
    Bool := Id.run do
  let mut sat := false
  for s in [1:(shlFast 1 (n / 2))] do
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
  let mut stuck := false
  while ptr < mats.size && !stuck do
    let lab := mats[ptr]!
    let rm := mkRm r n th arcOf lab
    let sat := satLoop r n k index good rm
    if sat then ptr := ptr + 1 else stuck := true
  return ptr

def thLoopT (mt : Array (Array (Array Nat))) (r i k : Nat) (index : Std.HashMap Nat Nat)
    (good : Array Bool) (prog : Array Nat) : Array Nat × Bool := Id.run do
  let dead := 1000000
  let mut prog := prog
  let mut done := false
  for th in [1:4] do
    if done then break
    let pi := prog[3 * i + th - 1]!
    if pi == dead then continue
    let T := mkT r k th
    let n := T.size
    if n == 0 then
      prog := prog.set! (3 * i + th - 1) dead
      continue
    let arcOf := (Array.range r).map fun v => ((T.filter (· < v)).size + n - 1) % n
    let mats := mt[n / 2]!
    let ptr := ptrLoop r n k th index good arcOf mats pi
    prog := prog.set! (3 * i + th - 1) ptr
    if ptr == mats.size then done := true
  return (prog, done)

def iLoopT (mt : Array (Array (Array Nat))) (r : Nat) (ks : Array Nat)
    (index : Std.HashMap Nat Nat) (good : Array Bool) (prog : Array Nat) :
    Array Nat × Array Nat := Id.run do
  let mut prog := prog
  let mut new : Array Nat := #[]
  for i in [0:ks.size] do
    if good[i]! then continue
    let k := ks[i]!
    let (prog', done) := thLoopT mt r i k index good prog
    prog := prog'
    if done then new := new.push i
  return (prog, new)

def setLoop (new : Array Nat) (good : Array Bool) : Array Bool := Id.run do
  let mut good := good
  for i in new do good := good.set! i true
  return good

end Ref

/-! ## 2. `CGlue` & `CGlueM` Decidable Admissibility and Fold-Safety Checkers -/

def admissibleX (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let L : Nat → Nat := fun i => lbl.getD i 0
  decide (1 ≤ eqR.length + eqI.length) && decide (eqR.length + eqI.length ≤ 4) &&
  decide (lbl.length = cf.m + cf.r) &&
  eqR.all (fun p => decide (p.2 < cf.m) && (cf.ringAdj[p.2]!).contains p.1) &&
  eqI.all (fun p => decide (p.2 < cf.m) && decide (p.1 < cf.m) && (cf.intAdj[p.2]!).contains p.1) &&
  (List.range cf.m).all (fun a =>
    (cf.ringAdj[a]!).all (fun t => decide (t < cf.r) &&
      (if eqR.contains (t, a) then L a == L (cf.m + t) else L a != L (cf.m + t))) &&
    (cf.intAdj[a]!).all (fun b => decide (b < cf.m) &&
      (if eqI.contains (b, a) || eqI.contains (a, b) then L a == L b else L a != L b))) &&
  (List.range cf.r).all (fun s => (List.range cf.r).all (fun t =>
    s == t || L (cf.m + s) != L (cf.m + t)))

def admissibleXM (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let L : Nat → Nat := fun i => lbl.getD i 0
  decide (1 ≤ eqR.length + eqI.length) && decide (eqR.length + eqI.length ≤ 4) &&
  decide (lbl.length = cf.m + cf.r) &&
  eqR.all (fun p => decide (p.2 < cf.m) && (cf.ringAdj[p.2]!).contains p.1) &&
  eqI.all (fun p => decide (p.2 < cf.m) && decide (p.1 < cf.m) && (cf.intAdj[p.2]!).contains p.1) &&
  (List.range cf.m).all (fun a =>
    (cf.ringAdj[a]!).all (fun t => decide (t < cf.r) &&
      (if eqR.contains (t, a) then L a == L (cf.m + t) else L a != L (cf.m + t))) &&
    (cf.intAdj[a]!).all (fun b => decide (b < cf.m) &&
      (if eqI.contains (b, a) || eqI.contains (a, b) then L a == L b else L a != L b)))

def touchedB (eqR : List (Nat × Nat)) (t : Nat) : Bool := eqR.any (fun p => p.1 == t)

def exclB (cf : Conf) (p q : Nat) : Bool :=
  q == (p + 1) % cf.r || p == (q + 1) % cf.r ||
  (List.range cf.m).any (fun c => decide (p ∈ cf.ringAdj[c]!) &&
    (decide (q ∈ cf.ringAdj[c]!) ||
      (cf.intAdj[c]!).toList.any (fun a => decide (a < cf.m) && decide (q ∈ cf.ringAdj[a]!))))

def cycCertB (cf : Conf) (p q : Nat) (path : List Nat) (j : Nat) : Bool :=
  decide (2 ≤ path.length) && decide (path.length ≤ 4) && decide (path.Pairwise (· ≠ ·)) &&
  path.all (fun i => decide (i < cf.m)) &&
  decide (p ∈ cf.ringAdj[path.getD 0 0]!) && decide (q ∈ cf.ringAdj[path.getD (path.length - 1) 0]!) &&
  (List.range (path.length - 1)).all (fun i => decide (path.getD (i + 1) 0 ∈ cf.intAdj[path.getD i 0]!)) &&
  decide (j + 1 < path.length) &&
  (cf.ringAdj[path.getD j 0]!).toList.all (fun s => !decide (s ∈ cf.ringAdj[path.getD (j + 1) 0]!)) &&
  (cf.intAdj[path.getD j 0]!).toList.all (fun e => !decide (e ∈ cf.intAdj[path.getD (j + 1) 0]!) ||
    (!decide (e ∈ path) && (decide (path.length < 4) ||
      (cf.intAdj[e]!).toList.any (fun f => decide (f < cf.m) && !decide (f ∈ path)))))

def extendP (cf : Conf) (ps : List (List Nat)) : List (List Nat) :=
  ps.flatMap (fun p => (cf.intAdj[p.getLast!]!).toList.map (fun x => p ++ [x]))

def candP (cf : Conf) : List (List Nat) :=
  let p1 := (List.range cf.m).map (fun c => [c])
  let p2 := extendP cf p1
  let p3 := extendP cf p2
  p2 ++ p3 ++ extendP cf p3

def cycEx (cf : Conf) (p q : Nat) : Bool :=
  (candP cf).any (fun path => (List.range 3).any (fun j => cycCertB cf p q path j))

def foldSafeX (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  let L : Nat → Nat := fun i => lbl.getD i 0
  (List.range cf.m).all (fun a =>
    (cf.ringAdj[a]!).all (fun s => eqR.contains (s, a) ||
      (List.range cf.r).all (fun t =>
        !touchedB eqR t || L (cf.m + t) != L a || s == t || exclB cf s t || cycEx cf s t)) &&
    (cf.intAdj[a]!).all (fun b => eqI.contains (b, a) || eqI.contains (a, b) ||
      (List.range cf.r).all (fun t => (List.range cf.r).all (fun t' =>
        !touchedB eqR t || !touchedB eqR t' || L (cf.m + t) != L a || L (cf.m + t') != L b ||
          t == t' || exclB cf t t' || cycEx cf t t'))))

def checkSym (cf : Conf) : Bool :=
  (List.range cf.m).all fun a =>
    (List.range cf.m).all fun b =>
      !decide (b ∈ cf.intAdj[a]!) || decide (a ∈ cf.intAdj[b]!)

def checkLoop (cf : Conf) : Bool :=
  (List.range cf.m).all fun a => !decide (a ∈ cf.intAdj[a]!)

def checkRR (cf : Conf) : Bool :=
  (List.range cf.m).all fun a => (cf.ringAdj[a]!).all (· < cf.r)

/-! ## 3. `TangleCore` Pure Computational Engine -/

abbrev Col4 := Fin 4

def fin4List : List Col4 := [0, 1, 2, 3]

structure Perm4 where
  f0 : Col4
  f1 : Col4
  f2 : Col4
  f3 : Col4
deriving DecidableEq, Repr, Inhabited

namespace Perm4

@[inline] def app (p : Perm4) (c : Col4) : Col4 :=
  match c.val with
  | 0 => p.f0
  | 1 => p.f1
  | 2 => p.f2
  | _ => p.f3

def isBij (p : Perm4) : Bool :=
  (p.f0 != p.f1) && (p.f0 != p.f2) && (p.f0 != p.f3) &&
  (p.f1 != p.f2) && (p.f1 != p.f3) && (p.f2 != p.f3)

@[inline] def invAt (p : Perm4) (y : Col4) : Col4 :=
  if p.f0 == y then 0
  else if p.f1 == y then 1
  else if p.f2 == y then 2
  else 3

def inv (p : Perm4) : Perm4 :=
  ⟨p.invAt 0, p.invAt 1, p.invAt 2, p.invAt 3⟩

def fin4All (pred : Col4 → Bool) : Bool :=
  pred 0 && pred 1 && pred 2 && pred 3

end Perm4

structure Map4 where
  m0 : Fin 5
  m1 : Fin 5
  m2 : Fin 5
  m3 : Fin 5
deriving DecidableEq, Repr

namespace Map4

def init : Map4 := ⟨4, 4, 4, 4⟩

@[inline] def get (mp : Map4) (c : Col4) : Fin 5 :=
  match c.val with
  | 0 => mp.m0 | 1 => mp.m1 | 2 => mp.m2 | _ => mp.m3

@[inline] def set (mp : Map4) (c : Col4) (v : Fin 5) : Map4 :=
  match c.val with
  | 0 => { mp with m0 := v }
  | 1 => { mp with m1 := v }
  | 2 => { mp with m2 := v }
  | _ => { mp with m3 := v }

@[inline] def step (mp : Map4) (u : Fin 5) (c : Col4) : Map4 × Fin 5 × Col4 :=
  let cur := mp.get c
  if h : cur.val < 4 then
    (mp, u, ⟨cur.val, h⟩)
  else
    let d : Col4 := ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩
    let u' : Fin 5 := ⟨min 4 (u.val + 1), by omega⟩
    (mp.set c ⟨d.val, by omega⟩, u', d)

def complete (mp : Map4) (u : Fin 5) : Perm4 :=
  let (mp1, u1, d0) := step mp u 0
  let (mp2, u2, d1) := step mp1 u1 1
  let (mp3, u3, d2) := step mp2 u2 2
  let (_, _, d3) := step mp3 u3 3
  ⟨d0, d1, d2, d3⟩

end Map4

@[inline] def colFin (k i : Nat) : Col4 :=
  ⟨col k i, Nat.mod_lt _ (by decide)⟩

def allCanonArcsAux : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, acc => [acc]
  | fuel + 1, pos, used, acc =>
      (List.range (min 4 (used + 1))).flatMap fun d =>
        allCanonArcsAux fuel (pos + 1) (if d == used then used + 1 else used) (acc ||| shlFast d (2 * pos))

def allCanonArcs (n : Nat) : List Nat :=
  allCanonArcsAux n 0 0 0

def canonPermAux (w : Nat) : Nat → Nat → Map4 → Fin 5 → Nat → Nat × Perm4
  | 0, _, mp, u, acc => (acc, mp.complete u)
  | fuel + 1, pos, mp, u, acc =>
      let (mp', u', d) := mp.step u (colFin w pos)
      canonPermAux w fuel (pos + 1) mp' u' (acc ||| shlFast d.val (2 * pos))

@[inline] def canonPermCode (n w : Nat) : Nat × Perm4 :=
  canonPermAux w n 0 Map4.init 0 0

def revCode (n w : Nat) : Nat :=
  code (fun t => col w (n - 1 - t)) n

def sliceCode (len : Nat) (rmap : Nat → Nat) (k : Nat) : Nat :=
  code (fun s => col k (rmap s)) len

def pairArcCode (nTop nBot topCode botCode : Nat) : Nat :=
  code (fun s => if s < nTop then col topCode s else col botCode (s - nTop)) (nTop + nBot)

def bsearchAux {α : Type} (tbl : Array (Nat × α)) (key : Nat) : Nat → Nat → Nat → Option (Fin tbl.size × α)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
      if hle : lo < hi then
        if hmid : (lo + hi) / 2 < tbl.size then
          let entry := tbl[(lo + hi) / 2]
          if entry.1 == key then
            some (⟨(lo + hi) / 2, hmid⟩, entry.2)
          else if entry.1 < key then
            bsearchAux tbl key fuel ((lo + hi) / 2 + 1) hi
          else
            bsearchAux tbl key fuel lo ((lo + hi) / 2)
        else
          none
      else
        none

@[inline] def bsearch {α : Type} (tbl : Array (Nat × α)) (key : Nat) : Option (Fin tbl.size × α) :=
  bsearchAux tbl key (tbl.size + 1) 0 tbl.size

abbrev PoleMask := Col4 → Col4 → Bool
abbrev PoleTrans := Col4 → Col4 → Col4 → Col4 → Bool

@[inline] def poleBit (cu cv : Col4) : Nat := 4 * cu.val + cv.val

@[inline] def maskOfNat16 (m : Nat) : PoleMask :=
  fun cu cv => m.testBit (poleBit cu cv)

@[inline] def transOfArr16 (arr : Array Nat) : PoleTrans :=
  fun cu1 cv1 cu2 cv2 => (arr.getD (poleBit cu1 cv1) 0).testBit (poleBit cu2 cv2)

@[inline] def zeroPoleMask : PoleMask := fun _ _ => false
@[inline] def zeroPoleTrans : PoleTrans := fun _ _ _ _ => false

@[inline] def tauPole (m : PoleMask) : PoleMask := fun cu cv => m cv cu
@[inline] def tauTrans (T : PoleTrans) : PoleTrans := fun cu1 cv1 cu2 cv2 => T cv1 cu1 cv2 cu2

@[inline] def unpermPole (p : Perm4) (m : PoleMask) : PoleMask :=
  fun cu cv => m (p.app cu) (p.app cv)

@[inline] def unpermTrans (p : Perm4) (T : PoleTrans) : PoleTrans :=
  fun cu1 cv1 cu2 cv2 => T (p.app cu1) (p.app cv1) (p.app cu2) (p.app cv2)

@[inline] def fin4Any (pred : Col4 → Bool) : Bool :=
  pred 0 || pred 1 || pred 2 || pred 3

@[inline] def existsPolePair (pred : Col4 → Col4 → Bool) : Bool :=
  fin4Any fun cu => fin4Any fun cv => pred cu cv

@[inline] def applyTrans (T : PoleTrans) (m : PoleMask) : PoleMask :=
  fun cu2 cv2 => existsPolePair fun cu1 cv1 => m cu1 cv1 && T cu1 cv1 cu2 cv2

@[inline] def pairContract (mL mR : PoleMask) : Bool :=
  existsPolePair fun cu cv => mL cu cv && mR cu cv

structure CapAtomSpec where
  idName : String
  nRing : Nat
  mLocal : Nat
  poleU : Nat
  poleV : Nat
  ringAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  canonTable : Array (Nat × Nat)
deriving Inhabited, Repr

structure BimodAtomSpec where
  idName : String
  nTop : Nat
  nBot : Nat
  mLocal : Nat
  lu1 : Nat
  lv1 : Nat
  lu2 : Nat
  lv2 : Nat
  topAdj : Array (Array Nat)
  botAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  canonTable : Array (Nat × Array Nat)
deriving Inhabited, Repr

structure PrimeDict where
  capsL : Array CapAtomSpec
  bimods : Array BimodAtomSpec
  capsR : Array CapAtomSpec
deriving Inhabited

def CapAtomSpec.orient (C : CapAtomSpec) (tau : Bool) : CapAtomSpec :=
  if !tau then C
  else
    { C with
      poleU := C.poleV
      poleV := C.poleU
      ringAdj := C.ringAdj.map fun s => s.map fun r => C.nRing - 1 - r }

def BimodAtomSpec.orient (M : BimodAtomSpec) (tau : Bool) : BimodAtomSpec :=
  if !tau then M
  else
    { M with
      nTop := M.nBot
      nBot := M.nTop
      lu1 := M.lv1
      lv1 := M.lu1
      lu2 := M.lv2
      lv2 := M.lu2
      topAdj := M.botAdj.map fun s => s.map fun r => M.nBot - 1 - r
      botAdj := M.topAdj.map fun s => s.map fun r => M.nTop - 1 - r }

def capExtAux (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4) :
    Nat → Array Nat → Bool
  | 0, cols =>
      cols.getD C.poleU 4 == cu.val && cols.getD C.poleV 4 == cv.val
  | f + 1, cols =>
      let a := cols.size
      let candidates : List Nat :=
        [0, 1, 2, 3].filter fun x =>
          (a != C.poleU || x == cu.val) &&
          (a != C.poleV || x == cv.val)
      candidates.any fun x =>
        (C.ringAdj[a]!).all (fun t =>
          if eqR.contains (t, a) then col arcCode t == x else col arcCode t != x) &&
        (C.intAdj[a]!).all (fun b => b ≥ a ||
          (if eqI.contains (b, a) || eqI.contains (a, b) then cols[b]! == x else cols[b]! != x)) &&
        capExtAux C eqR eqI arcCode cu cv f (cols.push x)

def capHasExt (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4) : Bool :=
  capExtAux C eqR eqI arcCode cu cv C.mLocal #[]

def bimodExtAux (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Col4) : Nat → Array Nat → Bool
  | 0, cols =>
      cols.getD M.lu1 4 == cu1.val && cols.getD M.lv1 4 == cv1.val &&
      cols.getD M.lu2 4 == cu2.val && cols.getD M.lv2 4 == cv2.val
  | f + 1, cols =>
      let a := cols.size
      let candidates : List Nat :=
        [0, 1, 2, 3].filter fun x =>
          (a != M.lu1 || x == cu1.val) &&
          (a != M.lv1 || x == cv1.val) &&
          (a != M.lu2 || x == cu2.val) &&
          (a != M.lv2 || x == cv2.val)
      candidates.any fun x =>
        (M.topAdj[a]!).all (fun t =>
          if eqT.contains (t, a) then col topCode t == x else col topCode t != x) &&
        (M.botAdj[a]!).all (fun t =>
          if eqB.contains (t, a) then col botCode t == x else col botCode t != x) &&
        (M.intAdj[a]!).all (fun b => b ≥ a ||
          (if eqI.contains (b, a) || eqI.contains (a, b) then cols[b]! == x else cols[b]! != x)) &&
        bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f (cols.push x)

def bimodHasExt (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Col4) : Bool :=
  bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 M.mLocal #[]

@[inline] def lookupCapRaw (C : CapAtomSpec) (arcCode : Nat) : PoleMask :=
  let (wCan, p) := canonPermCode C.nRing arcCode
  match bsearch C.canonTable wCan with
  | some (_, mNat) => unpermPole p (maskOfNat16 mNat)
  | none => zeroPoleMask

@[inline] def lookupCapOp (C : CapAtomSpec) (tau : Bool) (arcCode : Nat) : PoleMask :=
  if !tau then lookupCapRaw C arcCode
  else tauPole (lookupCapRaw C (revCode C.nRing arcCode))

@[inline] def lookupBimodRaw (M : BimodAtomSpec) (topCode botCode : Nat) : PoleTrans :=
  let pairCode := pairArcCode M.nTop M.nBot topCode botCode
  let (wCan, p) := canonPermCode (M.nTop + M.nBot) pairCode
  match bsearch M.canonTable wCan with
  | some (_, arrNat) => unpermTrans p (transOfArr16 arrNat)
  | none => zeroPoleTrans

@[inline] def lookupBimodOp (M : BimodAtomSpec) (tau : Bool) (topCode botCode : Nat) : PoleTrans :=
  if !tau then lookupBimodRaw M topCode botCode
  else tauTrans (lookupBimodRaw M (revCode M.nTop botCode) (revCode M.nBot topCode))

def isProperOpenArc (n w : Nat) : Bool :=
  (List.range (n - 1)).all fun s => col w s != col w (s + 1)

def isProperBimodPair (nTop nBot w : Nat) : Bool :=
  (List.range (nTop - 1)).all (fun s => col w s != col w (s + 1)) &&
  (List.range (nBot - 1)).all (fun s => col w (nTop + s) != col w (nTop + s + 1))

def checkCapAtomValid (C : CapAtomSpec) : Bool :=
  decide (C.mLocal ≤ C.ringAdj.size) &&
  decide (C.poleU < C.mLocal) &&
  decide (C.poleV < C.mLocal) &&
  (List.range C.mLocal).all (fun a => (C.ringAdj[a]!).all (· < C.nRing)) &&
  (List.range C.canonTable.size).all (fun idx =>
    let (wCan, mNat) := C.canonTable[idx]!
    Perm4.fin4All fun cu => Perm4.fin4All fun cv =>
      !maskOfNat16 mNat cu cv || capHasExt C [] [] wCan cu cv) &&
  (allCanonArcs C.nRing).all (fun wCan =>
    if !isProperOpenArc C.nRing wCan then true
    else
      let noExt := Perm4.fin4All fun cu => Perm4.fin4All fun cv => !capHasExt C [] [] wCan cu cv
      if noExt then true
      else match bsearch C.canonTable wCan with
        | some (_, mGot) =>
            Perm4.fin4All fun cu => Perm4.fin4All fun cv =>
              !capHasExt C [] [] wCan cu cv || maskOfNat16 mGot cu cv
        | none => false)

def checkBimodAtomValid (M : BimodAtomSpec) : Bool :=
  decide (M.mLocal ≤ M.topAdj.size) && decide (M.mLocal ≤ M.botAdj.size) &&
  decide (M.lu1 < M.mLocal) && decide (M.lv1 < M.mLocal) &&
  decide (M.lu2 < M.mLocal) && decide (M.lv2 < M.mLocal) &&
  (List.range M.mLocal).all (fun a =>
    (M.topAdj[a]!).all (· < M.nTop) && (M.botAdj[a]!).all (· < M.nBot)) &&
  (List.range M.canonTable.size).all (fun idx =>
    let (wCan, arrNat) := M.canonTable[idx]!
    let botCan := code (fun s => col wCan (M.nTop + s)) M.nBot
    Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
      Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
        !transOfArr16 arrNat cu1 cv1 cu2 cv2 ||
        bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2) &&
  (allCanonArcs (M.nTop + M.nBot)).all (fun wCan =>
    if !isProperBimodPair M.nTop M.nBot wCan then true
    else
      let botCan := code (fun s => col wCan (M.nTop + s)) M.nBot
      let noExt := Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
        Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
          !bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2
      if noExt then true
      else match bsearch M.canonTable wCan with
        | some (_, arrGot) =>
            Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
              Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
                !bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2 ||
                transOfArr16 arrGot cu1 cv1 cu2 cv2
        | none => false)

def checkPrimeDictValid (dict : PrimeDict) : Bool :=
  dict.capsL.all checkCapAtomValid &&
  dict.bimods.all checkBimodAtomValid &&
  dict.capsR.all checkCapAtomValid

structure WordEmbed where
  lRingMap : Array Nat
  lIntMap : Array Nat
  mTopMaps : Array (Array Nat)
  mBotMaps : Array (Array Nat)
  mIntMaps : Array (Array Nat)
  rRingMap : Array Nat
  rIntMap : Array Nat
  polePairs : Array (Nat × Nat)
  owner : Array (Nat × Nat)
deriving Inhabited, Repr

structure GluingWordSpec where
  lIdx : Nat
  lTau : Bool
  mids : Array (Nat × Bool)
  rIdx : Nat
  rTau : Bool
  emb : WordEmbed
deriving Inhabited, Repr

def checkSlotOwned (owner : Array (Nat × Nat)) (slotId : Nat) (intMap : Array Nat)
    (inU inV : Option Nat) (poleIn : Nat × Nat) : Bool :=
  (List.range intMap.size).all fun x =>
    let g := intMap[x]!
    (g < owner.size) &&
    ((owner[g]! == (slotId, x)) ||
     (match inU with | some u => x == u && g == poleIn.1 | none => false) ||
     (match inV with | some v => x == v && g == poleIn.2 | none => false))

def checkRingEdgeInSlotFrom (minX : Nat) (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat))
    (a t : Nat) : Bool :=
  (List.range intMap.size).any fun x =>
    (minX ≤ x) && (intMap[x]! == a) &&
    (ringAdj[x]!).any (fun tLoc => ringMap[tLoc]! == t)

def checkIntEdgeInSlotFrom (minX : Nat) (intMap : Array Nat) (intAdj : Array (Array Nat))
    (a b : Nat) : Bool :=
  (List.range intMap.size).any fun xa =>
    (minX ≤ xa) && (intMap[xa]! == a) &&
    (List.range intMap.size).any fun xb =>
      (minX ≤ xb) && (intMap[xb]! == b) &&
      ((xb < xa && (intAdj[xa]!).contains xb) || (xa < xb && (intAdj[xb]!).contains xa))

@[inline] def checkRingEdgeInSlot (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat)) (a t : Nat) : Bool :=
  checkRingEdgeInSlotFrom 0 intMap ringMap ringAdj a t

@[inline] def checkIntEdgeInSlot (intMap : Array Nat) (intAdj : Array (Array Nat)) (a b : Nat) : Bool :=
  checkIntEdgeInSlotFrom 0 intMap intAdj a b

def checkWordEmbed (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  let emb := W.emb
  (W.lIdx < dict.capsL.size) &&
  (W.rIdx < dict.capsR.size) &&
  (W.mids.all fun p => p.1 < dict.bimods.size) &&
  (emb.mTopMaps.size == W.mids.size) &&
  (emb.mBotMaps.size == W.mids.size) &&
  (emb.mIntMaps.size == W.mids.size) &&
  (emb.polePairs.size == W.mids.size + 1) &&
  (emb.owner.size == cf.m) &&
  (let CL := (dict.capsL[W.lIdx]!).orient W.lTau
   let CR := (dict.capsR[W.rIdx]!).orient W.rTau
   (emb.lRingMap.size == CL.nRing) && (emb.lRingMap.all (· < cf.r)) &&
   (emb.lIntMap.size == CL.mLocal) && (emb.lIntMap.all (· < cf.m)) &&
   (emb.rRingMap.size == CR.nRing) && (emb.rRingMap.all (· < cf.r)) &&
   (emb.rIntMap.size == CR.mLocal) && (emb.rIntMap.all (· < cf.m)) &&
   (emb.lIntMap[CL.poleU]! == (emb.polePairs[0]!).1) &&
   (emb.lIntMap[CL.poleV]! == (emb.polePairs[0]!).2) &&
   (emb.rIntMap[CR.poleU]! == (emb.polePairs[W.mids.size]!).1) &&
   (emb.rIntMap[CR.poleV]! == (emb.polePairs[W.mids.size]!).2) &&
   (checkSlotOwned emb.owner 0 emb.lIntMap none none (0, 0)) &&
   (checkSlotOwned emb.owner (W.mids.size + 1) emb.rIntMap (some CR.poleU) (some CR.poleV)
     emb.polePairs[W.mids.size]!) &&
   ((List.range W.mids.size).all fun i =>
     let (mIdx, mTau) := W.mids[i]!
     let Mo := (dict.bimods[mIdx]!).orient mTau
     let tm := emb.mTopMaps[i]!
     let bm := emb.mBotMaps[i]!
     let im := emb.mIntMaps[i]!
     (tm.size == Mo.nTop) && (tm.all (· < cf.r)) &&
     (bm.size == Mo.nBot) && (bm.all (· < cf.r)) &&
     (im.size == Mo.mLocal) && (im.all (· < cf.m)) &&
     (im[Mo.lu1]! == (emb.polePairs[i]!).1) &&
     (im[Mo.lv1]! == (emb.polePairs[i]!).2) &&
     (im[Mo.lu2]! == (emb.polePairs[i + 1]!).1) &&
     (im[Mo.lv2]! == (emb.polePairs[i + 1]!).2) &&
     checkSlotOwned emb.owner (i + 1) im (some Mo.lu1) (some Mo.lv1) emb.polePairs[i]!) &&
   ((List.range cf.m).all fun a =>
     let (s, x) := emb.owner[a]!
     if s == 0 then x < CL.mLocal && emb.lIntMap[x]! == a
     else if s ≤ W.mids.size then
       let (mIdx, mTau) := W.mids[s - 1]!
       let Mo := (dict.bimods[mIdx]!).orient mTau
       x < Mo.mLocal && (emb.mIntMaps[s - 1]!)[x]! == a
     else s == W.mids.size + 1 && x < CR.mLocal && emb.rIntMap[x]! == a) &&
   ((List.range cf.m).all fun a =>
     (cf.ringAdj[a]!).all (fun t =>
       checkRingEdgeInSlot emb.lIntMap emb.lRingMap CL.ringAdj a t ||
       checkRingEdgeInSlot emb.rIntMap emb.rRingMap CR.ringAdj a t ||
       (List.range W.mids.size).any fun i =>
         let (mIdx, mTau) := W.mids[i]!
         let Mo := (dict.bimods[mIdx]!).orient mTau
         checkRingEdgeInSlot (emb.mIntMaps[i]!) (emb.mTopMaps[i]!) Mo.topAdj a t ||
         checkRingEdgeInSlot (emb.mIntMaps[i]!) (emb.mBotMaps[i]!) Mo.botAdj a t) &&
     (cf.intAdj[a]!).all (fun b => b ≥ a ||
       checkIntEdgeInSlot emb.lIntMap CL.intAdj a b ||
       checkIntEdgeInSlot emb.rIntMap CR.intAdj a b ||
       (List.range W.mids.size).any fun i =>
         let (mIdx, mTau) := W.mids[i]!
         let Mo := (dict.bimods[mIdx]!).orient mTau
         checkIntEdgeInSlot (emb.mIntMaps[i]!) Mo.intAdj a b)))

def earWitnessPair (c0 cn1 cp : Col4) : Col4 × Col4 :=
  if c0 == cn1 then
    let cu := (fin4List.find? (fun x => x != c0 && x != cp)).getD 0
    let cv := (fin4List.find? (fun x => x != c0 && x != cp && x != cu)).getD 0
    (cu, cv)
  else
    let d := (fin4List.find? (fun x => x != c0 && x != cn1 && x != cp)).getD 0
    (d, c0)

@[inline] def pinchMaskOfCap (C : CapAtomSpec) (tau : Bool) (arcCode : Nat) (cp : Col4) : Bool :=
  let n := (C.orient tau).nRing
  let c0 := colFin arcCode 0
  let cn1 := colFin arcCode (n - 1)
  if cp == c0 || cp == cn1 then false
  else
    let (cu, cv) := earWitnessPair c0 cn1 cp
    lookupCapOp C tau arcCode cu cv

structure BowtieWordSpec where
  rIdx1 : Nat
  tau1 : Bool
  rIdx2 : Nat
  tau2 : Bool
  rRingMap1 : Array Nat
  rIntMap1 : Array Nat
  rRingMap2 : Array Nat
  rIntMap2 : Array Nat
  pinchGlobal : Nat
  owner : Array (Nat × Nat)
deriving Inhabited, Repr

def checkCapEarStructure (C : CapAtomSpec) : Bool :=
  (3 ≤ C.mLocal) && (2 ≤ C.nRing) &&
  (C.poleU < 2) && (C.poleV < 2) && (C.poleU != C.poleV) &&
  (C.ringAdj[2]!).contains 0 && (C.ringAdj[2]!).contains (C.nRing - 1) &&
  (C.intAdj[2]!).contains C.poleU && (C.intAdj[2]!).contains C.poleV

def checkBowtieEmbed (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  (B.rIdx1 < dict.capsR.size) && (B.rIdx2 < dict.capsR.size) &&
  (B.owner.size == cf.m) && (B.pinchGlobal < cf.m) &&
  (let C1 := dict.capsR[B.rIdx1]!
   let C2 := dict.capsR[B.rIdx2]!
   let C1o := C1.orient B.tau1
   let C2o := C2.orient B.tau2
   checkCapEarStructure C1 && checkCapEarStructure C2 &&
   (B.rRingMap1.size == C1o.nRing) && (B.rRingMap1.all (· < cf.r)) &&
   (B.rIntMap1.size == C1o.mLocal) && (B.rIntMap1.all (· < cf.m)) &&
   (B.rRingMap2.size == C2o.nRing) && (B.rRingMap2.all (· < cf.r)) &&
   (B.rIntMap2.size == C2o.mLocal) && (B.rIntMap2.all (· < cf.m)) &&
   (B.rIntMap1[2]! == B.pinchGlobal) && (B.rIntMap2[2]! == B.pinchGlobal) &&
   ((List.range (C1o.mLocal - 2)).all fun d =>
     let x := d + 2
     let g := B.rIntMap1[x]!
     B.owner[g]! == (0, x)) &&
   ((List.range (C2o.mLocal - 2)).all fun d =>
     let x := d + 2
     let g := B.rIntMap2[x]!
     (x == 2 && g == B.pinchGlobal) || (B.owner[g]! == (1, x))) &&
   ((List.range cf.m).all fun a =>
     let (s, x) := B.owner[a]!
     2 ≤ x && (if s == 0 then x < C1o.mLocal && B.rIntMap1[x]! == a
               else s == 1 && x < C2o.mLocal && B.rIntMap2[x]! == a)) &&
   ((List.range cf.m).all fun a =>
     (cf.ringAdj[a]!).all (fun t =>
       checkRingEdgeInSlotFrom 2 B.rIntMap1 B.rRingMap1 C1o.ringAdj a t ||
       checkRingEdgeInSlotFrom 2 B.rIntMap2 B.rRingMap2 C2o.ringAdj a t) &&
     (cf.intAdj[a]!).all (fun b => b ≥ a ||
       checkIntEdgeInSlotFrom 2 B.rIntMap1 C1o.intAdj a b ||
       checkIntEdgeInSlotFrom 2 B.rIntMap2 C2o.intAdj a b)))

def evalBowtieWord (dict : PrimeDict) (B : BowtieWordSpec) (k : Nat) : Bool :=
  let C1 := dict.capsR[B.rIdx1]!
  let C2 := dict.capsR[B.rIdx2]!
  let n1 := (C1.orient B.tau1).nRing
  let n2 := (C2.orient B.tau2).nRing
  let arc1 := sliceCode n1 (fun s => B.rRingMap1[s]!) k
  let arc2 := sliceCode n2 (fun s => B.rRingMap2[s]!) k
  fin4List.any fun cp =>
    pinchMaskOfCap C1 B.tau1 arc1 cp && pinchMaskOfCap C2 B.tau2 arc2 cp

structure MarkedSlotArgs where
  lEqR : List (Nat × Nat)
  lEqI : List (Nat × Nat)
  mEqT : Array (List (Nat × Nat))
  mEqB : Array (List (Nat × Nat))
  mEqI : Array (List (Nat × Nat))
  rEqR : List (Nat × Nat)
  rEqI : List (Nat × Nat)
deriving Inhabited, Repr

@[inline] def evalMarkedCap (C : CapAtomSpec) (tau : Bool) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) : PoleMask :=
  if eqR.isEmpty && eqI.isEmpty then lookupCapOp C tau arcCode
  else capHasExt (C.orient tau) eqR eqI arcCode

@[inline] def evalMarkedBimod (M : BimodAtomSpec) (tau : Bool) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) : PoleTrans :=
  if eqT.isEmpty && eqB.isEmpty && eqI.isEmpty then lookupBimodOp M tau topCode botCode
  else bimodHasExt (M.orient tau) eqT eqB eqI topCode botCode

def checkContigRingArc (r : Nat) (ringMap : Array Nat) (nArc : Nat) : Bool :=
  (ringMap.size == nArc) &&
  (List.range nArc).all (fun s => ringMap[s]! < r) &&
  (List.range (nArc - 1)).all (fun s =>
    let u := ringMap[s]!
    let v := ringMap[s + 1]!
    v == (u + 1) % r || u == (v + 1) % r)

def checkSlotRingCompat (cf : Conf) (eqR : List (Nat × Nat))
    (intMap ringMap : Array Nat) (mLocal : Nat)
    (slotRingAdj : Array (Array Nat)) (slotEqR : List (Nat × Nat)) : Bool :=
  (intMap.size == mLocal) &&
  (List.range mLocal).all fun x =>
    let a := intMap[x]!
    (a < cf.m) &&
    (slotRingAdj[x]!).all fun tLoc =>
      let t := ringMap[tLoc]!
      (cf.ringAdj[a]!).contains t &&
      (slotEqR.contains (tLoc, x) == eqR.contains (t, a))

def checkSlotIntCompat (cf : Conf) (eqI : List (Nat × Nat))
    (intMap : Array Nat) (mLocal : Nat)
    (slotIntAdj : Array (Array Nat)) (slotEqI : List (Nat × Nat)) : Bool :=
  (intMap.size == mLocal) &&
  (List.range mLocal).all fun x =>
    let a := intMap[x]!
    (a < cf.m) &&
    (slotIntAdj[x]!).all fun y =>
      (y ≥ x) ||
      (let b := intMap[y]!
       (b < cf.m) &&
       (cf.intAdj[a]!).contains b &&
       ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) ==
        (eqI.contains (b, a) || eqI.contains (a, b))))

def checkMarkedWordEmbed (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (eqR eqI : List (Nat × Nat)) (cf : Conf) : Bool :=
  let emb := W.emb
  (W.lIdx < dict.capsL.size) &&
  (W.rIdx < dict.capsR.size) &&
  (W.mids.all fun p => p.1 < dict.bimods.size) &&
  (emb.mTopMaps.size == W.mids.size) &&
  (emb.mBotMaps.size == W.mids.size) &&
  (emb.mIntMaps.size == W.mids.size) &&
  (ms.mEqT.size == W.mids.size) &&
  (ms.mEqB.size == W.mids.size) &&
  (ms.mEqI.size == W.mids.size) &&
  (emb.polePairs.size == W.mids.size + 1) &&
  (let CL := (dict.capsL[W.lIdx]!).orient W.lTau
   let CR := (dict.capsR[W.rIdx]!).orient W.rTau
   checkContigRingArc cf.r emb.lRingMap CL.nRing &&
   checkContigRingArc cf.r emb.rRingMap CR.nRing &&
   checkSlotRingCompat cf eqR emb.lIntMap emb.lRingMap CL.mLocal CL.ringAdj ms.lEqR &&
   checkSlotIntCompat cf eqI emb.lIntMap CL.mLocal CL.intAdj ms.lEqI &&
   checkSlotRingCompat cf eqR emb.rIntMap emb.rRingMap CR.mLocal CR.ringAdj ms.rEqR &&
   checkSlotIntCompat cf eqI emb.rIntMap CR.mLocal CR.intAdj ms.rEqI &&
   (emb.lIntMap[CL.poleU]! == (emb.polePairs[0]!).1) &&
   (emb.lIntMap[CL.poleV]! == (emb.polePairs[0]!).2) &&
   (emb.rIntMap[CR.poleU]! == (emb.polePairs[W.mids.size]!).1) &&
   (emb.rIntMap[CR.poleV]! == (emb.polePairs[W.mids.size]!).2) &&
   ((List.range W.mids.size).all fun i =>
     let (mIdx, mTau) := W.mids[i]!
     let Mo := (dict.bimods[mIdx]!).orient mTau
     let tm := emb.mTopMaps[i]!
     let bm := emb.mBotMaps[i]!
     let im := emb.mIntMaps[i]!
     checkContigRingArc cf.r tm Mo.nTop &&
     checkContigRingArc cf.r bm Mo.nBot &&
     checkSlotRingCompat cf eqR im tm Mo.mLocal Mo.topAdj (ms.mEqT[i]!) &&
     checkSlotRingCompat cf eqR im bm Mo.mLocal Mo.botAdj (ms.mEqB[i]!) &&
     checkSlotIntCompat cf eqI im Mo.mLocal Mo.intAdj (ms.mEqI[i]!) &&
     (im[Mo.lu1]! == (emb.polePairs[i]!).1) &&
     (im[Mo.lv1]! == (emb.polePairs[i]!).2) &&
     (im[Mo.lu2]! == (emb.polePairs[i + 1]!).1) &&
     (im[Mo.lv2]! == (emb.polePairs[i + 1]!).2)))

structure PoleVec16 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b20 : Bool
  b21 : Bool
  b22 : Bool
  b23 : Bool
  b30 : Bool
  b31 : Bool
  b32 : Bool
  b33 : Bool
deriving DecidableEq, Repr, Inhabited

namespace PoleVec16

def zero : PoleVec16 :=
  ⟨false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false⟩

@[inline] def isZero (v : PoleVec16) : Bool :=
  !(v.b00 || v.b01 || v.b02 || v.b03 ||
    v.b10 || v.b11 || v.b12 || v.b13 ||
    v.b20 || v.b21 || v.b22 || v.b23 ||
    v.b30 || v.b31 || v.b32 || v.b33)

@[inline] def ofMask (m : PoleMask) : PoleVec16 :=
  ⟨m 0 0, m 0 1, m 0 2, m 0 3,
   m 1 0, m 1 1, m 1 2, m 1 3,
   m 2 0, m 2 1, m 2 2, m 2 3,
   m 3 0, m 3 1, m 3 2, m 3 3⟩

@[inline] def get (v : PoleVec16) (cu cv : Col4) : Bool :=
  match cu.val, cv.val with
  | 0, 0 => v.b00 | 0, 1 => v.b01 | 0, 2 => v.b02 | 0, _ => v.b03
  | 1, 0 => v.b10 | 1, 1 => v.b11 | 1, 2 => v.b12 | 1, _ => v.b13
  | 2, 0 => v.b20 | 2, 1 => v.b21 | 2, 2 => v.b22 | 2, _ => v.b23
  | _, 0 => v.b30 | _, 1 => v.b31 | _, 2 => v.b32 | _, _ => v.b33

@[inline] def step (v : PoleVec16) (mkTrans : Unit → PoleTrans) : PoleVec16 :=
  if v.isZero then zero
  else
    let T := mkTrans ()
    ofMask (applyTrans T v.get)

@[inline] def contract (v : PoleVec16) (mkRight : Unit → PoleMask) : Bool :=
  if v.isZero then false
  else
    let mR := mkRight ()
    pairContract v.get mR

end PoleVec16

@[noinline] def lookupCapEntry (C : CapAtomSpec) (arcCode : Nat) : Option (Perm4 × Nat) :=
  let (wCan, p) := canonPermCode C.nRing arcCode
  match bsearch C.canonTable wCan with
  | some (_, mNat) => some (p, mNat)
  | none => none

def lookupCapRawVec (C : CapAtomSpec) (arcCode : Nat) : PoleVec16 :=
  match lookupCapEntry C arcCode with
  | some (p, mNat) => PoleVec16.ofMask (unpermPole p (maskOfNat16 mNat))
  | none => PoleVec16.zero

def lookupCapOpVec (C : CapAtomSpec) (tau : Bool) (arcCode : Nat) : PoleVec16 :=
  if !tau then lookupCapRawVec C arcCode
  else
    match lookupCapEntry C (revCode C.nRing arcCode) with
    | some (p, mNat) => PoleVec16.ofMask (tauPole (unpermPole p (maskOfNat16 mNat)))
    | none => PoleVec16.zero

@[noinline] def lookupBimodEntry (M : BimodAtomSpec) (topCode botCode : Nat) : Option (Perm4 × Array Nat) :=
  let pairCode := pairArcCode M.nTop M.nBot topCode botCode
  let (wCan, p) := canonPermCode (M.nTop + M.nBot) pairCode
  match bsearch M.canonTable wCan with
  | some (_, arrNat) => some (p, arrNat)
  | none => none

def stepBimodOpVec (v : PoleVec16) (M : BimodAtomSpec) (tau : Bool) (topCode botCode : Nat) : PoleVec16 :=
  if v.isZero then PoleVec16.zero
  else if !tau then
    match lookupBimodEntry M topCode botCode with
    | some (p, arrNat) => PoleVec16.ofMask (applyTrans (unpermTrans p (transOfArr16 arrNat)) v.get)
    | none => PoleVec16.zero
  else
    match lookupBimodEntry M (revCode M.nTop botCode) (revCode M.nBot topCode) with
    | some (p, arrNat) => PoleVec16.ofMask (applyTrans (tauTrans (unpermTrans p (transOfArr16 arrNat))) v.get)
    | none => PoleVec16.zero

def evalMarkedCapVec (C : CapAtomSpec) (tau : Bool) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) : PoleVec16 :=
  if eqR.isEmpty && eqI.isEmpty then lookupCapOpVec C tau arcCode
  else PoleVec16.ofMask (capHasExt (C.orient tau) eqR eqI arcCode)

def stepMarkedBimodVec (v : PoleVec16) (M : BimodAtomSpec) (tau : Bool)
    (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat) : PoleVec16 :=
  if v.isZero then PoleVec16.zero
  else if eqT.isEmpty && eqB.isEmpty && eqI.isEmpty then
    stepBimodOpVec v M tau topCode botCode
  else
    PoleVec16.ofMask (applyTrans (bimodHasExt (M.orient tau) eqT eqB eqI topCode botCode) v.get)

def contractVec (vL vR : PoleVec16) : Bool :=
  if vL.isZero || vR.isZero then false
  else pairContract vL.get vR.get

def evalGluingWordVec (dict : PrimeDict) (W : GluingWordSpec) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initVec := lookupCapOpVec CL W.lTau arcL
  let finalVec := (List.range W.mids.size).foldl (fun vec i =>
    let (mIdx, mTau) := W.mids[i]!
    let M := dict.bimods[mIdx]!
    let Mo := M.orient mTau
    let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
    let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
    stepBimodOpVec vec M mTau topCode botCode) initVec
  if finalVec.isZero then false
  else
    let nR := (CR.orient W.rTau).nRing
    let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
    contractVec finalVec (lookupCapOpVec CR W.rTau arcR)

def evalMarkedWord16Vec (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initVec := evalMarkedCapVec CL W.lTau ms.lEqR ms.lEqI arcL
  let finalVec := (List.range W.mids.size).foldl (fun vec i =>
    let (mIdx, mTau) := W.mids[i]!
    let M := dict.bimods[mIdx]!
    let Mo := M.orient mTau
    let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
    let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
    stepMarkedBimodVec vec M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) initVec
  if finalVec.isZero then false
  else
    let nR := (CR.orient W.rTau).nRing
    let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
    contractVec finalVec (evalMarkedCapVec CR W.rTau ms.rEqR ms.rEqI arcR)

def ringCache : Array (Array Nat × Std.HashMap Nat Nat) :=
  (Array.range 15).map fun r =>
    let ks := ringColourings r
    (ks, Ref.mkIndex ks)

def getRingData (r : Nat) : Array Nat × Std.HashMap Nat Nat :=
  if r < 15 then ringCache[r]!
  else
    let ks := ringColourings r
    (ks, Ref.mkIndex ks)

/-! ### Fast `UInt64` Schedule Oracle (`findKempeScheduleFast`) + Verified Schedule Replay -/

@[inline] private def colU64 (k : UInt64) (i : Nat) : UInt64 :=
  (k >>> (2 * i).toUInt64) &&& 3

private partial def canonU64Loop (k lim2 i2 m0 m1 m2 m3 nxt out : UInt64) : UInt64 :=
  if i2 < lim2 then
    let c := (k >>> i2) &&& 3
    let d := if c == 0 then m0 else if c == 1 then m1 else if c == 2 then m2 else m3
    if d == 4 then
      let m0' := if c == 0 then nxt else m0
      let m1' := if c == 1 then nxt else m1
      let m2' := if c == 2 then nxt else m2
      let m3' := if c == 3 then nxt else m3
      canonU64Loop k lim2 (i2 + 2) m0' m1' m2' m3' (nxt + 1) (out ||| (nxt <<< i2))
    else
      canonU64Loop k lim2 (i2 + 2) m0 m1 m2 m3 nxt (out ||| (d <<< i2))
  else
    out

@[inline] private def canonU64 (r : Nat) (k : UInt64) : UInt64 :=
  canonU64Loop k (2 * r).toUInt64 0 4 4 4 4 0 0

private structure U64Basis where
  ksU64 : Array UInt64
  mask : UInt64
  hKeys : Array UInt64
  hVals : Array Nat
deriving Inhabited

private def mkU64Basis (r : Nat) : U64Basis := Id.run do
  let ks := (getRingData r).1
  let N := ks.size
  let ksU64 := ks.map (·.toUInt64)
  let mut cap : Nat := 16
  while cap < N * 2 + 8 do
    cap := cap * 2
  let mask : UInt64 := (cap - 1).toUInt64
  let sentinel := N + 1
  let mut hKeys : Array UInt64 := Array.replicate cap 0
  let mut hVals : Array Nat := Array.replicate cap sentinel
  for i in [0:N] do
    let k := ksU64[i]!
    let h := (k * 11400714819323198485 : UInt64) >>> 32
    let mut slot := ((h ^^^ (k >>> 17)) &&& mask).toNat
    while hVals[slot]! != sentinel do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    hKeys := hKeys.set! slot k
    hVals := hVals.set! slot i
  return { ksU64 := ksU64, mask := mask, hKeys := hKeys, hVals := hVals }

private def u64BasisCache : Array U64Basis :=
  (Array.range 15).map mkU64Basis

private partial def probeIdxU64 (rb : U64Basis) (sentinel : Nat) (k slot : UInt64) : Nat :=
  let sNat := slot.toNat
  let v := rb.hVals[sNat]!
  if v == sentinel then sentinel
  else if rb.hKeys[sNat]! == k then v
  else probeIdxU64 rb sentinel k ((slot + 1) &&& rb.mask)

@[inline] private def findIdxU64 (rb : U64Basis) (N : Nat) (k : UInt64) : Nat :=
  let h := (k * 11400714819323198485 : UInt64) >>> 32
  probeIdxU64 rb (N + 1) k ((h ^^^ (k >>> 17)) &&& rb.mask)

private partial def xorLoopU64 (sU limB b : UInt64) (rm : Array UInt64) (acc : UInt64) : UInt64 :=
  if b < limB then
    let acc' := if ((sU >>> b) &&& 1) == 1 then acc ^^^ rm[(b + 1).toNat]! else acc
    xorLoopU64 sU limB (b + 1) rm acc'
  else
    acc

private partial def scanSubsetsU64 (rb : U64Basis) (N : Nat) (lim2 limB limS sU : UInt64) (k : UInt64)
    (rm : Array UInt64) (good : Array Bool) (reach : Array Nat) : Bool × Array Nat :=
  if sU < limS then
    let k2 := xorLoopU64 sU limB 0 rm k
    let j := findIdxU64 rb N (canonU64Loop k2 lim2 0 4 4 4 4 0 0)
    if j < N then
      if good[j]! then (true, #[])
      else scanSubsetsU64 rb N lim2 limB limS (sU + 1) k rm good (reach.push j)
    else
      scanSubsetsU64 rb N lim2 limB limS (sU + 1) k rm good reach
  else
    (false, reach)

private def checkReachGood (good : Array Bool) (reach : Array Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let idx := reach.size - 1 - fuel
      if good[reach[idx]!]! then true else checkReachGood good reach fuel

private def mkRmU64 (r P : Nat) (thU : UInt64) (arcOf lab : Array Nat) : Array UInt64 := Id.run do
  let mut rm : Array UInt64 := Array.replicate (P + 1) 0
  for v in [0:r] do
    let g := lab[arcOf[v]!]!
    rm := rm.set! g (rm[g]! ||| (thU <<< (2 * v).toUInt64))
  return rm

private def advancePtrU64 (rb : U64Basis) (N r n : Nat) (k thU : UInt64)
    (T : Array Nat) (mats : Array (Array Nat)) (good : Array Bool) :
    Nat → Nat → Array Nat → Bool → Array Nat → Bool → Nat × Bool × Array Nat
  | 0, ptr, _, cFlag, cArr, _ => (ptr, cFlag, cArr)
  | fuel + 1, ptr, arcOf, cFlag, cArr, arcReady =>
      if ptr ≥ mats.size then (ptr, cFlag, cArr)
      else if cFlag then
        if checkReachGood good cArr cArr.size then
          advancePtrU64 rb N r n k thU T mats good fuel (ptr + 1) arcOf false #[] arcReady
        else
          (ptr, true, cArr)
      else
        let arcOf' :=
          if arcReady then arcOf
          else (Array.range r).map fun v => ((T.filter (· < v)).size + n - 1) % n
        let P := n / 2
        let rm := mkRmU64 r P thU arcOf' mats[ptr]!
        let lim := shlFast 1 P
        let (sat, reach) :=
          scanSubsetsU64 rb N (2 * r).toUInt64 P.toUInt64 lim.toUInt64 1 k rm good #[]
        if sat then
          advancePtrU64 rb N r n k thU T mats good fuel (ptr + 1) arcOf' false #[] true
        else
          (ptr, true, reach)

private def mkTU64 (r : Nat) (k thU : UInt64) : Array Nat := Id.run do
  let mut T : Array Nat := #[]
  for v in [0:r] do
    let x := colU64 k v ^^^ colU64 k ((v + 1) % r)
    if x != 0 && x != thU then T := T.push v
  return T

def findKempeScheduleFast (mt : Array (Array (Array Nat))) (r : Nat) (initGood : Array Bool) :
    List (Nat × Nat) := Id.run do
  let rb := if r < 15 then u64BasisCache[r]! else mkU64Basis r
  let ks := rb.ksU64
  let N := ks.size
  let dead := 1000000000
  let mut good : Array Bool := initGood
  let mut reached := (good.filter id).size
  let mut prog : Array Nat := Array.replicate (3 * N) 0
  let mut cache : Array (Array Nat) := Array.replicate (3 * N) #[]
  let mut cached : Array Bool := Array.replicate (3 * N) false
  let mut schedule : Array (Nat × Nat) := #[]
  for _ in [0:N + 1] do
    if reached == N then break
    let mut nw : Array (Nat × Nat) := #[]
    for i in [0:N] do
      if good[i]! then continue
      let k := ks[i]!
      let mut done := false
      let mut winTh := 0
      for th in [1:4] do
        if !done then
          let slot := 3 * i + (th - 1)
          let pi := prog[slot]!
          if pi != dead then
            let cFlag := cached[slot]!
            if cFlag && !(let cArr := cache[slot]!; checkReachGood good cArr cArr.size) then
              pure ()
            else
              let thU := th.toUInt64
              let T := mkTU64 r k thU
              let n := T.size
              if n == 0 then
                prog := prog.set! slot dead
              else
                let mats := mt[n / 2]!
                let cArr := cache[slot]!
                cache := cache.set! slot #[]
                let (ptr', cFlag', cArr') :=
                  advancePtrU64 rb N r n k thU T mats good (mats.size - pi + 1) pi #[] cFlag cArr false
                prog := prog.set! slot ptr'
                cached := cached.set! slot cFlag'
                cache := cache.set! slot cArr'
                if ptr' == mats.size then
                  done := true
                  winTh := th
      if done then
        nw := nw.push (i, winTh)
    if nw.isEmpty then break
    for (i, th) in nw do
      good := good.set! i true
      schedule := schedule.push (i, th)
    reached := reached + nw.size
  return schedule.toList

def checkOneKempeStep (mt : Array (Array (Array Nat))) (r k th : Nat)
    (index : Std.HashMap Nat Nat) (good : Array Bool) : Bool :=
  decide (1 ≤ th) && decide (th ≤ 3) &&
  let T := Ref.mkT r k th
  let n := T.size
  (n != 0) &&
  let arcOf := (Array.range r).map fun v => ((T.filter (· < v)).size + n - 1) % n
  let mats := mt[n / 2]!
  Ref.ptrLoop r n k th index good arcOf mats 0 == mats.size

def replaySchedule (mt : Array (Array (Array Nat))) (r : Nat) (ks : Array Nat)
    (index : Std.HashMap Nat Nat) (initGood : Array Bool)
    (schedule : List (Nat × Nat)) : Array Bool :=
  schedule.foldl (fun good (i, th) =>
    if checkOneKempeStep mt r ks[i]! th index good then good.set! i true
    else good) initGood

def runGoodSchedule (mt : Array (Array (Array Nat))) (r : Nat) (initGood : Array Bool) : Array Bool :=
  let (ks, index) := getRingData r
  let sched := findKempeScheduleFast mt r initGood
  replaySchedule mt r ks index initGood sched

def runGoodFromInit (mt : Array (Array (Array Nat))) (r : Nat) (initGood : Array Bool) : Array Bool := Id.run do
  let ks := ringColourings r
  let N := ks.size
  let index := Ref.mkIndex ks
  let mut good : Array Bool := initGood
  let ext := (good.filter id).size
  let mut reached := ext
  let mut prog : Array Nat := Array.replicate (3 * N) 0
  let mut depth := 0
  for _ in [0:N + 1] do
    let (prog', new) := Ref.iLoopT mt r ks index good prog
    prog := prog'
    if new.isEmpty then break
    good := Ref.setLoop new good
    reached := reached + new.size
    depth := depth + 1
  return good

def tangleDReducible (dict : PrimeDict) (W : GluingWordSpec) (r : Nat) : Bool :=
  let ks := (getRingData r).1
  let initGood := ks.map (evalGluingWordVec dict W)
  let good := runGoodSchedule (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]!

def bowtieDReducible (dict : PrimeDict) (B : BowtieWordSpec) (r : Nat) : Bool :=
  let ks := (getRingData r).1
  let initGood := ks.map (evalBowtieWord dict B)
  let good := runGoodSchedule (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]!

def tangleCReducible (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (r : Nat) : Bool :=
  let ks := (getRingData r).1
  let initGood := ks.map (evalGluingWordVec dict W)
  let good := runGoodSchedule (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]! || !(evalMarkedWord16Vec dict W ms ks[i]!)

def wheelDReducible (cf : Conf) : Bool :=
  let ks := (getRingData cf.r).1
  let initGood := ks.map (extendsQ cf)
  let good := runGoodSchedule (matchTableN 10) cf.r initGood
  (List.range ks.size).all fun i => good[i]!

/-! ## 4. Bundled Per-Configuration Certificate Checkers -/

def checkLinearDCert (dict : PrimeDict) (W : GluingWordSpec) (cf : Conf) : Bool :=
  checkWordEmbed dict W cf &&
  tangleDReducible dict W cf.r &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 19) &&
  checkSym cf && checkLoop cf

def checkBowtieDCert (dict : PrimeDict) (B : BowtieWordSpec) (cf : Conf) : Bool :=
  checkBowtieEmbed dict B cf &&
  bowtieDReducible dict B cf.r &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 19) &&
  checkSym cf && checkLoop cf

def checkWheelDCert (cf : Conf) : Bool :=
  wheelDReducible cf &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 19) &&
  checkSym cf && checkLoop cf

def checkLinearCCert (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  tangleCReducible dict W ms cf.r &&
  admissibleX cf eqR eqI lbl &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 19) &&
  checkSym cf && checkLoop cf && checkRR cf

def checkLinearCFCert (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkLinearCCert dict W ms cf eqR eqI lbl &&
  foldSafeX cf eqR eqI lbl

def checkLinearCMCert (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) : Bool :=
  checkWordEmbed dict W cf &&
  checkMarkedWordEmbed dict W ms eqR eqI cf &&
  tangleCReducible dict W ms cf.r &&
  admissibleXM cf eqR eqI lbl &&
  decide (2 ≤ cf.r) && decide (cf.r ≤ 19) &&
  checkSym cf && checkLoop cf && checkRR cf

end FastTangleExec
