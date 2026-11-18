/-!
# DischargingCore: Pure Lean 4 `Window3Ball` + `Karp` + Register-Bitmask `PreparedDFS` Verifier

Exact, zero-stub, pure Lean 4 port of `fast_zero_charge_3b.cpp`:
1. Weighted mirror-closure check `checkWeightedMirrorClosed` for `Part3B` 3-ball rules.
2. Exact `Window3Ball` construction (`B_3(0)` spokes, hats, 2-ring shared/private fans, and 3-ring
   outer variables `300+m`, `400+3m+q`) and rule-fitting `buildUbTerms3B`.
3. Signed-weight 5-gram `maxsatSigned` solver and full `3,125`-entry `cp3125` + `625`-state
   Bellman–Ford `phi625` verifier `checkKarpAll`.
4. Complete dihedral-canonical link-word generators `genCanonLinksSmall` (`d = 5..8`) and
   `genCplusWordsKarp` (`d = 9..17`).
5. Exact `RotOcc` 2-ball embedding checker `verifyEmbWitness` (`active_586` membership, `Z`-ring
   degree-5 pinch union-find, host rotations `rf`, and `(sigma, shifts)` slot bijection).
6. Zero-allocation register-bitmask `PreparedDFS` branch-and-bound over `{5..9}` variable classes.

Zero `sorry`, zero `@[extern]`, zero custom axioms.
-/

namespace DischargingExec

structure Range where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr, Inhabited

@[inline] def Range.isFull (r : Range) : Bool :=
  r.lo == 5 && r.hi == 9

@[inline] def Range.contains (r : Range) (v : Nat) : Bool :=
  decide (r.lo ≤ v) && decide (v ≤ r.hi)

def cmpRange (a b : Range) : Ordering :=
  match compare a.lo b.lo with
  | .eq => compare a.hi b.hi
  | o   => o

structure Sub where
  sp   : Range
  hat  : Range
  fans : Array Range
deriving DecidableEq, Repr, Inhabited

def cmpArray {α : Type} (cmp : α → α → Ordering) (xs ys : Array α) : Ordering :=
  match compare xs.size ys.size with
  | .eq =>
    let rec go (i : Nat) : Ordering :=
      if h : i < xs.size then
        if h2 : i < ys.size then
          match cmp xs[i] ys[i] with
          | .eq => go (i + 1)
          | o   => o
        else .gt
      else .eq
    go 0
  | o => o

def cmpSub (a b : Sub) : Ordering :=
  match cmpRange a.sp b.sp with
  | .eq =>
    match cmpRange a.hat b.hat with
    | .eq => cmpArray cmpRange a.fans b.fans
    | o   => o
  | o => o

structure Part3B where
  nU     : Nat
  nV     : Nat
  weight : Int
  subsU  : Array Sub
  subsV  : Array Sub
deriving DecidableEq, Repr, Inhabited

def cmpPartKey (a b : Part3B) : Ordering :=
  match compare a.nU b.nU with
  | .eq =>
    match compare a.nV b.nV with
    | .eq =>
      match compare a.weight b.weight with
      | .eq =>
        match cmpArray cmpSub a.subsU b.subsU with
        | .eq => cmpArray cmpSub a.subsV b.subsV
        | o   => o
      | o => o
    | o => o
  | o => o

def mirrorSubsU (subs : Array Sub) : Array Sub :=
  let n := subs.size
  if n == 0 then #[]
  else
    Array.ofFn (n := n) fun ⟨k, _⟩ =>
      let idxSp := (4 + 2 * n - k) % n
      let idxHat := (5 + 2 * n - k) % n
      { sp   := subs[idxSp]!.sp
        hat  := subs[idxHat]!.hat
        fans := subs[idxSp]!.fans.reverse }

def mirrorSubsV (subs : Array Sub) : Array Sub :=
  let n := subs.size
  if n == 0 then #[]
  else
    Array.ofFn (n := n) fun ⟨k, _⟩ =>
      let idxSp := (2 * n - k) % n
      let idxHat := (1 + 2 * n - k) % n
      { sp   := subs[idxSp]!.sp
        hat  := subs[idxHat]!.hat
        fans := subs[idxSp]!.fans.reverse }

def mirrorPart3B (p : Part3B) : Part3B :=
  { nU     := p.nU
    nV     := p.nV
    weight := p.weight
    subsU  := mirrorSubsU p.subsU
    subsV  := mirrorSubsV p.subsV }

def checkWeightedMirrorClosed (parts : Array Part3B) : Bool :=
  let orig := parts.qsort (fun a b => cmpPartKey a b == .lt)
  let mirr := (parts.map mirrorPart3B).qsort (fun a b => cmpPartKey a b == .lt)
  orig == mirr

/-! ## 2. `Window3Ball` and `buildUbTerms3B` -/

def invalidV : Nat := 999999

@[inline] def npriv (L : Nat) : Nat :=
  if L == 5 then 0
  else if L ≥ 9 then 3
  else L - 5

structure Window3Ball where
  d      : Nat
  r2Len  : Nat
  link   : Array Nat
  rotU   : Array Nat
  rotW   : Array (Array Nat)
  seg    : Array (Array Nat)
  r2     : Array Nat
  inR2   : Array Bool
  r2Prev : Array Nat
  r2Next : Array Nat
  r2Idx  : Array Nat
deriving Inhabited

def mkWindow3Ball (d : Nat) (link : Array Nat) : Window3Ball := Id.run do
  let mut rotU : Array Nat := Array.mkEmpty d
  for i in [0:d] do
    rotU := rotU.push (1 + i)
  let mut rotW : Array (Array Nat) := Array.mkEmpty d
  let mut seg  : Array (Array Nat) := Array.mkEmpty d
  let mut r2   : Array Nat := #[]
  for i in [0:d] do
    let k := npriv link[i]!
    let sPrev := 1 + d + ((i + d - 1) % d)
    let sCur  := 1 + d + i
    let mut sgi : Array Nat := #[sPrev]
    for j in [1 : k + 1] do
      sgi := sgi.push (1 + 2 * d + 3 * i + (j - 1))
    sgi := sgi.push sCur
    seg := seg.push sgi

    let mut rwi : Array Nat := #[0, 1 + ((i + d - 1) % d)]
    for v in sgi do
      rwi := rwi.push v
    rwi := rwi.push (1 + ((i + 1) % d))
    rotW := rotW.push rwi

    for t in [0 : sgi.size - 1] do
      r2 := r2.push sgi[t]!

  let r2Len := r2.size
  let cap := 1 + 5 * d + 1
  let mut inR2   := Array.replicate cap false
  let mut r2Prev := Array.replicate cap invalidV
  let mut r2Next := Array.replicate cap invalidV
  let mut r2Idx  := Array.replicate cap 0
  for t in [0:r2Len] do
    let v := r2[t]!
    inR2   := inR2.set! v true
    r2Prev := r2Prev.set! v r2[(t + r2Len - 1) % r2Len]!
    r2Next := r2Next.set! v r2[(t + 1) % r2Len]!
    r2Idx  := r2Idx.set! v t
  return { d, r2Len, link, rotU, rotW, seg, r2, inR2, r2Prev, r2Next, r2Idx }

@[inline] def Window3Ball.tVarVertex (W : Window3Ball) (m : Nat) : Nat :=
  1 + 5 * W.d + m

@[inline] def Window3Ball.fVarVertex (W : Window3Ball) (m qIdx : Nat) : Nat :=
  1 + 5 * W.d + W.r2Len + 3 * m + qIdx

def Window3Ball.degInfo (W : Window3Ball) (v : Nat) : Option (Nat × Nat) :=
  if v == invalidV then some (2, 0)
  else if v == 0 then some (0, min W.d 9)
  else if 1 ≤ v && v ≤ W.d then some (0, W.link[v - 1]!)
  else if 1 + W.d ≤ v && v ≤ 2 * W.d then some (1, 100 + (v - 1 - W.d))
  else if 1 + 2 * W.d ≤ v && v < 1 + 5 * W.d then
    let q := v - 1 - 2 * W.d
    let i := q / 3
    let j := (q % 3) + 1
    if W.link[i]! ≥ 9 && j == 2 then none
    else some (1, 200 + 3 * i + (j - 1))
  else if v ≥ 1 + 5 * W.d then
    let off := v - (1 + 5 * W.d)
    if off < W.r2Len then some (1, 300 + off)
    else
      let foff := off - W.r2Len
      if foff < 3 * W.r2Len then some (1, 400 + foff)
      else none
  else none

def findInArray (xs : Array Nat) (target : Nat) : Option Nat := Id.run do
  for k in [0:xs.size] do
    if xs[k]! == target then return some k
  return none

def Window3Ball.succ (W : Window3Ball) (x y : Nat) : Option Nat :=
  if x == invalidV then some invalidV
  else if x == 0 then
    match findInArray W.rotU y with
    | some k => some W.rotU[(k + 1) % W.d]!
    | none   => none
  else if 1 ≤ x && x ≤ W.d then
    let L := W.rotW[x - 1]!
    match findInArray L y with
    | some k => some L[(k + 1) % L.size]!
    | none   => none
  else if x < W.inR2.size && W.inR2[x]! then
    let prev := W.r2Prev[x]!
    let nxt  := W.r2Next[x]!
    let mPrev := W.r2Idx[prev]!
    if 1 + W.d ≤ x && x ≤ 2 * W.d then
      let i := x - 1 - W.d
      let w1 := 1 + ((i + 1) % W.d)
      let w0 := 1 + i
      if y == w1 then some w0
      else if y == w0 then some prev
      else if y == prev then some (W.tVarVertex mPrev)
      else if y == nxt then some w1
      else some invalidV
    else
      let q := x - 1 - 2 * W.d
      let wi := 1 + (q / 3)
      if y == wi then some prev
      else if y == prev then some (W.tVarVertex mPrev)
      else if y == nxt then some wi
      else some invalidV
  else none

structure Cond where
  varCode : Nat
  lo      : Nat
  hi      : Nat
deriving DecidableEq, Repr, Inhabited

def cmpCond (a b : Cond) : Ordering :=
  match compare a.varCode b.varCode with
  | .eq =>
    match compare a.lo b.lo with
    | .eq => compare a.hi b.hi
    | o   => o
  | o => o

structure Inst where
  conds  : Array Cond
  hubW   : Int
  weight : Int
deriving Inhabited

/-- Tests `v` against `r`: returns `none` if impossible or if `open_flag` would trigger (`kind == 2`),
    otherwise returns updated `conds`. Note that rejecting `kind == 2` enforces `!open_flag`! -/
@[inline] def testVertex (W : Window3Ball) (v : Nat) (r : Range) (conds : Array Cond) :
    Option (Array Cond) :=
  if r.isFull then some conds
  else
    match W.degInfo v with
    | none => none
    | some (kind, val) =>
      if kind == 0 then
        if r.contains val then some conds else none
      else if kind == 1 then
        some (conds.push { varCode := val, lo := r.lo, hi := r.hi })
      else
        none

def collectInteriorFan (Rr : Array Nat) (hv hn : Nat) : Option (Array Nat) := Id.run do
  let rsz := Rr.size
  let some idxHv := findInArray Rr hv | return none
  let mut t := (idxHv + 1) % rsz
  let mut F : Array Nat := #[]
  let mut guard := 0
  while Rr[t]! != hn do
    F := F.push Rr[t]!
    t := (t + 1) % rsz
    guard := guard + 1
    if guard > rsz then return none
  return some F

def fitSubs3B (W : Window3Ball) (h : Nat) (subs : Array Sub) (a : Nat)
    (conds0 : Array Cond) : Option (Array Cond) := Id.run do
  let S := if h == 0 then W.rotU else W.rotW[h - 1]!
  let n := subs.size
  if S.size != n then return none
  let mut conds := conds0
  for j in [0:n] do
    let sb := subs[j]!
    let x  := S[(a + j) % n]!
    let xp := S[(a + j + n - 1) % n]!
    let xn := S[(a + j + 1) % n]!
    let some c1 := testVertex W x sb.sp conds | return none
    conds := c1
    if !sb.hat.isFull then
      let some sx := W.succ x xp | return none
      let some c2 := testVertex W sx sb.hat conds | return none
      conds := c2
    let mut anyFan := false
    for f in sb.fans do
      if !f.isFull then anyFan := true
    if anyFan then
      if x == 0 || (1 ≤ x && x ≤ W.d) then
        let some hv := W.succ x xp | return none
        let some hn := W.succ xn x | return none
        let Rr := if x == 0 then W.rotU else W.rotW[x - 1]!
        let some F := collectInteriorFan Rr hv hn | return none
        if F.size != sb.fans.size then return none
        for fi in [0:F.size] do
          let some cf := testVertex W F[fi]! sb.fans[fi]! conds | return none
          conds := cf
      else
        if !(sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8) then return none
        let nf := sb.sp.lo - 5
        if sb.fans.size != nf then return none
        if !(x < W.inR2.size && W.inR2[x]!) then return none
        let m := W.r2Idx[x]!
        let mPrev := W.r2Idx[W.r2Prev[x]!]!
        if 1 ≤ xp && xp ≤ W.d then
          let some cf0 := testVertex W (W.tVarVertex mPrev) sb.fans[0]! conds | return none
          conds := cf0
          for fi in [1:nf] do
            let some cfi := testVertex W (W.fVarVertex m (fi - 1)) sb.fans[fi]! conds | return none
            conds := cfi
        else if 1 ≤ xn && xn ≤ W.d then
          for fi in [0 : nf - 1] do
            let some cfi := testVertex W (W.fVarVertex m fi) sb.fans[fi]! conds | return none
            conds := cfi
          let some cfl := testVertex W (W.tVarVertex m) sb.fans[nf - 1]! conds | return none
          conds := cfl
        else
          for fi in [0:nf] do
            let some cfi := testVertex W (W.fVarVertex m fi) sb.fans[fi]! conds | return none
            conds := cfi
  return some conds

def mergeAndCheckConds (conds0 : Array Cond) : Option (Array Cond) := Id.run do
  if conds0.isEmpty then return some #[]
  let sorted := conds0.qsort (fun a b => cmpCond a b == .lt)
  let mut out : Array Cond := #[sorted[0]!]
  for i in [1:sorted.size] do
    let cur := sorted[i]!
    let prev := out[out.size - 1]!
    if cur == prev then
      continue
    else if cur.varCode == prev.varCode then
      let lo := max prev.lo cur.lo
      let hi := min prev.hi cur.hi
      if lo > hi then return none
      out := out.set! (out.size - 1) { varCode := prev.varCode, lo, hi }
    else
      out := out.push cur
  return some out

def fitEdgeRule3B (W : Window3Ball) (hU aU hV aV : Nat) (part : Part3B) : Option (Array Cond) := do
  if part.nU > 0 then
    let su := if hU == 0 then W.d else W.link[hU - 1]!
    if su != part.nU then none else pure ()
  if part.nV > 0 then
    let sv := if hV == 0 then W.d else W.link[hV - 1]!
    if sv != part.nV then none else pure ()
  let c1 ← if part.nU > 0 then fitSubs3B W hU part.subsU aU #[] else some #[]
  let c2 ← if part.nV > 0 then fitSubs3B W hV part.subsV aV c1 else some c1
  mergeAndCheckConds c2

def buildUbTerms3B (W : Window3Ball) (parts : Array Part3B) :
    Option (Array Inst × Array Inst) := Id.run do
  let mut plusTerms  : Array Inst := #[]
  let mut minusTerms : Array Inst := #[]
  if 5 ≤ W.d && W.d ≤ 8 then
    for p in parts do
      if p.nU == W.d && p.weight != 0 then
        for i in [0:W.d] do
          if !(p.nV > 0 && W.link[i]! != p.nV) then
            let aU := (i + W.d - 2) % W.d
            if let some conds := fitEdgeRule3B W 0 aU (1 + i) 0 p then
              if p.weight > 0 then
                minusTerms := minusTerms.push { conds, hubW := -1, weight := p.weight }
              else
                plusTerms := plusTerms.push { conds, hubW := -1, weight := -p.weight }
  for i in [0:W.d] do
    let L := W.link[i]!
    if L ≤ 8 then
      for p in parts do
        if p.nU == L && p.weight != 0 && !(p.nV > 0 && W.d != p.nV) then
          let aU := L - 2
          if let some conds := fitEdgeRule3B W (1 + i) aU 0 i p then
            if p.weight > 0 then
              plusTerms := plusTerms.push { conds, hubW := (i : Int), weight := p.weight }
            else
              minusTerms := minusTerms.push { conds, hubW := (i : Int), weight := -p.weight }
  return some (plusTerms, minusTerms)

/-! ## 3. Bitmask Helpers (`UInt64`, `Mask128`, `Mask256`) -/

structure Mask128 where
  w0 : UInt64
  w1 : UInt64
deriving DecidableEq, Inhabited

structure Mask256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
deriving DecidableEq, Inhabited

@[inline] def Mask128.zero : Mask128 := ⟨0, 0⟩
@[inline] def Mask256.zero : Mask256 := ⟨0, 0, 0, 0⟩

@[inline] def Mask128.isNonZero (m : Mask128) : Bool :=
  m.w0 != 0 || m.w1 != 0

@[inline] def Mask128.and (a b : Mask128) : Mask128 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1⟩

@[inline] def Mask128.andNot (a b : Mask128) : Mask128 :=
  ⟨a.w0 &&& ~~~b.w0, a.w1 &&& ~~~b.w1⟩

def Mask128.setBit (m : Mask128) (idx : Nat) : Mask128 :=
  if idx < 64 then ⟨m.w0 ||| ((1 : UInt64) <<< idx.toUInt64), m.w1⟩
  else ⟨m.w0, m.w1 ||| ((1 : UInt64) <<< (idx - 64).toUInt64)⟩

@[inline] def Mask256.and (a b : Mask256) : Mask256 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

@[inline] def Mask256.andNot (a b : Mask256) : Mask256 :=
  ⟨a.w0 &&& ~~~b.w0, a.w1 &&& ~~~b.w1, a.w2 &&& ~~~b.w2, a.w3 &&& ~~~b.w3⟩

def Mask256.setBit (m : Mask256) (idx : Nat) : Mask256 :=
  if idx < 64 then ⟨m.w0 ||| ((1 : UInt64) <<< idx.toUInt64), m.w1, m.w2, m.w3⟩
  else if idx < 128 then ⟨m.w0, m.w1 ||| ((1 : UInt64) <<< (idx - 64).toUInt64), m.w2, m.w3⟩
  else if idx < 192 then ⟨m.w0, m.w1, m.w2 ||| ((1 : UInt64) <<< (idx - 128).toUInt64), m.w3⟩
  else ⟨m.w0, m.w1, m.w2, m.w3 ||| ((1 : UInt64) <<< (idx - 192).toUInt64)⟩

def lowMask64 (n : Nat) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  let lim := min n 64
  for i in [0:lim] do
    m := m ||| ((1 : UInt64) <<< i.toUInt64)
  return m

def Mask256.lowBits (n : Nat) : Mask256 :=
  ⟨lowMask64 n,
   if n > 64 then lowMask64 (n - 64) else 0,
   if n > 128 then lowMask64 (n - 128) else 0,
   if n > 192 then lowMask64 (n - 192) else 0⟩

@[inline] def sumMask64Aux : Nat → UInt64 → Array Int → Nat → Int → Int
  | 0, _, _, _, acc => acc
  | fuel + 1, x, ws, idx, acc =>
    if x == 0 then acc
    else if (x &&& 0xFF) == 0 then
      sumMask64Aux fuel (x >>> 8) ws (idx + 8) acc
    else
      let acc' := if (x &&& 1) != 0 then acc + ws[idx]! else acc
      sumMask64Aux fuel (x >>> 1) ws (idx + 1) acc'

@[inline] def sumMask64 (x : UInt64) (ws : Array Int) (off : Nat) : Int :=
  if x == 0 then 0 else sumMask64Aux 64 x ws off 0

@[inline] def sumMask256 (m : Mask256) (ws : Array Int) : Int :=
  sumMask64 m.w0 ws 0 +
  sumMask64 m.w1 ws 64 +
  sumMask64 m.w2 ws 128 +
  sumMask64 m.w3 ws 192

/-! ## 4. `maxsatSigned` & Full Karp `3,125 + 625` Verifier -/

def uniqueSortedNats (xs : Array Nat) : Array Nat := Id.run do
  if xs.isEmpty then return #[]
  let s := xs.qsort (· < ·)
  let mut out := #[s[0]!]
  for i in [1:s.size] do
    if s[i]! != out[out.size - 1]! then
      out := out.push s[i]!
  return out

def maxsatSigned (plusW2 minusW2 : Array Inst) : Option Int := Id.run do
  if plusW2.size > 256 || minusW2.size > 64 then return none
  let mut rawVars : Array Nat := #[]
  for I in plusW2 do
    for c in I.conds do rawVars := rawVars.push c.varCode
  for I in minusW2 do
    for c in I.conds do rawVars := rawVars.push c.varCode
  let names := uniqueSortedNats rawVars
  let nv := names.size

  let mut wPlus : Array Int := Array.mkEmpty plusW2.size
  let mut initP : Int := 0
  let mut killP : Array (Array Mask256) := Array.replicate nv (Array.replicate 5 Mask256.zero)
  for t in [0:plusW2.size] do
    let w := plusW2[t]!.weight
    wPlus := wPlus.push w
    initP := initP + w
    for c in plusW2[t]!.conds do
      let some k := findInArray names c.varCode | return none
      let mut row := killP[k]!
      for vi in [0:5] do
        let val := 5 + vi
        if !(c.lo ≤ val && val ≤ c.hi) then
          row := row.set! vi (row[vi]!.setBit t)
      killP := killP.set! k row

  let mut wMinus : Array Int := Array.mkEmpty minusW2.size
  let mut initSureM : Int := 0
  let mut initAliveM : UInt64 := 0
  let mut finishM : Array UInt64 := Array.replicate nv 0
  let mut killM : Array (Array UInt64) := Array.replicate nv (Array.replicate 5 0)
  for t in [0:minusW2.size] do
    let w := minusW2[t]!.weight
    wMinus := wMinus.push w
    if minusW2[t]!.conds.isEmpty then
      initSureM := initSureM + w
    else
      initAliveM := initAliveM ||| ((1 : UInt64) <<< t.toUInt64)
      let mut maxK := 0
      for c in minusW2[t]!.conds do
        let some k := findInArray names c.varCode | return none
        if k > maxK then maxK := k
        let mut row := killM[k]!
        for vi in [0:5] do
          let val := 5 + vi
          if !(c.lo ≤ val && val ≤ c.hi) then
            row := row.set! vi (row[vi]! ||| ((1 : UInt64) <<< t.toUInt64))
        killM := killM.set! k row
      finishM := finishM.set! maxK (finishM[maxK]! ||| ((1 : UInt64) <<< t.toUInt64))

  let rec search (rem k : Nat) (curP curM : Int) (aliveP : Mask256) (aliveM : UInt64)
      (best : Int) : Int :=
    if curP - curM ≤ best then best
    else
      match rem with
      | 0 => curP - curM
      | rem' + 1 =>
        let rowKP := killP[k]!
        let rowKM := killM[k]!
        let finM  := finishM[k]!
        let step (vi : Nat) (bAcc : Int) : Int :=
          let deadPNow := aliveP.and rowKP[vi]!
          let np := curP - sumMask256 deadPNow wPlus
          let nextAliveP := aliveP.andNot rowKP[vi]!
          let nextAliveM := aliveM &&& ~~~rowKM[vi]!
          let satMNow := nextAliveM &&& finM
          let nm := curM + sumMask64 satMNow wMinus 0
          search rem' (k + 1) np nm nextAliveP nextAliveM bAcc
        let b0 := step 0 best
        let b1 := step 1 b0
        let b2 := step 2 b1
        let b3 := step 3 b2
        step 4 b3

  let sentinel : Int := -1000000000
  let ans := search nv 0 initP initSureM (Mask256.lowBits plusW2.size) initAliveM sentinel
  return some (if ans == sentinel then 0 else ans)

def checkKarpAll (parts : Array Part3B) (cp3125 phi625 : Array Int) (lambdaMax : Int) : Bool := Id.run do
  if cp3125.size != 3125 || phi625.size != 625 then return false
  for a in [0:5] do
    for b in [0:5] do
      for c in [0:5] do
        for d in [0:5] do
          for e in [0:5] do
            let idx := a * 625 + b * 125 + c * 25 + d * 5 + e
            let cp := cp3125[idx]!
            let val ←
              if c + 5 ≤ 8 then
                let W := mkWindow3Ball 10 #[a + 5, b + 5, c + 5, d + 5, e + 5, 5, 5, 5, 5, 5]
                match buildUbTerms3B W parts with
                | none => return false
                | some (plusT, minusT) =>
                  let pw2 := plusT.filter (fun I => I.hubW == 2)
                  let mw2 := minusT.filter (fun I => I.hubW == 2)
                  match maxsatSigned pw2 mw2 with
                  | none => return false
                  | some v => pure v
              else
                pure (0 : Int)
            if val > cp then return false
            let x := a * 125 + b * 25 + c * 5 + d
            let y := b * 125 + c * 25 + d * 5 + e
            if cp + phi625[y]! - phi625[x]! > lambdaMax then return false
  return true

/-! ## 5. Complete Dihedral-Canonical Link-Word Enumeration (`d = 5..8` and `d = 9..17`) -/

def cmpLexNat (xs ys : Array Nat) : Ordering :=
  cmpArray compare xs ys

def isCanonLink (w : Array Nat) : Bool := Id.run do
  let d := w.size
  for r in [0:d] do
    let rot := Array.ofFn (n := d) fun ⟨i, _⟩ => w[(i + r) % d]!
    if cmpLexNat rot w == .lt then return false
    let rev := Array.ofFn (n := d) fun ⟨i, _⟩ => w[(r + d - (i % d)) % d]!
    if cmpLexNat rev w == .lt then return false
  return true

def genCanonLinksSmall (d : Nat) : Array (Array Nat) :=
  let rec go (rem k : Nat) (cur : Array Nat) (acc : Array (Array Nat)) : Array (Array Nat) :=
    match rem with
    | 0 => if isCanonLink cur then acc.push cur else acc
    | rem' + 1 =>
      let lo := if k == 0 then 5 else cur[0]!
      let step (v : Nat) (a : Array (Array Nat)) : Array (Array Nat) :=
        if v < lo then a else go rem' (k + 1) (cur.set! k v) a
      let a5 := step 5 acc
      let a6 := step 6 a5
      let a7 := step 7 a6
      let a8 := step 8 a7
      step 9 a8
  go d 0 (Array.replicate d 5) #[]

def genCplusWordsKarp (d : Nat) (scaleM : Int) (cp3125 phi625 : Array Int) : Array (Array Nat) := Id.run do
  let negInf : Int := -1000000000000000
  let mut eShift : Array Int := Array.replicate 3125 0
  let mut emaxCenter : Array Int := Array.replicate 10 negInf
  let mut emaxAll : Int := negInf
  for a in [0:5] do
    for b in [0:5] do
      for c in [0:5] do
        for dd in [0:5] do
          for e in [0:5] do
            let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
            let x := a * 125 + b * 25 + c * 5 + dd
            let y := b * 125 + c * 25 + dd * 5 + e
            let es := cp3125[idx]! + phi625[y]! - phi625[x]!
            eShift := eShift.set! idx es
            if es > emaxCenter[c + 5]! then emaxCenter := emaxCenter.set! (c + 5) es
            if es > emaxAll then emaxAll := es

  let baseQ : Int := scaleM * (6 - (d : Int))
  let partialBound (L : Array Nat) (k : Nat) : Int := Id.run do
    let mut s := baseQ
    for i in [0:d] do
      if i ≥ 2 && i + 2 < k then
        let idx := (L[i - 2]! - 5) * 625 + (L[i - 1]! - 5) * 125 + (L[i]! - 5) * 25 +
                   (L[i + 1]! - 5) * 5 + (L[i + 2]! - 5)
        s := s + eShift[idx]!
      else if i < k then
        s := s + emaxCenter[L[i]!]!
      else
        s := s + emaxAll
    return s

  let rec go (rem k : Nat) (L : Array Nat) (acc : Array (Array Nat)) : Array (Array Nat) :=
    match rem with
    | 0 =>
      if !isCanonLink L then acc
      else
        let cyc := Id.run do
          let mut s := baseQ
          for i in [0:d] do
            let idx := (L[(i + d - 2) % d]! - 5) * 625 +
                       (L[(i + d - 1) % d]! - 5) * 125 +
                       (L[i]! - 5) * 25 +
                       (L[(i + 1) % d]! - 5) * 5 +
                       (L[(i + 2) % d]! - 5)
            s := s + cp3125[idx]!
          return s
        if cyc ≥ 0 then acc.push L else acc
    | rem' + 1 =>
      let lo := if k == 0 then 5 else L[0]!
      let step (v : Nat) (a : Array (Array Nat)) : Array (Array Nat) :=
        if v < lo then a
        else
          let L' := L.set! k v
          if partialBound L' (k + 1) ≥ 0 then go rem' (k + 1) L' a else a
      let a5 := step 5 acc
      let a6 := step 6 a5
      let a7 := step 7 a6
      let a8 := step 8 a7
      step 9 a8

  return go d 0 (Array.replicate d 5) #[]

/-! ## 6. Exact `RotOcc` Embedding Verifier on `B_2(0)` -/

structure ConfigSpec where
  id   : Nat
  ring : Nat
  m    : Nat
  deg  : Array Nat
  /-- `(false, b)` for interior `'I' b`, `(true, t)` for ring `'R' t`. -/
  rot  : Array (Array (Bool × Nat))
deriving Inhabited

structure EmbCert where
  cfgId  : Nat
  phi    : Array Nat
  sigma  : Int
  shifts : Array Nat
deriving Inhabited

def ufFindAux : Nat → Array Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, uf, x =>
    let p := uf[x]!
    if p == x then x else ufFindAux fuel uf p

@[inline] def ufFind (uf : Array Nat) (x : Nat) : Nat :=
  ufFindAux uf.size uf x

def allDistinctNat (xs : Array Nat) : Bool := Id.run do
  for i in [0:xs.size] do
    for j in [i + 1 : xs.size] do
      if xs[i]! == xs[j]! then return false
  return true

/-- Verifies that `ec` is an active-586 configuration embedding passing `check_rot_ok` on `(d, link)`
    and returns its sorted `(varCode, degReq)` requirement array `req`. -/
def verifyEmbWitness (d : Nat) (link : Array Nat) (relVars : Array Nat)
    (cfgsById : Array (Option ConfigSpec)) (ec : EmbCert) : Option (Array (Nat × Nat)) := Id.run do
  if ec.cfgId ≥ cfgsById.size then return none
  let some cfg := cfgsById[ec.cfgId]! | return none
  let m := cfg.m
  if ec.phi.size != m || ec.shifts.size != m then return none
  if !(ec.sigma == 1 || ec.sigma == -1) then return none
  if !allDistinctNat ec.phi then return none

  -- Build Z around B_2(0)
  let mut Z : Array Nat := #[]
  for i in [0:d] do
    let L := link[i]!
    if L == 9 then
      Z := Z.push (1 + 2 * d + 3 * i + 0)
      Z := Z.push (1000 + 2 * i + 0)
      Z := Z.push (1000 + 2 * i + 1)
      Z := Z.push (1 + 2 * d + 3 * i + 2)
      Z := Z.push (1 + d + i)
    else
      for j in [1 : L - 5 + 1] do
        Z := Z.push (1 + 2 * d + 3 * i + (j - 1))
      Z := Z.push (1 + d + i)
  let M := Z.size
  if M == 0 then return none

  let mut uf := Array.ofFn (n := M) fun ⟨i, _⟩ => i
  for a in [0:m] do
    let h := ec.phi[a]!
    if 1 + d ≤ h && h < 1 + 2 * d && cfg.deg[a]! == 5 then
      let some t := findInArray Z h | return none
      let ra := ufFind uf ((t + M - 1) % M)
      let rb := ufFind uf t
      if ra != rb then uf := uf.set! rb ra

  let mut nextFresh : Nat := 3000
  let mut rf : Array (Array Nat) := Array.mkEmpty m
  let mut req : Array (Nat × Nat) := #[]

  for a in [0:m] do
    let h := ec.phi[a]!
    let g := cfg.deg[a]!
    let mut r : Array Nat := #[]
    if h == 0 then
      if d != g then return none
      for i in [0:d] do r := r.push (1 + i)
    else if 1 ≤ h && h ≤ d then
      let i := h - 1
      if link[i]! > 8 || link[i]! != g then return none
      r := r.push 0
      r := r.push (1 + ((i + d - 1) % d))
      r := r.push (1 + d + ((i + d - 1) % d))
      for j in [1 : link[i]! - 5 + 1] do
        r := r.push (1 + 2 * d + 3 * i + (j - 1))
      r := r.push (1 + d + i)
      r := r.push (1 + ((i + 1) % d))
    else if 1 + d ≤ h && h < 1 + 2 * d then
      if g < 5 || g > 8 then return none
      let i := h - 1 - d
      let vc := 100 + i
      if (findInArray relVars vc).isNone then return none
      req := req.push (vc, g)
      let some t := findInArray Z h | return none
      r := r.push Z[(t + 1) % M]!
      r := r.push (1 + ((i + 1) % d))
      r := r.push (1 + i)
      r := r.push Z[(t + M - 1) % M]!
      if g == 5 then
        r := r.push (2000 + ufFind uf ((t + M - 1) % M))
      else
        r := r.push (2000 + ufFind uf ((t + M - 1) % M))
        for _ in [0 : g - 6] do
          r := r.push nextFresh
          nextFresh := nextFresh + 1
        r := r.push (2000 + ufFind uf t)
    else if 1 + 2 * d ≤ h && h < 1 + 5 * d then
      if g < 5 || g > 8 then return none
      let q := h - 1 - 2 * d
      let i := q / 3
      let j := (q % 3) + 1
      if link[i]! ≥ 9 && j == 2 then return none
      let vc := 200 + q
      if (findInArray relVars vc).isNone then return none
      req := req.push (vc, g)
      let some t := findInArray Z h | return none
      r := r.push Z[(t + 1) % M]!
      r := r.push (1 + i)
      r := r.push Z[(t + M - 1) % M]!
      r := r.push (2000 + ufFind uf ((t + M - 1) % M))
      for _ in [0 : g - 5] do
        r := r.push nextFresh
        nextFresh := nextFresh + 1
      r := r.push (2000 + ufFind uf t)
    else
      return none

    if r.size != g || !allDistinctNat r then return none
    rf := rf.push r

  -- Check shifts + sigma slot bijection and ring disjointness/consistency
  let mut rho : Array Int := Array.replicate cfg.ring (-1)
  for a in [0:m] do
    let g := cfg.deg[a]!
    let sh := ec.shifts[a]!
    if sh ≥ g then return none
    let rc := cfg.rot[a]!
    if rc.size != g then return none
    let rfa := rf[a]!
    for k in [0:g] do
      let idx := Int.toNat (((sh : Int) + ec.sigma * (k : Int)).emod (g : Int))
      let fv := rfa[idx]!
      let (isRing, val) := rc[k]!
      if !isRing then
        if val ≥ m || fv != ec.phi[val]! then return none
      else
        if (findInArray ec.phi fv).isSome then return none
        if val ≥ cfg.ring then return none
        let curRho := rho[val]!
        if curRho == -1 then
          rho := rho.set! val (fv : Int)
        else if curRho != (fv : Int) then
          return none

  let reqSorted := req.qsort (fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2 < b.2)
  for i in [1:reqSorted.size] do
    if reqSorted[i]!.1 == reqSorted[i - 1]!.1 then return none
  return some reqSorted

/-! ## 7. Register-Bitmask `PreparedDFS` Verifier -/

def siteKey (c : Nat) : Nat × Nat × Nat :=
  if c < 200 then (c - 100, 0, 0)
  else if c < 300 then ((c - 200) / 3, 1, (c - 200) % 3)
  else if c < 400 then (1000 + (c - 300), 2, 0)
  else (2000 + (c - 400) / 3, 3, (c - 400) % 3)

def siteKeyLt (a b : Nat) : Bool :=
  let (a0, a1, a2) := siteKey a
  let (b0, b1, b2) := siteKey b
  if a0 != b0 then a0 < b0
  else if a1 != b1 then a1 < b1
  else a2 < b2

def classesOf (v : Nat) (allc : Array Inst) : Array (Array Nat) := Id.run do
  let mut ts : Array (Nat × Nat) := #[]
  for inst in allc do
    for cd in inst.conds do
      if cd.varCode == v then ts := ts.push (cd.lo, cd.hi)
  let pat (x : Nat) : Array Bool :=
    ts.map fun (lo, hi) => decide (lo ≤ x) && decide (x ≤ hi)
  let p9 := pat 9
  let mut c9 : Array Nat := #[]
  for x in #[5, 6, 7, 8, 9] do
    if pat x == p9 then c9 := c9.push x
  let mut out : Array (Array Nat) := #[c9]
  for x in #[5, 6, 7, 8] do
    if pat x != p9 then out := out.push #[x]
  return out

def verifyWordDFS (d : Nat) (link : Array Nat) (base : Int)
    (plusT minusT : Array Inst) (cfgsById : Array (Option ConfigSpec))
    (embs : Array EmbCert) : Bool := Id.run do
  if plusT.size > 256 || minusT.size > 64 || embs.size > 128 then return false
  let allc := plusT ++ minusT
  let mut rawVars : Array Nat := #[]
  for I in allc do
    for cd in I.conds do rawVars := rawVars.push cd.varCode
  let uniqVars := uniqueSortedNats rawVars
  let vars := uniqVars.qsort siteKeyLt
  let nv := vars.size

  -- Verify every supplied embedding and collect its sorted reqs
  let mut reqsList : Array (Array (Nat × Nat)) := Array.mkEmpty embs.size
  for ec in embs do
    let some rq := verifyEmbWitness d link vars cfgsById ec | return false
    reqsList := reqsList.push rq

  let mut classes : Array (Array (Array Nat)) := Array.mkEmpty nv
  for k in [0:nv] do
    classes := classes.push (classesOf vars[k]! allc)

  -- Build plusT masks
  let mut wPlus : Array Int := Array.mkEmpty plusT.size
  let mut initPlusSum : Int := 0
  let mut killPlus : Array (Array Mask256) := Array.mkEmpty nv
  for k in [0:nv] do
    killPlus := killPlus.push (Array.replicate classes[k]!.size Mask256.zero)
  for t in [0:plusT.size] do
    let w := plusT[t]!.weight
    wPlus := wPlus.push w
    initPlusSum := initPlusSum + w
    for cd in plusT[t]!.conds do
      let some k := findInArray vars cd.varCode | return false
      let mut row := killPlus[k]!
      let clsK := classes[k]!
      for b in [0:clsK.size] do
        let rep := clsK[b]![0]!
        if !(cd.lo ≤ rep && rep ≤ cd.hi) then
          row := row.set! b (row[b]!.setBit t)
      killPlus := killPlus.set! k row

  -- Build minusT masks
  let mut wMinus : Array Int := Array.mkEmpty minusT.size
  let mut initSureMinus : Int := 0
  let mut initAliveM : UInt64 := 0
  let mut finishM : Array UInt64 := Array.replicate nv 0
  let mut killMinus : Array (Array UInt64) := Array.mkEmpty nv
  for k in [0:nv] do
    killMinus := killMinus.push (Array.replicate classes[k]!.size 0)
  for t in [0:minusT.size] do
    let w := minusT[t]!.weight
    wMinus := wMinus.push w
    if minusT[t]!.conds.isEmpty then
      initSureMinus := initSureMinus + w
    else
      initAliveM := initAliveM ||| ((1 : UInt64) <<< t.toUInt64)
      let mut maxK := 0
      for cd in minusT[t]!.conds do
        let some k := findInArray vars cd.varCode | return false
        if k > maxK then maxK := k
        let mut row := killMinus[k]!
        let clsK := classes[k]!
        for b in [0:clsK.size] do
          let rep := clsK[b]![0]!
          if !(cd.lo ≤ rep && rep ≤ cd.hi) then
            row := row.set! b (row[b]! ||| ((1 : UInt64) <<< t.toUInt64))
        killMinus := killMinus.set! k row
      finishM := finishM.set! maxK (finishM[maxK]! ||| ((1 : UInt64) <<< t.toUInt64))

  -- Build embedding requirement masks (readyEmb[depth] has bit r = 1 iff all reqs of r are at < depth)
  let mut initAliveR : Mask128 := Mask128.zero
  let mut readyEmb : Array Mask128 := Array.replicate (nv + 1) Mask128.zero
  let mut killEmb : Array (Array Mask128) := Array.mkEmpty nv
  for k in [0:nv] do
    killEmb := killEmb.push (Array.replicate classes[k]!.size Mask128.zero)
  for r in [0:reqsList.size] do
    let rq := reqsList[r]!
    let mut validInVars := true
    let mut minReadyDepth := 0
    for (vc, degReq) in rq do
      match findInArray vars vc with
      | none => validInVars := false
      | some k =>
        if k + 1 > minReadyDepth then minReadyDepth := k + 1
        let mut row := killEmb[k]!
        let clsK := classes[k]!
        for b in [0:clsK.size] do
          let S := clsK[b]!
          if !(S.size == 1 && S[0]! == degReq) then
            row := row.set! b (row[b]!.setBit r)
        killEmb := killEmb.set! k row
    if validInVars then
      initAliveR := initAliveR.setBit r
      for dep in [minReadyDepth : nv + 1] do
        readyEmb := readyEmb.set! dep (readyEmb[dep]!.setBit r)

  -- Each variable's partition of {5, 6, 7, 8, 9} has 1 ≤ nb ≤ 5 classes
  for k in [0:nv] do
    if classes[k]!.size == 0 || classes[k]!.size > 5 then return false

  let rec dfs (rem depth : Nat) (curP curM : Int) (aliveP : Mask256) (aliveM : UInt64)
      (aliveR : Mask128) : Bool :=
    if base + curP - curM ≤ 0 then true
    else if (aliveR.and readyEmb[depth]!).isNonZero then true
    else
      match rem with
      | 0 => false
      | rem' + 1 =>
        let rowKP := killPlus[depth]!
        let rowKM := killMinus[depth]!
        let rowKR := killEmb[depth]!
        let finM  := finishM[depth]!
        let nb    := classes[depth]!.size
        let stepB (b : Nat) : Bool :=
          if b ≥ nb then true
          else
            let deadPNow := aliveP.and rowKP[b]!
            let np := curP - sumMask256 deadPNow wPlus
            let nextAliveP := aliveP.andNot rowKP[b]!
            let nextAliveM := aliveM &&& ~~~rowKM[b]!
            let satMNow := nextAliveM &&& finM
            let nm := curM + sumMask64 satMNow wMinus 0
            let nextAliveR := aliveR.andNot rowKR[b]!
            dfs rem' (depth + 1) np nm nextAliveP nextAliveM nextAliveR
        stepB 0 && stepB 1 && stepB 2 && stepB 3 && stepB 4

  return dfs nv 0 initPlusSum initSureMinus (Mask256.lowBits plusT.size) initAliveM initAliveR

/-! ## 8. Compact 3-Hex-Digit Certificate Stream Decoder & Degree Shard Verifier -/

@[inline] def hexNib (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else none

@[inline] def readHex3 (bs : ByteArray) (pos : Nat) : Option Nat :=
  if pos + 3 > bs.size then none
  else
    match hexNib (bs.get! pos), hexNib (bs.get! (pos + 1)), hexNib (bs.get! (pos + 2)) with
    | some h2, some h1, some h0 => some (h2 * 256 + h1 * 16 + h0)
    | _, _, _ => none

@[inline] def readHex6 (bs : ByteArray) (pos : Nat) : Option Nat :=
  match readHex3 bs pos, readHex3 bs (pos + 3) with
  | some hi, some lo => some (hi * 4096 + lo)
  | _, _ => none

def decodeSubsAux (bs : ByteArray) (pos0 n : Nat) : Option (Array Sub × Nat) := Id.run do
  let mut pos := pos0
  let mut subs : Array Sub := Array.mkEmpty n
  for _ in [0:n] do
    let some slo := readHex3 bs pos | return none
    let some shi := readHex3 bs (pos + 3) | return none
    let some hlo := readHex3 bs (pos + 6) | return none
    let some hhi := readHex3 bs (pos + 9) | return none
    let some nf  := readHex3 bs (pos + 12) | return none
    pos := pos + 15
    let mut fans : Array Range := Array.mkEmpty nf
    for _ in [0:nf] do
      let some flo := readHex3 bs pos | return none
      let some fhi := readHex3 bs (pos + 3) | return none
      pos := pos + 6
      fans := fans.push ⟨flo, fhi⟩
    subs := subs.push ⟨⟨slo, shi⟩, ⟨hlo, hhi⟩, fans⟩
  return some (subs, pos)

def decodeRulesHex (hexStr : String) : Array Part3B := Id.run do
  let bs := hexStr.toUTF8
  let some nParts := readHex3 bs 0 | return #[]
  let mut pos := 3
  let mut out : Array Part3B := Array.mkEmpty nParts
  for _ in [0:nParts] do
    let some nU := readHex3 bs pos | return #[]
    let some nV := readHex3 bs (pos + 3) | return #[]
    let some wCode := readHex6 bs (pos + 6) | return #[]
    pos := pos + 12
    let weight : Int := (wCode : Int) - 1000000
    let some (su, pos1) := decodeSubsAux bs pos nU | return #[]
    pos := pos1
    let some (sv, pos2) := (if nV > 0 then decodeSubsAux bs pos nV else some (#[], pos)) | return #[]
    pos := pos2
    out := out.push { nU, nV, weight, subsU := su, subsV := sv }
  if pos != bs.size then return #[]
  return out

def decodeCfgsHex (hexStr : String) : Array (Option ConfigSpec) := Id.run do
  let bs := hexStr.toUTF8
  let some nSlots := readHex3 bs 0 | return #[]
  let mut pos := 3
  let mut out : Array (Option ConfigSpec) := Array.mkEmpty nSlots
  for cid in [0:nSlots] do
    let some flag := readHex3 bs pos | return #[]
    pos := pos + 3
    if flag == 0 then
      out := out.push none
    else
      let some ring := readHex3 bs pos | return #[]
      let some m := readHex3 bs (pos + 3) | return #[]
      pos := pos + 6
      let mut deg : Array Nat := Array.mkEmpty m
      for _ in [0:m] do
        let some dg := readHex3 bs pos | return #[]
        pos := pos + 3
        deg := deg.push dg
      let mut rot : Array (Array (Bool × Nat)) := Array.mkEmpty m
      for a in [0:m] do
        let g := deg[a]!
        let mut row : Array (Bool × Nat) := Array.mkEmpty g
        for _ in [0:g] do
          let some rk := readHex3 bs pos | return #[]
          let some rv := readHex3 bs (pos + 3) | return #[]
          pos := pos + 6
          row := row.push (rk == 1, rv)
        rot := rot.push row
      out := out.push (some { id := cid, ring, m, deg, rot })
  if pos != bs.size then return #[]
  return out

def decodeSignedHex6Array (hexStr : String) : Array Int := Id.run do
  let bs := hexStr.toUTF8
  let some n := readHex6 bs 0 | return #[]
  let mut pos := 6
  let mut out : Array Int := Array.mkEmpty n
  for _ in [0:n] do
    let some code := readHex6 bs pos | return #[]
    pos := pos + 6
    out := out.push ((code : Int) - 1000000)
  if pos != bs.size then return #[]
  return out

/-- Verifies a full degree `d` certificate shard encoded as hex integers:
    Header: 6-hex-digit `nWords`.
    For each word `w` in `0 .. nWords - 1` (3-hex-digit integers):
      - `d` integers `link[0 .. d-1]`
      - `nEmbs` (`0` if `ub0 ≤ 0`, else `> 0`)
      - For each embedding in `0 .. nEmbs - 1`:
        `cfgId`, `m`, `phi[0 .. m-1]`, `sigmaCode` (`0` for `-1`, `2` for `+1`), `shifts[0 .. m-1]`.
    Verifies BOTH:
    1. Exact match between the decoded `link` list and the complete dihedral-canonical link list
       (`genCanonLinksSmall d` for `d ≤ 8`, `genCplusWordsKarp d` for `d ≥ 9`).
    2. For each word, either `ub0 ≤ 0`, OR all embeddings are valid active-586 `RotOcc` witnesses
       and `verifyWordDFS` returns `true`. -/
def verifyDegreeShard (d : Nat) (scaleM : Int) (parts : Array Part3B)
    (cfgsById : Array (Option ConfigSpec)) (cp3125 phi625 : Array Int)
    (hexCert : String) : Bool := Id.run do
  let expected :=
    if d ≤ 8 then genCanonLinksSmall d
    else genCplusWordsKarp d scaleM cp3125 phi625
  let bs := hexCert.toUTF8
  let some nWords := readHex6 bs 0 | return false
  let mut pos := 6
  if nWords != expected.size then return false

  let base : Int := scaleM * (6 - (d : Int))
  for wIdx in [0:nWords] do
    let mut link : Array Nat := Array.mkEmpty d
    for _ in [0:d] do
      let some lv := readHex3 bs pos | return false
      pos := pos + 3
      link := link.push lv
    if link != expected[wIdx]! then return false

    let some nEmbs := readHex3 bs pos | return false
    pos := pos + 3
    let mut embs : Array EmbCert := Array.mkEmpty nEmbs
    for _ in [0:nEmbs] do
      let some cfgId := readHex3 bs pos | return false
      let some m := readHex3 bs (pos + 3) | return false
      pos := pos + 6
      let mut phi : Array Nat := Array.mkEmpty m
      for _ in [0:m] do
        let some pv := readHex3 bs pos | return false
        pos := pos + 3
        phi := phi.push pv
      let some sigCode := readHex3 bs pos | return false
      pos := pos + 3
      let sigma : Int := if sigCode == 2 then 1 else if sigCode == 0 then -1 else 0
      if sigma == 0 then return false
      let mut shifts : Array Nat := Array.mkEmpty m
      for _ in [0:m] do
        let some sv := readHex3 bs pos | return false
        pos := pos + 3
        shifts := shifts.push sv
      embs := embs.push { cfgId, phi, sigma, shifts }

    let W := mkWindow3Ball d link
    let some (plusT, minusT) := buildUbTerms3B W parts | return false
    let mut initP : Int := 0
    let mut initM : Int := 0
    for x in plusT do initP := initP + x.weight
    for x in minusT do
      if x.conds.isEmpty then initM := initM + x.weight
    let ub0 := base + initP - initM
    if ub0 ≤ 0 then
      continue
    else
      if !verifyWordDFS d link base plusT minusT cfgsById embs then return false

  if pos != bs.size then return false
  return true

end DischargingExec
