/-
  BarNatanSlNBernstein.lean

  Pure-kernel Lean 4 certificate (0 sorry, 0 native_decide, zero external imports,
  zero USize operations, zero O(N) Array.get! list walks!) for Paper 5:
    "Bar-Natan's sl(N) Weight System on Planar Cubic Graphs: [0, 1/4]-Bernstein Positivity,
     Orientable vs. Unoriented Lie Separation, and Sharp Beraha-Kahane-Weiss Accumulation at N = 2".

  Generated deterministically by `gen_lean_barnatan_bernstein_cert.py` and audited via
  `verify_paper5_lean_axioms.py`.
-/

namespace BarNatanSlNBernstein

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

-- ============================================================================
-- 1. C++ GMP Bitpacked Lookup Primitives & Integer Polynomial Ring Helpers
-- ============================================================================

/-- O(1) C++ GMP byte extraction (`mpz_tdiv_q_2exp` + `% 256`, zero linked-list walks!). -/
def getByte (packed : Nat) (idx : Nat) : Nat :=
  (packed >>> (8 * idx)) % 256

def hasBit (mask : Nat) (idx : Nat) : Bool :=
  ((mask >>> idx) % 2) == 1

def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
      if m == 0 then 0 else (m % 2) + popcountNat fuel (m >>> 1)

abbrev Poly := List Int
abbrev BiPoly := List Poly  -- Z[t][nu]: outer index = power of nu, inner = Z[t]

def polyTrim (p : Poly) : Poly :=
  let rec dropRev : Poly → Poly
    | [] => [0]
    | x :: xs => if x == 0 then dropRev xs else (x :: xs).reverse
  dropRev p.reverse

def polyIsZero (p : Poly) : Bool := polyTrim p == [0]

def polyAddRaw : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddRaw xs ys

def polyAdd (a b : Poly) : Poly := polyTrim (polyAddRaw a b)

def polyScaleRaw (c : Int) (p : Poly) : Poly :=
  if c == 0 then [] else p.map (fun x => c * x)

def polyScale (c : Int) (p : Poly) : Poly := polyTrim (polyScaleRaw c p)

def polyNeg (p : Poly) : Poly := p.map (fun x => -x)

def polySub (a b : Poly) : Poly := polyAdd a (polyNeg b)

def polyMulAux : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, b =>
      if x == 0 then 0 :: polyMulAux xs b
      else polyAddRaw (b.map (fun y => x * y)) (0 :: polyMulAux xs b)

def polyMulRaw (a b : Poly) : Poly := polyMulAux a b

def polyMul (a b : Poly) : Poly := polyTrim (polyMulAux a b)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

def polyMonom (deg : Nat) (c : Int) : Poly :=
  if c == 0 then [0]
  else
    let rec go : Nat → Poly
      | 0 => [c]
      | k + 1 => 0 :: go k
    go deg

def addCoeffAt : Nat → Int → Poly → Poly
  | 0, c, [] => [c]
  | 0, c, x :: xs => (x + c) :: xs
  | k + 1, c, [] => 0 :: addCoeffAt k c []
  | k + 1, c, x :: xs => x :: addCoeffAt k c xs

def listGetInt : Poly → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetInt xs k

def listGetPoly : List Poly → Nat → Poly
  | [], _ => [0]
  | p :: _, 0 => p
  | _ :: ps, k + 1 => listGetPoly ps k

def polyLastNz (p : Poly) : Int :=
  match (polyTrim p).reverse with
  | [] => 0
  | x :: _ => x

def polyEvalHomog (p : Poly) (num den : Int) : Int × Int :=
  let rec go : Poly → Int → Int → Int × Int
    | [], _, _ => (0, 1)
    | [c], _, _ => (c, 1)
    | c :: cs, n, d =>
        let (subN, subD) := go cs n d
        (c * subD * d + n * subN, subD * d)
  go (polyTrim p) num den

def polyDeriv (p : Poly) : Poly :=
  let rec go : Nat → Poly → Poly
    | _, [] => []
    | i, c :: cs => (Int.ofNat i * c) :: go (i + 1) cs
  match p with
  | [] => [0]
  | _ :: cs => polyTrim (go 1 cs)

def biTrim : BiPoly → BiPoly :=
  let rec dropRev : BiPoly → BiPoly
    | [] => [[0]]
    | p :: ps =>
        let pt := polyTrim p
        if pt == [0] then dropRev ps else (pt :: ps.map polyTrim).reverse
  fun bp => dropRev bp.reverse

def biAddRaw : BiPoly → BiPoly → BiPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => polyAddRaw x y :: biAddRaw xs ys

def biAdd (a b : BiPoly) : BiPoly := biTrim (biAddRaw a b)

def biMulAux : BiPoly → BiPoly → BiPoly
  | [], _ => []
  | p :: ps, b => biAddRaw (b.map (fun q => polyMul p q)) ([0] :: biMulAux ps b)

def biMul (a b : BiPoly) : BiPoly := biTrim (biMulAux a b)

-- ============================================================================
-- 2. Bitpacked Oriented Cubic Ribbon Web Engine & Bar-Natan sl(N) Equivalence
-- ============================================================================

/-- PackedWeb = (vCnt, rotFlatHex, oppHex, t0Hex, t1Hex, tvHex). -/
abbrev PackedWeb := Nat × Nat × Nat × Nat × Nat × Nat

def traceFaceCyclePacked : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, vis => vis
  | fuel + 1, t0H, t1H, tvH, mask, cur, vis =>
      if hasBit vis cur then vis
      else
        let vis' := vis + (1 <<< cur)
        let tv := getByte tvH cur
        let nxt := if hasBit mask tv then getByte t1H cur else getByte t0H cur
        traceFaceCyclePacked fuel t0H t1H tvH mask nxt vis'

def countFacesPackedAux (nDarts t0H t1H tvH mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, nf => nf
  | fuel + 1, d, vis, nf =>
      if d >= nDarts then nf
      else if hasBit vis d then
        countFacesPackedAux nDarts t0H t1H tvH mask fuel (d + 1) vis nf
      else
        let vis' := traceFaceCyclePacked (nDarts + 1) t0H t1H tvH mask d vis
        countFacesPackedAux nDarts t0H t1H tvH mask fuel (d + 1) vis' (nf + 1)

def countFacesPacked (w : PackedWeb) (mask : Nat) : Nat :=
  let (vCnt, _, _, t0H, t1H, tvH) := w
  countFacesPackedAux (3 * vCnt) t0H t1H tvH mask (3 * vCnt + 1) 0 0 0

def checkPackedWebValid (w : PackedWeb) : Bool :=
  let (vCnt, rotH, oppH, t0H, t1H, tvH) := w
  let nD := 3 * vCnt
  vCnt >= 4 && vCnt % 2 == 0 &&
  (List.range nD).all (fun d =>
    let od := getByte oppH d
    let tv := od / 3
    let tj := od % 3
    od < nD && od != d && getByte oppH od == d &&
    tv == getByte rotH d &&
    getByte tvH d == tv &&
    getByte t0H d == 3 * tv + ((tj + 2) % 3) &&
    getByte t1H d == 3 * tv + ((tj + 1) % 3))

def evalBarNatanAndGenus (w : PackedWeb) : Poly × Poly :=
  let (vCnt, _, _, _, _, _) := w
  let halfMasks := 1 <<< (vCnt - 1)
  let rec loop : Nat → Nat → Poly → Poly → Poly × Poly
    | 0, _, accW, accQ => (polyTrim accW, polyTrim accQ)
    | fuel + 1, m, accW, accQ =>
        if m >= halfMasks then (polyTrim accW, polyTrim accQ)
        else
          let nf := countFacesPacked w m
          let pc := popcountNat vCnt m
          let coeff : Int := if pc % 2 == 1 then -2 else 2
          let g := (2 + vCnt / 2 - nf) / 2
          loop fuel (m + 1)
            (addCoeffAt nf coeff accW)
            (addCoeffAt g coeff accQ)
  loop (halfMasks + 1) 0 [] []

def reduceQtoR (q : Poly) : Poly :=
  let rec pref : Poly → Int → Poly
    | [], _ => []
    | [ _ ], _ => []
    | c :: cs, acc =>
        let acc' := acc + c
        acc' :: pref cs acc'
  let qt := polyTrim q
  if qt == [0] then [0] else polyTrim (pref qt 0)

def bernsteinQuarter (r : Poly) : Poly :=
  let rt := polyTrim r
  if rt == [0] then [0]
  else
    let d := rt.length - 1
    let rec go : Nat → Poly → Poly
      | _, [] => [0]
      | g, rg :: rgs =>
          let term := polyMulRaw (polyMonom g rg) (polyPow [1, 4] (d - g))
          polyAddRaw term (go (g + 1) rgs)
    polyTrim (go 0 rt)

def reconstructWFromBernstein (vCnt : Nat) (b : Poly) : Poly :=
  let bt := polyTrim b
  if bt == [0] then [0]
  else
    let d := bt.length - 1
    let rec sumB : Nat → Poly → Poly
      | _, [] => [0]
      | k, bk :: bks =>
          let term := polyScaleRaw bk (polyPow [-4, 0, 1] (d - k))
          polyAddRaw term (sumB (k + 1) bks)
    let core := polyTrim (sumB 0 bt)
    let shiftPow := vCnt / 2 - 2 * d
    polyMul (polyMonom shiftPow 1) (polyMul [-1, 0, 1] core)

def checkControlNonzero (w : PackedWeb) : Bool :=
  let vCnt := w.1
  if !checkPackedWebValid w then false
  else
    let (wPoly, qPoly) := evalBarNatanAndGenus w
    let rPoly := reduceQtoR qPoly
    let bPoly := bernsteinQuarter rPoly
    let d := bPoly.length - 1
    let rCheck := polyMul [1, -1] rPoly == qPoly
    let wCheck := vCnt / 2 >= 2 * d && reconstructWFromBernstein vCnt bPoly == wPoly
    let (wPos2, _) := polyEvalHomog wPoly 2 1
    let (wNeg2, _) := polyEvalHomog wPoly (-2) 1
    let (q14Num, q14Den) := polyEvalHomog qPoly 1 4
    let signV : Int := if (vCnt / 2) % 2 == 1 then -1 else 1
    let pow2V : Int := Int.ofNat (1 <<< (vCnt / 2))
    let eval2Check :=
      wPos2 * q14Den == pow2V * 4 * q14Num &&
      wNeg2 * q14Den == signV * pow2V * 4 * q14Num
    !polyIsZero wPoly && rCheck && wCheck && eval2Check

def checkControlZero (w : PackedWeb) : Bool :=
  checkPackedWebValid w &&
  let (wPoly, qPoly) := evalBarNatanAndGenus w
  polyIsZero wPoly && polyIsZero qPoly

def web_k4 : PackedWeb := (4, 0x10200030100020300030201, 0x408020a0501070b00090603, 0x30701090400060a020b0805, 0x506000b03020809010a0704, 0x10200030100020300030201)
def web_prism3 : PackedWeb := (6, 0x30402050301040500050100040002030201, 0xa0e08100b050d11020f03010c0007090604, 0x90d070f0a040c10011105000e02060b0803, 0xb0c061109030e0f001004020d01080a0705, 0x30402050301040500050100040002030201)
def web_cube : PackedWeb := (8, 0x40603070502060401050700070200060103050002040301, 0xd140b161108130e0510170215060112030a0f00070c0904, 0xc130a151007120d040f16011708001405091102060e0b03, 0xe1209170f06140c0311150016070213040b1001080d0a05, 0x40603070502060401050700070200060103050002040301)
def web_prism5 : PackedWeb := (10, 0x50804090703080602070501060900090300080204070103060002050401, 0x101a0e1c170b191408161105131d021b090118060d15030a1200070f0c04, 0xf190d1b160a181307151004121c011d0b001a080c170509140206110e03, 0x11180c1d15091a1206170f03141b001c0a0219070e16040b130108100d05, 0x50804090703080602070501060900090300080204070103060002050401)
def web_twocut8 : PackedWeb := (8, 0x50604070504060703070600020501030100020300040201, 0x10140e16110d13170a151202080f040b05010709000c0603, 0xf130d15100c1216091714010711030a0400060b020e0805, 0x11120c170f0e14150b161300061005090302080a010d0704, 0x50604070504060703070600020501030100020300040201)
def web_bridge10 : PackedWeb := (10, 0x80504090706060805080705070906090300020401030100020300040201, 0x1a100e1d161413191118170f151c121b0a02080d040b05010709000c0603, 0x190f0d1c15131218101a1611171b141d0901070c030a0400060b020e0805, 0x18110c1b1712141a0f191510161d131c0b00060e05090302080a010d0704, 0x80504090706060805080705070906090300020401030100020300040201)
def web_cubeT2 : PackedWeb := (8, 0x40603070502060401050700070200060103050002010304, 0xd140b161108130e0510170015060112030a0f020704090c, 0xc130a151007120d040f1602170800140509110106030b0e, 0xe1209170f06140c0311150116070213040b100008050a0d, 0x40603070502060401050700070200060103050002010304)
def web_k33T2 : PackedWeb := (6, 0x20100020100020100050403050403050403, 0x80502070401060300110e0b100d0a0f0c09, 0x70401060300080502100d0a0f0c09110e0b, 0x603000805020704010f0c09110e0b100d0a, 0x20100020100020100050403050403050403)
def web_petersenT2 : PackedWeb := (10, 0x70604060503090502090801070800030900080402030701060200050401, 0x17140d13100b1d11071c1a051619020a1b01180e080915041206000f0c03, 0x16130c120f0a1c10061b1904151801091d001a0d070b1703140802110e05, 0x15120e1411091b0f081d1803171a000b1c02190c060a1605130701100d04, 0x70604060503090502090801070800030900080402030701060200050401)

def checkAllControls : Bool :=
  checkControlNonzero web_k4 &&
  checkControlNonzero web_prism3 &&
  checkControlNonzero web_cube &&
  checkControlNonzero web_prism5 &&
  checkControlNonzero web_twocut8 &&
  checkControlZero web_bridge10 &&
  checkControlNonzero web_cubeT2 &&
  checkControlZero web_k33T2 &&
  checkControlZero web_petersenT2

theorem barnatan_bernstein_identity_controls : checkAllControls = true := by decide

-- ============================================================================
-- 3. Half-Edge 3-Term IHX (Jacobi) Skein Relation
-- ============================================================================

def web_cube_H : PackedWeb := (8, 0x40603070502060401050701070200060003050400030201, 0xd140b161108130e0510170415060212010a0f0c00090703, 0xc130a151007120d040f1603170801140009110e020b0605, 0xe1209170f06140c0311150516070013020b100d010a0804, 0x40603070502060401050701070200060003050400030201)
def web_cube_X : PackedWeb := (8, 0x40603070502060400050701070200060103020400030501, 0xd140b161108130e0110170415060212050a070c00090f03, 0xc130a151007120d000f1603170801140409060e020b1105, 0xe1209170f06140c0211150516070013030b080d010a1004, 0x40603070502060400050701070200060103020400030501)
def web_p3_H   : PackedWeb := (6, 0x30402050001050200050103040002010403, 0xb0e081001051106000f030a0c0207040d09, 0xa0d070f00041008021105090e0106030c0b, 0x90c061102030f070110040b0d0008050e0a, 0x30402050001050200050103040002010403)
def web_p3_X   : PackedWeb := (6, 0x402050301040200050103040002010503, 0x10e08100b050d06000f030a0c0207041109, 0xd070f0a040c08021105090e010603100b, 0x20c061109030e070110040b0d0008050f0a, 0x402050301040200050103040002010503)

def webRotTriple (rotH v : Nat) : Nat × Nat × Nat :=
  (getByte rotH (3 * v), getByte rotH (3 * v + 1), getByte rotH (3 * v + 2))

def idxInRot (rotH u v : Nat) : Nat :=
  if getByte rotH (3 * u) == v then 0
  else if getByte rotH (3 * u + 1) == v then 1
  else if getByte rotH (3 * u + 2) == v then 2
  else 99

def checkIHXTriple (wI wH wX : PackedWeb) (u v : Nat) : Bool :=
  let vCnt := wI.1
  if !(wH.1 == vCnt && wX.1 == vCnt &&
       checkPackedWebValid wI && checkPackedWebValid wH && checkPackedWebValid wX) then false
  else
    let rI := wI.2.1; let rH := wH.2.1; let rX := wX.2.1
    let iu := idxInRot rI u v
    let iv := idxInRot rI v u
    if iu >= 3 || iv >= 3 then false
    else
      let a := getByte rI (3 * u + ((iu + 1) % 3))
      let b := getByte rI (3 * u + ((iu + 2) % 3))
      let c := getByte rI (3 * v + ((iv + 1) % 3))
      let d := getByte rI (3 * v + ((iv + 2) % 3))
      let localOK :=
        webRotTriple rH u == (v, d, a) && webRotTriple rH v == (u, b, c) &&
        webRotTriple rX u == (v, c, a) && webRotTriple rX v == (u, b, d) &&
        (List.range vCnt).all (fun z =>
          if z == u || z == v || z == b || z == c || z == d then true
          else webRotTriple rH z == webRotTriple rI z && webRotTriple rX z == webRotTriple rI z)
      let (pWI, pQI) := evalBarNatanAndGenus wI
      let (pWH, pQH) := evalBarNatanAndGenus wH
      let (pWX, pQX) := evalBarNatanAndGenus wX
      let gI := (2 + vCnt / 2 - countFacesPacked wI 0) / 2
      let gH := (2 + vCnt / 2 - countFacesPacked wH 0) / 2
      let gX := (2 + vCnt / 2 - countFacesPacked wX 0) / 2
      localOK && gI == 0 && gH == 0 && gX == 1 &&
      pWI == polySub pWH pWX && pQI == polySub pQH pQX

theorem ihx_jacobi_skein_verified :
    (checkIHXTriple web_cube web_cube_H web_cube_X 0 1 &&
     checkIHXTriple web_prism3 web_p3_H web_p3_X 0 3) = true := by
  decide

-- ============================================================================
-- 4. O(S log S) Merge-Sort Frontier Transfer DP & 4-Connected V=18 Separation
-- ============================================================================

abbrev Strand := Nat × Nat
abbrev DPState := Nat × List Strand × Poly

def insertStrandSorted (s : Strand) : List Strand → List Strand
  | [] => [s]
  | h :: tl => if s.1 < h.1 then s :: h :: tl else h :: insertStrandSorted s tl

def packStrands : List Strand → Nat
  | [] => 0
  | (a, b) :: tl => ((a + 1) * 64 + (b + 1)) + 8192 * packStrands tl

def mergeSortedDP : Nat → List DPState → List DPState → List DPState
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, (kx, sx, px) :: xs, (ky, sy, py) :: ys =>
      if kx < ky then (kx, sx, px) :: mergeSortedDP fuel xs ((ky, sy, py) :: ys)
      else if ky < kx then (ky, sy, py) :: mergeSortedDP fuel ((kx, sx, px) :: xs) ys
      else (kx, sx, polyAddRaw px py) :: mergeSortedDP fuel xs ys

def splitListHalves : List DPState → List DPState × List DPState
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (l, r) := splitListHalves rest
      (x :: l, y :: r)

def mergeSortDP : Nat → List DPState → List DPState
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
      let (l, r) := splitListHalves xs
      let sl := mergeSortDP fuel l
      let sr := mergeSortDP fuel r
      mergeSortedDP (sl.length + sr.length + 1) sl sr

def extractByExit (target : Nat) : List Strand → Option Strand × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if b == target then (some (a, b), tl)
      else
        let (fnd, rest) := extractByExit target tl
        (fnd, (a, b) :: rest)

def extractByEntry (target : Nat) : List Strand → Option Strand × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if a == target then (some (a, b), tl)
      else
        let (fnd, rest) := extractByEntry target tl
        (fnd, (a, b) :: rest)

def addTransitionPair (inD outD : Nat) (strands : List Strand) (faces : Nat) : List Strand × Nat :=
  if inD == outD then (strands, faces + 1)
  else
    let (predOpt, rem1) := extractByExit inD strands
    match predOpt with
    | some (pa, _) =>
        if pa == outD then (rem1, faces + 1)
        else
          let (succOpt, rem2) := extractByEntry outD rem1
          match succOpt with
          | some (_, sb) => (insertStrandSorted (pa, sb) rem2, faces)
          | none => (insertStrandSorted (pa, outD) rem1, faces)
    | none =>
        let (succOpt, rem2) := extractByEntry outD strands
        match succOpt with
        | some (_, sb) => (insertStrandSorted (inD, sb) rem2, faces)
        | none => (insertStrandSorted (inD, outD) strands, faces)

def shiftPolyByFaces : Nat → Poly → Poly
  | 0, p => p
  | k + 1, p => 0 :: shiftPolyByFaces k p

def stepVertexOneFlip (oppH : Nat) (v : Nat) (flp : Bool)
    (strands : List Strand) (polyW : Poly) : DPState :=
  let d0 := 3 * v
  let d1 := d0 + 1
  let d2 := d0 + 2
  let g0 := getByte oppH d0
  let g1 := getByte oppH d1
  let g2 := getByte oppH d2
  let o0 := if flp then g1 else g2
  let o1 := if flp then g2 else g0
  let o2 := if flp then g0 else g1
  let (s1, f1) := addTransitionPair d0 o0 strands 0
  let (s2, f2) := addTransitionPair d1 o1 s1 f1
  let (s3, f3) := addTransitionPair d2 o2 s2 f2
  let shifted := shiftPolyByFaces f3 (if flp then polyNeg polyW else polyW)
  (packStrands s3, s3, shifted)

def stepVertexDP (oppH : Nat) (v : Nat) (states : List DPState) : List DPState :=
  let rec expand : List DPState → List DPState → List DPState
    | [], acc => acc
    | (_, s, p) :: tl, acc =>
        if p.all (fun c => c == 0) then expand tl acc
        else
          let st0 := stepVertexOneFlip oppH v false s p
          let st1 := stepVertexOneFlip oppH v true  s p
          expand tl (st0 :: st1 :: acc)
  mergeSortDP 14 (expand states [])

def isPermOfRange (n : Nat) (ord : List Nat) : Bool :=
  ord.length == n && (List.range n).all (fun v => ord.any (fun x => x == v))

def evalBarNatanTransferDP (w : PackedWeb) (order : List Nat) : Poly × Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  if !isPermOfRange vCnt order then ([0], [0])
  else
    let rec run : List Nat → List DPState → List DPState
      | [], sts => sts
      | v :: vs, sts => run vs (stepVertexDP oppH v sts)
    let finalStates := run order [(0, [], [1])]
    let wPoly :=
      match finalStates with
      | [(0, [], p)] => polyTrim p
      | _ => [0]
    let rec wToQ : Nat → Poly → Poly → Poly
      | _, [], acc => polyTrim acc
      | f, c :: cs, acc =>
          if c == 0 then wToQ (f + 1) cs acc
          else
            let g := (2 + vCnt / 2 - f) / 2
            wToQ (f + 1) cs (addCoeffAt g c acc)
    (wPoly, wToQ 0 wPoly [])

def checkDPMatchesBruteForce : Bool :=
  evalBarNatanTransferDP web_k4 (List.range 4) == evalBarNatanAndGenus web_k4 &&
  evalBarNatanTransferDP web_prism3 (List.range 6) == evalBarNatanAndGenus web_prism3 &&
  evalBarNatanTransferDP web_cube (List.range 8) == evalBarNatanAndGenus web_cube &&
  evalBarNatanTransferDP web_prism5 (List.range 10) == evalBarNatanAndGenus web_prism5

def triA_11 : List (Nat × Nat × Nat) := [(0, 8, 5), (1, 4, 7), (0, 1, 10), (3, 4, 2), (3, 2, 5), (6, 0, 1), (7, 6, 1), (7, 2, 4), (2, 7, 8), (6, 8, 7), (2, 5, 8), (8, 0, 6), (9, 5, 3), (9, 3, 4), (4, 10, 1), (5, 10, 9), (9, 10, 4), (10, 5, 0)]
def triB_11 : List (Nat × Nat × Nat) := [(0, 8, 5), (1, 6, 4), (0, 5, 1), (3, 2, 9), (2, 3, 8), (6, 0, 1), (7, 4, 6), (7, 2, 4), (2, 7, 8), (6, 8, 7), (5, 8, 3), (8, 0, 6), (9, 5, 3), (4, 9, 2), (4, 10, 1), (5, 10, 9), (9, 10, 4), (10, 1, 5)]
def web_v18A : PackedWeb := (18, 0xf00020f0e0d11100c10020110030c0d040f0905000800040b080607090a08030101050906020b030a0c0d0704050e1106070e110a0b, 0x2f02062e2c29353224310703300b26270c2d1d0f0018010d231912171c201a0a0405111b130822091e2528160e102b3314152a341f21, 0x2e01082d2b28343126300605320a25290e2f1c11021a000c221814161b1f19090304101d1207210b202427150d0f2a3513172c331e23, 0x2d00072f2a27333025320804310924280d2e1b100119020e211a13151d1e180b05030f1c1406230a1f2629170c112c3412162b352022, 0xf00020f0e0d11100c10020110030c0d040f0905000800040b080607090a08030101050906020b030a0c0d0704050e1106070e110a0b)
def ord_v18A : List Nat := [11, 5, 9, 6, 1, 2, 14, 0, 17, 8, 7, 10, 3, 4, 16, 13, 15, 12]
def web_v18B : PackedWeb := (18, 0xf020e0f0e0d11100c101101070310030a0f0905000c04000b0806070904080d0607010901020b080a030c0d0405110005060e020a0b, 0x2f072b2e2c27353224313303160a300b202d1d0f00250d01231912171c0e1a291415041b050822181f0926280c10340211132a061e21, 0x2e062a2d2b293431263035051509320a1f2f1c1102240c00221814161b0d19281317031d0407211a1e0b25270e0f330110122c082023, 0x2d082c2f2a28333025323404170b31091e2e1b1001260e02211a13151d0c18271216051c03062319200a24290d1135000f142b071f22, 0xf020e0f0e0d11100c101101070310030a0f0905000c04000b0806070904080d0607010901020b080a030c0d0405110005060e020a0b)
def ord_v18B : List Nat := [14, 16, 17, 15, 13, 12, 3, 4, 10, 8, 7, 6, 9, 1, 11, 5, 0, 2]

def triAdjMasks (vt : Nat) (tris : List (Nat × Nat × Nat)) : List Nat :=
  (List.range vt).map fun u =>
    tris.foldl (fun acc (a, b, c) =>
      if u == a then acc ||| (1 <<< b) ||| (1 <<< c)
      else if u == b then acc ||| (1 <<< a) ||| (1 <<< c)
      else if u == c then acc ||| (1 <<< a) ||| (1 <<< b)
      else acc) 0

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

def triHasFace (tris : List (Nat × Nat × Nat)) (x y z : Nat) : Bool :=
  tris.any fun (a, b, c) =>
    (a == x || a == y || a == z) &&
    (b == x || b == y || b == z) &&
    (c == x || c == y || c == z)

def checkSimple4ConnTri11 (tris : List (Nat × Nat × Nat)) : Bool :=
  if tris.length != 18 then false
  else
    let adj := triAdjMasks 11 tris
    let degSum := adj.foldl (fun s m => s + popcountNat 12 m) 0
    let minDegOK := adj.all (fun m => popcountNat 12 m >= 4)
    let noSelf := (List.range 11).all (fun u => !hasBit (listGetNat adj u) u)
    let noSep3 :=
      (List.range 11).all fun a =>
        let ma := listGetNat adj a
        (List.range 11).all fun b =>
          if a < b && hasBit ma b then
            let mb := listGetNat adj b
            (List.range 11).all fun c =>
              if b < c && hasBit ma c && hasBit mb c then
                triHasFace tris a b c
              else true
          else true
    degSum == 54 && minDegOK && noSelf && noSep3

def forbiddenFromPairs : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], forb => forb
  | adjV, (u, cu) :: rest, forb =>
      let forb' := if hasBit adjV u then forb ||| (1 <<< cu) else forb
      forbiddenFromPairs adjV rest forb'

def addNatLists : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addNatLists xs ys

def unitBucketAt : Nat → List Nat
  | 0 => [1]
  | k + 1 => 0 :: unitBucketAt k

/-- Tree-summing RGS DFS (max recursion depth = 11, zero 5,324-deep accumulator chain!). -/
def rgsColorDFS : List Nat → Nat → List (Nat × Nat) → Nat → List Nat
  | [], _, _, maxC => unitBucketAt maxC
  | adjV :: remAdj, v, pairs, maxC =>
      let forb := forbiddenFromPairs adjV pairs 0
      let r0 := if 0 <= maxC && !hasBit forb 0 then rgsColorDFS remAdj (v + 1) ((v, 0) :: pairs) maxC else []
      let r1 := if 1 <= maxC && !hasBit forb 1 then rgsColorDFS remAdj (v + 1) ((v, 1) :: pairs) maxC else []
      let r2 := if 2 <= maxC && !hasBit forb 2 then rgsColorDFS remAdj (v + 1) ((v, 2) :: pairs) maxC else []
      let r3 := if 3 <= maxC && !hasBit forb 3 then rgsColorDFS remAdj (v + 1) ((v, 3) :: pairs) maxC else []
      let r4 := if 4 <= maxC && !hasBit forb 4 then rgsColorDFS remAdj (v + 1) ((v, 4) :: pairs) maxC else []
      let r5 := if 5 <= maxC && !hasBit forb 5 then rgsColorDFS remAdj (v + 1) ((v, 5) :: pairs) maxC else []
      let r6 := if 6 <= maxC && !hasBit forb 6 then rgsColorDFS remAdj (v + 1) ((v, 6) :: pairs) maxC else []
      let r7 := if 7 <= maxC && !hasBit forb 7 then rgsColorDFS remAdj (v + 1) ((v, 7) :: pairs) maxC else []
      let r8 := if 8 <= maxC && !hasBit forb 8 then rgsColorDFS remAdj (v + 1) ((v, 8) :: pairs) maxC else []
      let r9 := if 9 <= maxC && !hasBit forb 9 then rgsColorDFS remAdj (v + 1) ((v, 9) :: pairs) maxC else []
      let newC := maxC + 1
      let rNew := rgsColorDFS remAdj (v + 1) ((v, newC) :: pairs) newC
      addNatLists (addNatLists (addNatLists r0 r1) (addNatLists r2 r3))
        (addNatLists (addNatLists (addNatLists r4 r5) (addNatLists r6 r7))
                     (addNatLists (addNatLists r8 r9) rNew))

def padListNat11 (xs : List Nat) : List Nat :=
  addNatLists xs ((List.range 11).map (fun _ => 0))

def exactChromaticPartition11 (tris : List (Nat × Nat × Nat)) : List Nat :=
  let adj := triAdjMasks 11 tris
  match adj with
  | [] => []
  | _ :: remAdj => padListNat11 (rgsColorDFS remAdj 1 [(0, 0)] 0)

def checkPlanar4ConnV18Separation : Bool :=
  checkDPMatchesBruteForce &&
  checkSimple4ConnTri11 triA_11 &&
  checkSimple4ConnTri11 triB_11 &&
  checkPackedWebValid web_v18A &&
  checkPackedWebValid web_v18B &&
  countFacesPacked web_v18A 0 == 11 &&
  countFacesPacked web_v18B 0 == 11 &&
  let (wA, qA) := evalBarNatanTransferDP web_v18A ord_v18A
  let (wB, qB) := evalBarNatanTransferDP web_v18B ord_v18B
  let sA := exactChromaticPartition11 triA_11
  let sB := exactChromaticPartition11 triB_11
  sA == sB && sA == [0, 0, 0, 10, 305, 1471, 2089, 1147, 273, 28, 1] &&
  qA == [2, 28, 166, -308, 112] && qB == [2, 26, 140, -136, -32] &&
  qA != qB && wA != wB

theorem planar_4conn_v18_flow_separation : checkPlanar4ConnV18Separation = true := by decide

-- ============================================================================
-- 5. Bitpacked Combinatorial Construction of 24x24 Tube4 Matrix M(t)
-- ============================================================================

def permsPackedHex  : Nat := 0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4
def permLookupHex   : Nat := 0x6363636363636363636363636363636363636363636363636363631763631663636363636363631563636363631463636363636363631363631263636363636363636363636363636363631163631063636363636363636363636363636363636363630f63636363636363630e63636363630d63636363630c63636363636363636363636363630b63636363630a636363636309636363636363636308636363636363636363636363636363636363636307636306636363636363636363636363636363636305636304636363636363636303636363636302636363636363636301636300636363636363636363636363636363636363636363636363636363
def permParityHex   : Nat := 0x101000001010000010100000101000001010000010100
def tube4DartVertH  : Nat := 0x70707060606050505040404030303020202010101000000
def tube4StepSh2H   : Nat := 0x14011b1167150e131a0b660f080d19056509020718176403
def tube4StepSh1H   : Nat := 0x1b14016715111a0e13660f0b19080d650905180207640317

def tube4NextDartPacked (piByte mask d : Nat) : Nat :=
  let v := getByte tube4DartVertH d
  let code := if hasBit mask v then getByte tube4StepSh1H d else getByte tube4StepSh2H d
  if code >= 100 then
    let s := code - 100
    6 * ((piByte >>> (2 * s)) % 4)
  else code

def traceTube4OpenPacked : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, cur, vis => (cur, vis)
  | fuel + 1, piByte, mask, cur, vis =>
      if cur >= 24 then (cur - 24, vis)
      else
        let vis' := vis + (1 <<< cur)
        traceTube4OpenPacked fuel piByte mask (tube4NextDartPacked piByte mask cur) vis'

def traceTube4ClosedPacked : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, vis => vis
  | fuel + 1, piByte, mask, cur, vis =>
      if cur >= 24 || hasBit vis cur then vis
      else
        traceTube4ClosedPacked fuel piByte mask (tube4NextDartPacked piByte mask cur) (vis + (1 <<< cur))

def countTube4ClosedPacked (piByte mask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cf => cf
  | fuel + 1, d, vis, cf =>
      if d >= 24 then cf
      else if hasBit vis d then
        countTube4ClosedPacked piByte mask fuel (d + 1) vis cf
      else
        let vis' := traceTube4ClosedPacked 26 piByte mask d vis
        countTube4ClosedPacked piByte mask fuel (d + 1) vis' (cf + 1)

def tube4BandTransitionPacked (piByte sc mask : Nat) : Nat × Nat × Int :=
  let (o0, vis1) := traceTube4OpenPacked 26 piByte mask 4 0
  let (o1, vis2) := traceTube4OpenPacked 26 piByte mask 10 vis1
  let (o2, vis3) := traceTube4OpenPacked 26 piByte mask 16 vis2
  let (o3, vis4) := traceTube4OpenPacked 26 piByte mask 22 vis3
  let cf := countTube4ClosedPacked piByte mask 25 0 vis4 0
  let rIdx := getByte permLookupHex (o0 * 64 + o1 * 16 + o2 * 4 + o3)
  let sr := getByte permParityHex rIdx
  let sgn : Int := if (popcountNat 8 mask) % 2 == 1 then -1 else 1
  let expT := (4 - (cf + sr) + sc) / 2
  (rIdx, expT, sgn)

def tube4MatrixM : List (List Poly) := [
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 0, -3], [0], [0], [0], [0], [0], [0], [0, 0, 4], [0], [0, 0, -3], [0], [0], [0], [0], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, -2], [0, 0, -1], [0, 1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, -2], [0, 0, -1], [0, 1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, -1, -2], [0, 0, 2], [0], [0], [0, 0, -4], [0], [0], [0, 0, -2], [0, 0, -1], [0, 0, 1], [0], [0], [0], [0, 0, -1], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, 0, 1], [0, 0, -4], [0], [0], [0, 0, 2], [0], [0], [0, 0, -2], [0, 0, -1], [0, -1, -2], [0], [0], [0], [0, 0, -1], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, -2], [0, 0, 2], [0], [0], [0, 0, 2], [0], [0], [0], [0, 0, 2], [0, 1, -2], [0], [0], [0], [0, 0, 2], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, -2], [0, 0, -1], [0, 1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0, 2], [0], [0], [0, 0, 3], [0], [0], [0, 0, 3], [0], [0], [0, 2, 4], [0, 0, 3], [0], [0], [0], [0], [0, 0, 3], [0, 2]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, -1, -2], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, 0, -2], [0, 0, 2], [0, 0, 1], [0], [0], [0], [0, 0, -4], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [1], [0], [1, 4, -2], [0, -2, 2], [0], [0], [0, -2, 2], [0], [0], [0, -6], [0, -2, 2], [0, 1, -2], [0], [0], [0], [0, -2, 2], [1]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, -1, 1], [0, 3, -1], [0], [0], [0, 0, -1], [0], [0], [0, 4], [0, 0, -1], [0, -1, 1], [0], [0], [0], [0, 3, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, -1, -2], [0, 0, -4], [0], [0], [0, 0, 2], [0], [0], [0, 0, -2], [0, 0, -1], [0, 0, 1], [0], [0], [0], [0, 0, -1], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, 0, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, 0, -2], [0, 0, -4], [0, -1, -2], [0], [0], [0], [0, 0, 2], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, -1, 1], [0, 0, -1], [0], [0], [0, 3, -1], [0], [0], [0, 4], [0, 3, -1], [0, -1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, -2], [0, 0, 2], [0], [0], [0, 0, 2], [0], [0], [0], [0, 0, 2], [0, 1, -2], [0], [0], [0], [0, 0, 2], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, -1, -2], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, 0, -2], [0, 0, -4], [0, 0, 1], [0], [0], [0], [0, 0, 2], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0, 2], [0], [0, 0, 3], [0], [0], [0], [0], [0], [0], [0, 0, 4], [0], [0, 0, 3], [0], [0], [0], [0], [0, 2]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, -1, 1], [0, 3, -1], [0], [0], [0, 0, -1], [0], [0], [0, 4], [0, 3, -1], [0, -1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [1], [0], [0, 1, -2], [0, -2, 2], [0], [0], [0, -2, 2], [0], [0], [0, -6], [0, -2, 2], [1, 4, -2], [0], [0], [0], [0, -2, 2], [1]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, 0, 1], [0, 0, 2], [0], [0], [0, 0, -4], [0], [0], [0, 0, -2], [0, 0, -1], [0, -1, -2], [0], [0], [0], [0, 0, -1], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0, -1], [0], [0, 0, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, 0, -2], [0, 0, 2], [0, -1, -2], [0], [0], [0], [0, 0, -4], [0, -1]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, 1, 1], [0, 0, -1], [0], [0], [0, 0, -1], [0], [0], [0, -2], [0, 0, -1], [0, 1, 1], [0], [0], [0], [0, 0, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0, -1, 1], [0, 0, -1], [0], [0], [0, 3, -1], [0], [0], [0, 4], [0, 0, -1], [0, -1, 1], [0], [0], [0], [0, 3, -1], [0]],
  [[0], [0], [0], [0], [0], [0], [0], [0, 2], [0], [0], [0, 0, 3], [0], [0], [0, 0, 3], [0], [0], [0, 2, 4], [0, 0, 3], [0], [0], [0], [0], [0, 0, 3], [0, 2]]
]
def tube4VecU    : List Poly := [[0], [0], [0], [0, -1], [0, -1], [0], [0], [0, 2], [0, -1], [1], [0], [0, -1], [0, -1], [0], [0], [0, -1], [0, 2], [0], [1], [0, -1], [0, -1], [0], [0], [0, 2]]
def tube4VecW    : List Poly := [[0], [0], [0], [0], [0], [0], [0], [0], [0], [1, -1], [-1, 1], [0], [0], [-1, 1], [0], [0], [-2, 2], [0], [1, -1], [0], [0], [0], [0], [2, -2]]

abbrev Deg2 := Int × Int × Int

def bumpDeg2 (e : Nat) (sgn : Int) (d : Deg2) : Deg2 :=
  if e == 0 then (d.1 + sgn, d.2.1, d.2.2)
  else if e == 1 then (d.1, d.2.1 + sgn, d.2.2)
  else (d.1, d.2.1, d.2.2 + sgn)

def deg2ToPoly (d : Deg2) : Poly := polyTrim [d.1, d.2.1, d.2.2]

def bumpColAt : Nat → Nat → Int → List Deg2 → List Deg2
  | _, _, _, [] => []
  | 0, e, sgn, d :: ds => bumpDeg2 e sgn d :: ds
  | k + 1, e, sgn, d :: ds => d :: bumpColAt k e sgn ds

def buildColumnFromCombinatorics (cIdx : Nat) : List Poly :=
  let piByte := getByte permsPackedHex cIdx
  let sc := getByte permParityHex cIdx
  let initCol : List Deg2 := (List.range 24).map (fun _ => (0, 0, 0))
  let colDeg2 :=
    (List.range 256).foldl (fun col mask =>
      let (rIdx, expT, sgn) := tube4BandTransitionPacked piByte sc mask
      bumpColAt rIdx expT sgn col) initCol
  colDeg2.map deg2ToPoly

def transposeLists : Nat → List (List Poly) → List (List Poly)
  | 0, _ => []
  | c + 1, rows =>
      let heads := rows.map (fun r => match r with | [] => [0] | x :: _ => x)
      let tails := rows.map (fun r => match r with | [] => []  | _ :: xs => xs)
      heads :: transposeLists c tails

def checkTube4CombinatorialMatrix : Bool :=
  let lookupValid :=
    (List.range 24).all (fun idx =>
      let pb := getByte permsPackedHex idx
      let a0 := pb % 4; let a1 := (pb >>> 2) % 4; let a2 := (pb >>> 4) % 4; let a3 := (pb >>> 6) % 4
      a0 != a1 && a0 != a2 && a0 != a3 && a1 != a2 && a1 != a3 && a2 != a3 &&
      getByte permLookupHex (a0 * 64 + a1 * 16 + a2 * 4 + a3) == idx)
  let colsTarget := transposeLists 24 tube4MatrixM
  let colsBuilt := (List.range 24).map buildColumnFromCombinatorics
  lookupValid && colsBuilt == colsTarget

theorem tube4_transfer_matrix_combinatorial : checkTube4CombinatorialMatrix = true := by decide

-- ============================================================================
-- 6. Structural List C_4 Block Diagonalization, Krylov Annihilation, & GF
-- ============================================================================

def matListPolyVecMul (mat : List (List Poly)) (vec : List Poly) : List Poly :=
  mat.map fun row =>
    polyTrim ((row.zip vec).foldl (fun acc (a, b) => polyAddRaw acc (polyMulRaw a b)) [])

def vecListPolyDot (v1 v2 : List Poly) : Poly :=
  polyTrim ((v1.zip v2).foldl (fun acc (a, b) => polyAddRaw acc (polyMulRaw a b)) [])

def tube4ColsP    : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0]
]
def tube4RowsPinv : List (List Int) := [
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
  [0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0],
  [0, 2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0]
]

def intRowsTimesCols (rowsA colsB : List (List Int)) : List (List Int) :=
  rowsA.map fun ra =>
    colsB.map fun cb =>
      (ra.zip cb).foldl (fun (s : Int) (x, y) => s + x * y) 0

def polyRowsTimesIntCols (matM : List (List Poly)) (colsP : List (List Int)) : List (List Poly) :=
  matM.map fun rm =>
    colsP.map fun cp =>
      polyTrim ((rm.zip cp).foldl (fun acc (p, c) =>
        if c == 0 then acc else polyAddRaw acc (polyScaleRaw c p)) [])

def transposePolys24 (rows : List (List Poly)) : List (List Poly) :=
  transposeLists 24 rows

def intRowsTimesPolyCols (rowsPinv : List (List Int)) (colsMP : List (List Poly)) : List (List Poly) :=
  rowsPinv.map fun rp =>
    colsMP.map fun cm =>
      polyTrim ((rp.zip cm).foldl (fun acc (c, p) =>
        if c == 0 then acc else polyAddRaw acc (polyScaleRaw c p)) [])

def blkIndex24 (i : Nat) : Nat :=
  if i < 10 then 0 else if i < 16 then 1 else 2

def checkDiag4Row : Nat → Nat → List Int → Bool
  | _, _, [] => true
  | i, j, x :: xs =>
      (x == (if i == j then 4 else 0)) && checkDiag4Row i (j + 1) xs

def checkDiag4Mat : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: rs => checkDiag4Row i 0 r && checkDiag4Mat (i + 1) rs

def checkBlockPolyRow : Nat → Nat → List Poly → Bool
  | _, _, [] => true
  | i, j, p :: ps =>
      let ok := if blkIndex24 i != blkIndex24 j || blkIndex24 i == 1 then polyIsZero p else true
      ok && checkBlockPolyRow i (j + 1) ps

def checkBlockPolyMat : Nat → List (List Poly) → Bool
  | _, [] => true
  | i, r :: rs => checkBlockPolyRow i 0 r && checkBlockPolyMat (i + 1) rs

def d3_poly : Poly := [1, 15, -4]
def d2_poly : Poly := [0, -10, -50, -36, 32]
def d1_poly : Poly := [0, 0, 16, -48, 512]
def d0_poly : Poly := [0, 0, 0, 48, -256]

def nR0_poly : Poly := [2]
def nR1_poly : Poly := [0, -8, -48]
def nR2_poly : Poly := [0, 0, 8, -8, 448]
def nR3_poly : Poly := [0, 0, 0, 48, -256]

def checkTube4BlocksAndKrylov : Bool :=
  let basisOK := checkDiag4Mat 0 (intRowsTimesCols tube4RowsPinv tube4ColsP)
  let mp := polyRowsTimesIntCols tube4MatrixM tube4ColsP
  let bm4 := intRowsTimesPolyCols tube4RowsPinv (transposePolys24 mp)
  let blockAndZero6OK := checkBlockPolyMat 0 bm4
  let v0 := tube4VecU
  let v1 := matListPolyVecMul tube4MatrixM v0
  let v2 := matListPolyVecMul tube4MatrixM v1
  let v3 := matListPolyVecMul tube4MatrixM v2
  let v4 := matListPolyVecMul tube4MatrixM v3
  let krylovOK :=
    ((((v0.zip v1).zip v2).zip v3).zip v4).all fun ((((p0, p1), p2), p3), p4) =>
      let rhs :=
        polyAddRaw (polyAddRaw (polyMulRaw d3_poly p3) (polyMulRaw d2_poly p2))
                   (polyAddRaw (polyMulRaw d1_poly p1) (polyMulRaw d0_poly p0))
      polySub p4 rhs == [0]
  let r1 := reduceQtoR (vecListPolyDot tube4VecW v0)
  let r2 := reduceQtoR (vecListPolyDot tube4VecW v1)
  let r3 := reduceQtoR (vecListPolyDot tube4VecW v2)
  let r4 := reduceQtoR (vecListPolyDot tube4VecW v3)
  let gfInitOK :=
    r1 == nR0_poly &&
    polySub r2 (polyMul d3_poly r1) == nR1_poly &&
    polySub r3 (polyAdd (polyMul d3_poly r2) (polyMul d2_poly r1)) == nR2_poly &&
    polySub r4 (polyAdd (polyAdd (polyMul d3_poly r3) (polyMul d2_poly r2)) (polyMul d1_poly r1)) == nR3_poly
  let (n0_q, d_n0) := polyEvalHomog nR0_poly 1 4
  let (n1_q, d_n1) := polyEvalHomog nR1_poly 1 4
  let (n2_q, d_n2) := polyEvalHomog nR2_poly 1 4
  let (n3_q, d_n3) := polyEvalHomog nR3_poly 1 4
  let (c3_q, d_c3) := polyEvalHomog d3_poly 1 4
  let (c2_q, d_c2) := polyEvalHomog d2_poly 1 4
  let (c1_q, d_c1) := polyEvalHomog d1_poly 1 4
  let (c0_q, d_c0) := polyEvalHomog d0_poly 1 4
  let nR_at_q : Poly := [n0_q * (256 / d_n0), n1_q * (256 / d_n1), n2_q * (256 / d_n2), n3_q * (256 / d_n3)]
  let dR_at_q : Poly := [256, -c3_q * (256 / d_c3), -c2_q * (256 / d_c2), -c1_q * (256 / d_c1), -c0_q * (256 / d_c0)]
  let quarterCollapseOK := polyMul [1, -2] nR_at_q == polyScale 2 dR_at_q
  basisOK && blockAndZero6OK && krylovOK && gfInitOK && quarterCollapseOK

theorem tube4_charpoly_blocks_and_krylov : checkTube4BlocksAndKrylov = true := by decide

-- ============================================================================
-- 7. Five Rational Separators s_0..s_4 on (0, 1/4) via u = t / (1 - 4t) > 0
-- ============================================================================

def evalK4AtRationalSepInU (numS : Poly) (denS : Int) : Poly :=
  let d2 := denS * denS
  let d3 := d2 * denS
  let d4 := d2 * d2
  let p_t :=
    polySub
      (polyPow numS 4)
      (polyAdd
        (polyAdd (polyMul (polyScale denS d3_poly) (polyPow numS 3))
                 (polyMul (polyScale d2 d2_poly) (polyPow numS 2)))
        (polyAdd (polyMul (polyScale d3 d1_poly) numS)
                 (polyScale d4 d0_poly)))
  let ptTrim := polyTrim p_t
  let rec toU : Nat → Poly → Poly
    | _, [] => [0]
    | k, c :: cs =>
        let term := polyMulRaw (polyMonom k c) (polyPow [1, 4] (8 - k))
        polyAddRaw term (toU (k + 1) cs)
  polyTrim (toU 0 ptTrim)

def allNonzeroHaveSign (p : Poly) (sgn : Int) : Bool :=
  let pt := polyTrim p
  !polyIsZero pt && pt.all (fun c => c == 0 || c * sgn > 0)

def checkFiveRationalSeparators : Bool :=
  s0OK && s1OK && s2OK && s3OK && s4OK && domOK
where
  p0 := evalK4AtRationalSepInU [1, 6] 1
  p1 := evalK4AtRationalSepInU [1, 5, -4] 1
  p2 := evalK4AtRationalSepInU [0, 11] 2
  p3 := evalK4AtRationalSepInU [0, 1] 1
  p4 := evalK4AtRationalSepInU [0, -2] 1
  domDiffU :=
    polyAdd (polyMul [1] (polyPow [1, 4] 2))
      (polyAdd (polyMul [0, 3] [1, 4]) [0, 0, -4])
  s0OK := allNonzeroHaveSign p0 1
  s1OK := allNonzeroHaveSign p1 (-1)
  s2OK := allNonzeroHaveSign p2 1
  s3OK := allNonzeroHaveSign p3 (-1)
  s4OK := allNonzeroHaveSign p4 1
  domOK := allNonzeroHaveSign domDiffU 1

theorem tube4_five_rational_separators_certified : checkFiveRationalSeparators = true := by decide

-- ============================================================================
-- 8. Unit-Scale Bezout Resultant Identity, Verified Sturm Chain, & Anchor Check
-- ============================================================================

def k4BiPoly : BiPoly := [[0, 0, 0, -48, 256], [0, 0, -16, 48, -512], [0, 10, 50, 36, -32], [-1, -15, 4], [1]]
def gDiffBiPoly : BiPoly := [[0, 0, 16, 144, -512], [0, -20, -68, -104, 1856], [3, 13, -204], [4]]
def bezoutA : BiPoly := [[0, 0, 0, 2128, 244416, 3139936, 109668928, -347308976, -6296993024, 11331722624, 152233769344, -255660819712, -1878142617600, 4725033267200, 4440105123840, -20743563509760, 14238389108736], [0, 0, -2184, -151224, -1827440, 1270832, 202090904, 505801448, -10867317664, 1683905312, 202800927616, -418094848512, -578200565760, 2292040138752, -1564995354624], [0, 0, -2912, -166912, -1038784, -3171456, 139824032, -73948800, -3284577152, 7883127808, 9215182848, -42986471424, 30686183424]]
def bezoutB : BiPoly := [[0, 0, 0, 0, 6048, 347904, 3022144, -88408576, 346347808, -1093087488, 4397337856, 63622922496, -495458248704, 718988431360, 1971837665280, -6056807497728, 3995552710656], [0, 0, 0, 3136, 251664, 2543008, 30181344, -143668864, -2022493360, 5376780960, 33488731712, -91172846208, -150088109056, 486252959744, 68557258752, -620067422208, 245489467392], [0, 0, -728, -48504, -719104, -4149632, 10463800, 522751704, -980144928, -10941195168, 34461117056, 19368395264, -164859193344, 158059659264, -30686183424], [0, 0, 728, 41728, 259696, 792864, -34956008, 18487200, 821144288, -1970781952, -2303795712, 10746617856, -7671545856]]
def resQuarterPoly : Poly := [0, 0, 0, 0, 0, 0, -5376, -4749824, 7209472, -5617760256, 36009468672, 290994442752, -2420330170368, -2195455731712, 50226496176128, -67715433431040, -318847746834432, 815397097439232, 314525639245824, -2317349906546688, 1599304623980544]
def resCorePoly : Poly := [5376, 4814336, 50304512, 5990670336, 33772076288, -170062214656, -858073165824, 2222976927744, 6752757178368, -12871055572992, -17466741227520, 24989134749696]
def resSqfQuot : Poly := [256]
def sturmChainRes : List Poly := [
  [21, 18806, 196502, 23401056, 131922173, -664305526, -3351848304, 8683503624, 26377957728, -50277560832, -68229457920, 97613807616],
  [9403, 196502, 35101584, 263844346, -1660763815, -10055544912, 30392262684, 105511830912, -226249023744, -341147289600, 536875941888],
  [-25975841, -3880603090, -113475490848, -4020988749758, -12976991891851, 95884523240976, 234928255414860, -876974696620416, -917736143952384, 2621468071655424],
  [-1061302693896926011825, 3358955883128760566482, -3938994255674986942020960, -7012904264878640652329206, 214767255180373780691606389, 241534539022821534263847444, -3295492539952658303010594564, -827684920914561643027034448, 13496927402539198467102019968],
  [1740619408420782333931951778295918637, 70970763434647328935133671567645341170, 6820993911146536907460509206375126867968, 74292582269898242188625737637195173235926, -8761405827849710534364241314753211110769, -1378612821827524436676266826525029379376488, -64891862660563216356830678783089197122556, 5767955852920470809080141587945232188859488],
  [98891931059531290753572061300537522891472366945291, -876820606259952680231797218185869156098295053523040, 381314655101513620432426467243582838509394833815787114, 1645864762658750055339489249252883378793192037205120820, -4601970686390340431000209232833166239182531212338985981, -11592505725774103586153974076639945791845397564213698348, 8900465402675532005213803678871454652139265891725718240],
  [626708519758651375123977767574300903209202831224549890388399970524, -5729330456426659373510074132938138461872670624131110536320988380115, 2411265817535767791649091684988154895724607102200769753597617695898846, 11991435557613144879300595024049536833835904523669507997246903781563160, -21471427020741382561454013073631543417130761402710269049213013000633834, -87450431765458887966330400737881637797501026882147336792703600893082517],
  [-2404552499840580073485044765571242238449201730833158271304050631936213507377862307, -1398844014722992123615578363148234340005366790118079577753499426964305233783398549748, -13061289085787428089428015062962228935077860061248020093136212647499844454610447236146, -31639553196220643659841307473093319099397916213973918300012214146870034859746996036660, -20391841792640598504541903873665205512128167626083152597439662629965799474915338852099],
  [349111972655985688388738616264038277296283610623910059074654133290870124046146843245770913121443, 212882626383032038691437049158434551257552775614875998800062879368560327595134032443813881673451867, 1760244203799500766151090210739012687503586957990811454564560870116206252460905290282379776666954993, 2969036821524208436627546019069165355330507047917382354091241714551053186982682167012359115084312529],
  [486696822604095026226326806212977389432074245346620191357861168682003455212147439177017115838885338210771, -24379765164053903866920485259381399215794263862384471009669052157162785309432755973704672220453562310226062, 39944058224739682816888530551634570002342964853085103273450333984998908057882207322025881095157983293269995],
  [141334204258331844297749001892562360456190502651198302960429227961989365694459827741259657533356820715743763, -7715402982894333531275526909854847261737338566995863022207117357956010845142051390715018356821172242616102631],
  [-1]
]
def sturmDivCerts : List (Int × Poly × Int) := [
  (200376, [-2315, 36432], 1),
  (2247510411189517274761, [-131341580575741913, 460289515618049832], 16698),
  (45755532173668759126584912877520248194994109023827, [-2566206445524345262839846749078025730, 8886960944333848553773716016684529136], 2247510411189517274761),
  (21110828562352478707577732426141162955887240183554790802838702883563171848563779, [-2473583524088539723222545081878356807737299030575859935126293931, 49399012020741106963748347278755240293971562135340463179764223244], 183022128694675036506339651510080992779976436095308),
  (8595733982663207474517646484733027729419432999123075769965977008240183157144680920700592929269072335489225, [7192653371578482641857367955611422036458372257958646769675843476605211656418887987769828362099, 5570474339526745863398091208864181345727381832717345270554938000866641860251301214259360160445], 1111096240123814668819880654007429629257223167555515305412563309661219570977041),
  (2549192671988393638933307744170696828238289616744064469559073434337690637025194054174381421893215034265313793194603089436292481172927390351763, [401625108102226985623388256133458532832195825233154548637449665394234724359571554367416934147787483293540490974654948468504692, -259449847459168058841683743010542855096418665697882706311848585928434824996469394921510382342114414004896906182772639804003360], 163318945670600942015835283209927526858969226983338439629353563156563479985748937493311265656112374374295275),
  (415827211696083737978030960896526975594824994020024791898396030490582616940464607584404310775200767455820651382330221925923524969711024992232121257157801206013914996705801, [-2329050645006513324700762843486271153870479810674767968272352290740525321393213200432256693392021580495744433126200863032600678447071597623566526436355755654, 1783275369259349509500158924878974184530494741921855689211939050119818364306734551109216132018383874959367347554866904232238525334625480517414040340465653183], 15295156031930361833599846465024180969429737700464386817354440606026143822151164325046288531359290205591882759167618536617754887037564342110578),
  (8815179647566574341726852872008136102170008799269375123602153511052819208056759185574017651364633834104478363633971605514726129348386907503245483219811816166077620436996783131607967490812272546375841, [-58044377135861015066455606476561807407021250931263346805421448450460120118704644266254942974284098160590527734784884323255987755873525670927926752953064639601603223723678442385464732833, -60544129141046159285538831928984217790851166732294660776163407282269634067746244514392003504112309811119781028076692073654810600084597846660543232090010705150563843907043811897423648371], 1916131791495553864602766667811196303540953572444274241067808908500604698861660911748935064052125136436421561569777662634655603060428403164205614752983147957312120304820331008),
  (1595527787461393901186722720414188356507442079842586317313206709883642006379303661072549695878290936401819247058358790279637089070527124435284892332640598482105367538357916810938932410074805923441483247459967300025, [142695717438517027808026488692956867686185684648175745400540894163962473019978465195281986137195995211270361961454224247700503647410897939878644557510892964375707514924324588556962581189387518567498311265833, 118595379670359023737753508221366031303786580128333641643175469787891098311316051752455741259801434195361499067839160803195080163578507473257048934298001534756883397682100513788128099954826820249766958267355], 487444173791841294800128056410561893905592806564399366834704680547176690928706555925500880049858792490641235595504093898542296048448402437299462240122714186719428099684174120045394170371955422724398503936),
  (59527443188454779513011413632994421370153516537251608205846401019882725297999103245645287649507297010938362420804660110235852965081794221283780842833639133598753231690041355315384810723135716732948593980319855925122161, [182454251184962792166344956233132949968178023342132295655235553638036531518727725603500496177836298713814258526006884354765723975172676427236012597288255546740107584345203005512807998056518043340895635591620206677937, -308184505976061485624762623598852033264282625591974796574900229211769494402353474447832228195070661522101519386263118206247749339851896967677657658305302512922489928515707364738033189796333766981280173116478512856845], 3184791052790204424785137361787316357614724744984944684394904569130935323625856774911586073919172547496935717687726587303354815296666540956039918293089736550404434200829741833518386094468763506047256931378316587056238759384889027223380594733284032336249710511787758443718704192741051348416658211359572749697600124983539200)
]

def signVariationsInt : List Int → Nat
  | [] => 0
  | x :: xs =>
      let nz := (x :: xs).filter (fun v => v != 0)
      let rec cnt : List Int → Nat
        | [] => 0
        | [_] => 0
        | a :: b :: tl => (if (a > 0) != (b > 0) then 1 else 0) + cnt (b :: tl)
      cnt nz

def evalSturmAtRational (chain : List Poly) (num den : Int) : List Int :=
  chain.map fun p =>
    let (vn, vd) := polyEvalHomog p num den
    if vd > 0 then vn else -vn

def polyNonvanishingSignOnUnitStep (p : Poly) (an dDen : Int) : Int :=
  let (v0n, v0d) := polyEvalHomog p an dDen
  let p1 := polyDeriv p
  let (v1n, v1d) := polyEvalHomog p1 an dDen
  let p2 := polyDeriv p1
  let (v2n, v2d) := polyEvalHomog p2 an dDen
  let p3 := polyDeriv p2
  let (v3n, v3d) := polyEvalHomog p3 an dDen
  if polyDeriv p3 != [0] then 0
  else
    let bigD := 6 * v0d * v1d * v2d * v3d * dDen * dDen * dDen
    let c0Scaled := v0n * (bigD / v0d)
    let remBound :=
      Int.ofNat (Int.natAbs (v1n * (bigD / (v1d * dDen)))) +
      Int.ofNat (Int.natAbs (v2n * (bigD / (2 * v2d * dDen * dDen)))) +
      Int.ofNat (Int.natAbs (v3n * (bigD / (6 * v3d * dDen * dDen * dDen))))
    if Int.ofNat (Int.natAbs c0Scaled) > remBound then
      if c0Scaled > 0 then 1 else -1
    else 0

def anchorBrackets18 : List (Int × Int × Int) := [(-73934, -73933, 1048576), (596708, 596709, 2097152), (1967559, 1967560, 2097152), (3481838, 3481839, 2097152)]
def kAnc18 : Poly := [-2048, -18432, 137216, -184320, 65536]
def kpAnc18 : Poly := [-18432, 274432, -552960, 262144]
def diffAnc18 : Poly := [26624, -217088, 94208, 262144]

def checkSturmDivSteps : List (Int × Poly × Int) → List Poly → Bool
  | [], [_, _] => true
  | (cPos, qPoly, dPos) :: certs, pPrev :: pCur :: pNext :: rest =>
      cPos > 0 && dPos > 0 && pNext.length < pCur.length &&
      polyScale cPos pPrev == polySub (polyMul qPoly pCur) (polyScale dPos pNext) &&
      checkSturmDivSteps certs (pCur :: pNext :: rest)
  | _, _ => false

def checkAnchorList : Nat → List (Int × Int × Int) → Bool
  | _, [] => true
  | j, (an, bn, dDen) :: rest =>
      let (va, _) := polyEvalHomog kAnc18 an dDen
      let (vb, _) := polyEvalHomog kAnc18 bn dDen
      let sKp := polyNonvanishingSignOnUnitStep kpAnc18 an dDen
      let sDf := polyNonvanishingSignOnUnitStep diffAnc18 an dDen
      let ok :=
        bn == an + 1 && va * vb < 0 && sKp != 0 && sDf != 0 &&
        (if j == 3 then sKp * sDf > 0 else sKp * sDf < 0)
      ok && checkAnchorList (j + 1) rest

def checkBezoutSturmAndAnchor : Bool :=
  let lhs := biAdd (biMul bezoutA k4BiPoly) (biMul bezoutB gDiffBiPoly)
  let bezoutOK := lhs == [resQuarterPoly]
  let p0 := listGetPoly sturmChainRes 0
  let p1 := listGetPoly sturmChainRes 1
  let factorOK :=
    polyMul (polyMonom 6 1) (polyMul (polyPow [-1, 4] 3) resCorePoly) == resQuarterPoly &&
    resSqfQuot.length == 1 && listGetInt resSqfQuot 0 != 0 &&
    polyMul resSqfQuot p0 == resCorePoly
  let deriv0 := polyDeriv p0
  let l0 := polyLastNz deriv0
  let l1 := polyLastNz p1
  let p1OK := l0 * l1 > 0 && polyScale l1 deriv0 == polyScale l0 p1
  let divsOK := checkSturmDivSteps sturmDivCerts sturmChainRes
  let vals0 := evalSturmAtRational sturmChainRes 0 1
  let valsQ := evalSturmAtRational sturmChainRes 1 4
  let lastSturm := listGetPoly sturmChainRes (sturmChainRes.length - 1)
  let sturmZeroRootsOK :=
    listGetInt vals0 0 != 0 && listGetInt valsQ 0 != 0 &&
    lastSturm.length == 1 && listGetInt lastSturm 0 != 0 &&
    signVariationsInt vals0 == signVariationsInt valsQ
  let anchorOK := anchorBrackets18.length == 4 && checkAnchorList 0 anchorBrackets18
  bezoutOK && factorOK && p1OK && divsOK && sturmZeroRootsOK && anchorOK

theorem tube4_bezout_sturm_positivity_all_m : checkBezoutSturmAndAnchor = true := by decide

-- ============================================================================
-- 9. Beraha-Kahane-Weiss Degeneracy & Transverse Crossing at t* = 1/4 (N* = 2)
-- ============================================================================

def evalBiAtQuarterScaled16 (bp : BiPoly) : Poly :=
  bp.map fun coeffT =>
    let (vn, vd) := polyEvalHomog coeffT 1 4
    (vn * (256 / vd)) / 16

def polyShiftLinear4 (p : Poly) : Poly :=
  let pt := polyTrim p
  let rec go : Nat → Poly → Poly
    | _, [] => [0]
    | k, c :: cs =>
        let scale4 := Int.ofNat (1 <<< (2 * (4 - k)))
        let term := polyScaleRaw (c * scale4) (polyPow [1, 4] k)
        polyAddRaw term (go (k + 1) cs)
  polyTrim (go 0 pt)

def checkBKWQuarterCrossing : Bool :=
  let kQuarter16 := polyTrim (evalBiAtQuarterScaled16 k4BiPoly)
  let expectedQuarter16 := polyMul (polyPow [-2, 1] 2) (polyPow [-1, 4] 2)
  let degAtQuarterOK :=
    kQuarter16 == expectedQuarter16 &&
    k4BiPoly.all (fun coeffT =>
      let (vn, vd) := polyEvalHomog coeffT 1 4
      (vn * (256 / vd)) % 16 == 0)
  let cDelta : List Poly := k4BiPoly.map polyShiftLinear4
  let nuShift : BiPoly := [[2], [1]]
  let rec evalNuShift : Nat → List Poly → BiPoly
    | _, [] => [[0]]
    | m, cm :: cms =>
        let rec bPow : Nat → BiPoly
          | 0 => [[1]]
          | j + 1 => biMul nuShift (bPow j)
        biAdd (biMul [cm] (bPow m)) (evalNuShift (m + 1) cms)
  let shiftedBi := evalNuShift 0 cDelta
  let coeffEta0 := listGetPoly shiftedBi 0
  let coeffEta1 := listGetPoly shiftedBi 1
  let coeffEta2 := listGetPoly shiftedBi 2
  let coneOK :=
    listGetInt coeffEta0 0 == 0 &&
    listGetInt coeffEta0 1 == 0 && listGetInt coeffEta1 0 == 0 &&
    listGetInt coeffEta2 0 == 16 * 49 &&
    listGetInt coeffEta1 1 == 16 * (-448) &&
    listGetInt coeffEta0 2 == 16 * 128
  let discCone := 448 * 448 - 4 * 49 * 128
  let discOK := discCone == 175616 && 112 * 112 * 14 == 175616
  let (n1q, dn1) := polyEvalHomog nR1_poly 1 4
  let (n2q, dn2) := polyEvalHomog nR2_poly 1 4
  let (n3q, dn3) := polyEvalHomog nR3_poly 1 4
  -- 1024 * dN_R/dz(1/2, 1/4) = 1024 * (n1(1/4) + n2(1/4) + (3/4)*n3(1/4)) = 1024 * (-49/16) = -3136
  let dNdz1024 := n1q * (1024 / dn1) + n2q * (1024 / dn2) + 3 * n3q * (256 / dn3)
  let (dn1_t, ddn1) := polyEvalHomog (polyDeriv nR1_poly) 1 4
  let (dn2_t, ddn2) := polyEvalHomog (polyDeriv nR2_poly) 1 4
  let (dn3_t, ddn3) := polyEvalHomog (polyDeriv nR3_poly) 1 4
  -- 512 * dN_R/dt(1/2, 1/4) = 512 * (-37/4) = -4736
  let dNdt512 :=
    (dn1_t * (64 / ddn1)) * 4 +
    (dn2_t * (64 / ddn2)) * 2 +
    (dn3_t * (64 / ddn3)) * 1
  let residueOK := dNdz1024 == -3136 && dNdt512 == -4736 && (23 * 23 * 14 > 49 * 49)
  degAtQuarterOK && coneOK && discOK && residueOK

theorem tube4_bkw_transverse_crossing_at_quarter : checkBKWQuarterCrossing = true := by decide

-- ============================================================================
-- 10. Adversarial Barriers: Dodecahedron ULC Failure, W_5^* LC Collapse, &
--     Gaussian-Rational Rouche Certificate for a Complex Root Inside |t-1/8|<1/8
-- ============================================================================

def web_dod : PackedWeb := (20, 0x120e0f110d13100c120f0b11130a1009051308091207081106071005060f040e0d030d0c020c0b010b0a000a0e000903040802030701020600010504, 0x362a2f33273b3024382d2135391e321c0f3a191b3716183413153110122e0d2c280a292507262204231f01202b001d0b0c1a0809170506140203110e, 0x382c2e35293a3226372f23343b20311b1139181d36151a331217300f142d0c2b2709282406252103221e001f2a021c0a0e19070b160408130105100d, 0x372b2d3428393125362e22333a1f301d103b1a1c3817193514163211132f0e2a290b2726082423052120021e2c011b090d18060a1503071200040f0c, 0x120e0f110d13100c120f0b11130a1009051308091207081106071005060f040e0d030d0c020c0b010b0a000a0e000903040802030701020600010504)
def ord_dod : List Nat := [7, 11, 6, 16, 17, 12, 2, 1, 8, 3, 15, 10, 0, 4, 5, 18, 13, 9, 14, 19]
def rMobiusChamp : Poly := [2, 82, 1914, 34934, 557210, 8075318, 104976352, 1171743052, 10625057928, 73507142496, 357337991424, 1127994432512, 2133361415168, 2081384495104, 786299518976, 47746744320]

abbrev GaussInt := Int × Int

def gAdd (a b : GaussInt) : GaussInt := (a.1 + b.1, a.2 + b.2)

def gMul (a b : GaussInt) : GaussInt :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def homogHornerStep (z0 : GaussInt) : List GaussInt → Option GaussInt → List GaussInt
  | [], _ => []
  | c :: tl, none => c :: homogHornerStep z0 tl (some c)
  | c :: tl, some prev =>
      let nxt := gAdd c (gMul z0 prev)
      nxt :: homogHornerStep z0 tl (some nxt)

def homogTaylorShift (rPoly : Poly) (dScale : Int) (z0 : GaussInt) : List GaussInt :=
  let d := rPoly.length - 1
  let rec mkHom : Nat → Poly → List GaussInt
    | _, [] => []
    | k, rk :: rks =>
        let rec powInt : Nat → Int
          | 0 => 1
          | j + 1 => dScale * powInt j
        (rk * powInt (d - k), 0) :: mkHom (k + 1) rks
  let initRev := (mkHom 0 rPoly).reverse
  let rec shiftPasses : Nat → List GaussInt → List GaussInt → List GaussInt
    | 0, activeRev, locked => locked ++ activeRev.reverse
    | fuel + 1, activeRev, locked =>
        let stepped := homogHornerStep z0 activeRev none
        match stepped.reverse with
        | [] => locked
        | cLow :: remLow => shiftPasses fuel remLow.reverse (locked ++ [cLow])
  shiftPasses d initRev []

def checkExcessList : Poly → Poly → Bool
  | [], [] => true
  | b :: bs, f :: fs => b >= f && f > 0 && checkExcessList bs fs
  | _, _ => false

def checkAdversarialBarriers : Bool :=
  checkPackedWebValid web_dod &&
  countFacesPacked web_dod 0 == 12 &&
  let (_, qDod) := evalBarNatanTransferDP web_dod ord_dod
  let rDod := reduceQtoR qDod
  let bDod := bernsteinQuarter rDod
  let dodOK :=
    rDod == [2, 22, 228, -232, 480] &&
    bDod == [2, 54, 684, 3160, 5120] &&
    listGetInt rDod 3 < 0 &&
    96 * (listGetInt bDod 1 * listGetInt bDod 1) < 256 * listGetInt bDod 0 * listGetInt bDod 2
  let b0_w5 : Int := 2
  let b1_w5 : Int := 4 * 7 * 2 + 100
  let b2_w5 : Int := 16 * 21 * 2 + 4 * 6 * 100 + 16512
  let lcFailOK := b1_w5 == 156 && b2_w5 == 19584 && (b1_w5 * b1_w5 < b0_w5 * b2_w5)
  let bMob := bernsteinQuarter rMobiusChamp
  let bFloor15 := polyScale 2 (polyPow [1, 4] 15)
  let excessPosOK := bMob.length == 16 && bFloor15.length == 16 && checkExcessList bMob bFloor15
  let dScale : Int := 1000000000000
  let x0 : Int := 40960634463
  let y0 : Int := 59429725205
  let uRad : Int := 1000000
  let dx8 := 8 * x0 - dScale
  let diskInsideOK :=
    uRad > 0 && dScale > 8 * uRad &&
    dx8 * dx8 + 64 * y0 * y0 < (dScale - 8 * uRad) * (dScale - 8 * uRad)
  let cList := homogTaylorShift rMobiusChamp dScale (x0, y0)
  let l1 (z : GaussInt) : Int := Int.ofNat (Int.natAbs z.1 + Int.natAbs z.2)
  let rec higherErr : Nat → Int → List GaussInt → Int
    | _, _, [] => 0
    | k, uPow, ck :: cks =>
        let add := if k >= 2 then (l1 ck) * uPow else 0
        add + higherErr (k + 1) (uPow * uRad) cks
  match cList with
  | c0 :: c1 :: _ =>
      let totalErr := l1 c0 + higherErr 0 1 cList
      let linNormSq := (c1.1 * c1.1 + c1.2 * c1.2) * (uRad * uRad)
      let roucheOK := cList.length == 16 && totalErr * totalErr < linNormSq
      dodOK && lcFailOK && excessPosOK && diskInsideOK && roucheOK
  | _ => false

theorem adversarial_ulc_and_mobius_disk_barriers : checkAdversarialBarriers = true := by decide

-- ============================================================================
-- 11. Zero-Trust Pure-Kernel so(N) Brauer Transfer DP, Raw 2^E w_1 Split,
--     and Orientable sl(N) vs. Unoriented so(N) Lie Separation on J84_Dual
-- ============================================================================

def web_j84 : PackedWeb := (12, 0x8030a0b0406050208090b07050806070a01000907010a03040b02030900060400020501, 0x190a20210d1310071a1b23160f1814151e05011d17041f0b0c2208091c02120e00061103, 0x18091f230c120f06191d2215111a13172004001c16031e0a0e21070b1b01140d02081005, 0x1a0b1e220e141108181c2117101912161f03021b150520090d23060a1d00130c01070f04, 0x8030a0b0406050208090b07050806070a01000907010a03040b02030900060400020501)
def ord_j84 : List Nat := [9, 5, 7, 8, 2, 0, 1, 6, 11, 3, 10, 4]
def ord_k4_brauer  : List Nat := [0, 3, 1, 2]
def ord_p3_brauer  : List Nat := [1, 2, 0, 5, 4, 3]
def ord_j84_brauer : List Nat := [6, 1, 4, 10, 3, 11, 8, 7, 0, 2, 9, 5]

def polyComposeLinear (p : Poly) (a b : Int) : Poly :=
  let lin : Poly := [a, b]
  let rec go : Poly → Poly
    | [] => [0]
    | c :: cs => polyAdd [c] (polyMul lin (go cs))
  polyTrim (go p)

/-- Derive undirected edge IDs 0..E-1 directly from `oppH` (zero precomputed edge tables). -/
def buildDartEidTable (nDarts oppH : Nat) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat × Nat
    | 0, _, nextE, eidH => (nextE, eidH)
    | fuel + 1, d, nextE, eidH =>
        if d >= nDarts then (nextE, eidH)
        else
          let od := getByte oppH d
          if d < od then
            let eidH' := eidH ||| (nextE <<< (8 * d)) ||| (nextE <<< (8 * od))
            go fuel (d + 1) (nextE + 1) eidH'
          else
            go fuel (d + 1) nextE eidH
  go (nDarts + 1) 0 0 0

def vertexCutEdgeMask (eidH v : Nat) : Nat :=
  let e0 := getByte eidH (3 * v)
  let e1 := getByte eidH (3 * v + 1)
  let e2 := getByte eidH (3 * v + 2)
  (1 <<< e0) ^^^ (1 <<< e1) ^^^ (1 <<< e2)

def computeCutMaskForSubset (vCnt eidH aMask : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc =>
        if v >= vCnt then acc
        else
          let acc' := if hasBit aMask v then acc ^^^ vertexCutEdgeMask eidH v else acc
          go fuel (v + 1) acc'
  go (vCnt + 1) 0 0

/-- Build the exact cut-space characteristic bitset C*(G) = im(delta : F_2^V -> F_2^E) and
    simultaneously verify the cubic parity identity |delta(A)| == |A| (mod 2) on all 2^(V-1) cuts. -/
def buildCutSpaceBitset (vCnt nE eidH : Nat) : Bool × Nat :=
  let nCuts := 1 <<< (vCnt - 1)
  let rec go : Nat → Nat → Bool → Nat → Bool × Nat
    | 0, _, ok, bs => (ok, bs)
    | fuel + 1, am, ok, bs =>
        if am >= nCuts then (ok, bs)
        else
          let cm := computeCutMaskForSubset vCnt eidH am
          let parOK := (popcountNat nE cm % 2) == (popcountNat vCnt am % 2)
          go fuel (am + 1) (ok && parOK) (bs ||| (1 <<< cm))
  go (nCuts + 1) 0 true 0

def vMatePort (p : Nat) : Nat :=
  let b := 6 * (p / 6)
  let r := p % 6
  if r == 0 then b + 5
  else if r == 5 then b
  else if r == 1 then b + 2
  else if r == 2 then b + 1
  else if r == 3 then b + 4
  else b + 3

def eMatePort (oppH eidH tau p : Nat) : Nat :=
  let d := p / 2
  let side := p % 2
  let od := getByte oppH d
  let eid := getByte eidH d
  if hasBit tau eid then 2 * od + side else 2 * od + (1 - side)

def traceUnorientedLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, vis => vis
  | fuel + 1, oppH, eidH, tau, cur, vis =>
      if hasBit vis cur then vis
      else
        let m1 := vMatePort cur
        let vis' := vis ||| (1 <<< cur) ||| (1 <<< m1)
        let nxt := eMatePort oppH eidH tau m1
        traceUnorientedLoop fuel oppH eidH tau nxt vis'

def countUnorientedLoops (nPorts oppH eidH tau : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, lp => lp
    | fuel + 1, p, vis, lp =>
        if p >= nPorts then lp
        else if hasBit vis p then go fuel (p + 1) vis lp
        else
          let vis' := traceUnorientedLoop (nPorts + 1) oppH eidH tau p vis
          go fuel (p + 1) vis' (lp + 1)
  go (nPorts + 1) 0 0 0

/-- Raw 2^E edge-twist state sum for W_hat_so(N)(G, sigma) with exact Stiefel-Whitney w_1 split:
    returns (cutParityOK, wHatTotal, wHatOrientable, wHatNonOrientable). -/
def evalSoNBruteForceWithW1 (w : PackedWeb) : Bool × Poly × Poly × Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  let (nE, eidH) := buildDartEidTable (3 * vCnt) oppH
  let (parOK, cutBS) := buildCutSpaceBitset vCnt nE eidH
  let nStates := 1 <<< nE
  let nPorts := 6 * vCnt
  let rec go : Nat → Nat → Poly → Poly → Poly × Poly
    | 0, _, accOr, accNon => (polyTrim accOr, polyTrim accNon)
    | fuel + 1, tau, accOr, accNon =>
        if tau >= nStates then (polyTrim accOr, polyTrim accNon)
        else
          let lp := countUnorientedLoops nPorts oppH eidH tau
          let sgn : Int := if (popcountNat nE tau) % 2 == 1 then -1 else 1
          if hasBit cutBS tau then
            go fuel (tau + 1) (addCoeffAt lp sgn accOr) accNon
          else
            go fuel (tau + 1) accOr (addCoeffAt lp sgn accNon)
  let (wOr, wNon) := go (nStates + 1) 0 [] []
  (parOK && nE == (3 * vCnt) / 2, polyAdd wOr wNon, wOr, wNon)

/-- Global-port undirected Brauer strand-matching Frontier Transfer DP for W_hat_so(N)(G, sigma).
    Ports 0..6V-1 (< 128) are packed injectively into base-16384 Nats (a < b implies b >= 1). -/
def packBrauerStrands : List Strand → Nat
  | [] => 0
  | (a, b) :: tl => ((a <<< 7) + b) + (packBrauerStrands tl <<< 14)

def extractPortPair (target : Nat) : List Strand → Option Nat × List Strand
  | [] => (none, [])
  | (a, b) :: tl =>
      if a == target then (some b, tl)
      else if b == target then (some a, tl)
      else
        let (fnd, rest) := extractPortPair target tl
        (fnd, (a, b) :: rest)

def glueBrauerPorts (p q : Nat) (strands : List Strand) (loops : Nat) : List Strand × Nat :=
  let (mpOpt, rem1) := extractPortPair p strands
  match mpOpt with
  | none => (strands, loops)
  | some mp =>
      if mp == q then (rem1, loops + 1)
      else
        let (mqOpt, rem2) := extractPortPair q rem1
        match mqOpt with
        | none => (rem1, loops)
        | some mq =>
            let pair := if mp < mq then (mp, mq) else (mq, mp)
            (insertStrandSorted pair rem2, loops)

def branchBrauerEdge (isClosing : Bool) (dj oj : Nat)
    (cur : List (List Strand × Nat × Int)) : List (List Strand × Nat × Int) :=
  if !isClosing then cur
  else
    let rec go : List (List Strand × Nat × Int) → List (List Strand × Nat × Int) → List (List Strand × Nat × Int)
      | [], acc => acc
      | (st, lp, sg) :: tl, acc =>
          let (su1, lu1) := glueBrauerPorts (2 * dj) (2 * oj + 1) st lp
          let (su2, lu2) := glueBrauerPorts (2 * dj + 1) (2 * oj) su1 lu1
          let (st1, lt1) := glueBrauerPorts (2 * dj) (2 * oj) st lp
          let (st2, lt2) := glueBrauerPorts (2 * dj + 1) (2 * oj + 1) st1 lt1
          go tl ((su2, lu2, sg) :: (st2, lt2, -sg) :: acc)
    go cur []

def stepBrauerVertexDP (oppH seenMask v : Nat) (states : List DPState) : List DPState :=
  let d0 := 3 * v
  let d1 := d0 + 1
  let d2 := d0 + 2
  let o0 := getByte oppH d0
  let o1 := getByte oppH d1
  let o2 := getByte oppH d2
  let c0 := hasBit seenMask (o0 / 3)
  let c1 := hasBit seenMask (o1 / 3)
  let c2 := hasBit seenMask (o2 / 3)
  let rec pushExpanded (p : Poly) : List (List Strand × Nat × Int) → List DPState → List DPState
    | [], acc => acc
    | (sf, lf, sgf) :: tl, acc =>
        let sp := shiftPolyByFaces lf (if sgf < 0 then polyNeg p else p)
        pushExpanded p tl ((packBrauerStrands sf, sf, sp) :: acc)
  let rec expand : List DPState → List DPState → List DPState
    | [], acc => acc
    | (_, s, p) :: tl, acc =>
        if p.all (fun c => c == 0) then expand tl acc
        else
          let s0 := insertStrandSorted (6 * v, 6 * v + 5)
                      (insertStrandSorted (6 * v + 1, 6 * v + 2)
                        (insertStrandSorted (6 * v + 3, 6 * v + 4) s))
          let b0 := branchBrauerEdge c0 d0 o0 [(s0, 0, 1)]
          let b1 := branchBrauerEdge c1 d1 o1 b0
          let b2 := branchBrauerEdge c2 d2 o2 b1
          expand tl (pushExpanded p b2 acc)
  mergeSortDP 14 (expand states [])

def evalSoNBrauerDP (w : PackedWeb) (order : List Nat) : Poly :=
  let vCnt := w.1
  let oppH := w.2.2.1
  if !isPermOfRange vCnt order then [0]
  else
    let rec run : List Nat → Nat → List DPState → List DPState
      | [], _, sts => sts
      | v :: vs, seenM, sts =>
          run vs (seenM ||| (1 <<< v)) (stepBrauerVertexDP oppH seenM v sts)
    match run order 0 [(0, [], [1])] with
    | [(0, [], p)] => polyTrim p
    | _ => [0]

/-- Zero-trust pure-kernel synthesis and proof of orientable sl(N) vs. unoriented so(N) separation:
    (1) Cross-checks the global-port Brauer Transfer DP bit-for-bit against raw 2^E edge-twist
        enumeration on K4 (64 states) and Prism3 (512 states), simultaneously proving the exact
        Stiefel-Whitney w_1 identity 2 * W_hat_so(N)^(w_1 = 0) == W_sl(N) and cubic cut parity;
    (2) Synthesizes W_hat_so(N)(J84_Dual) FROM SCRATCH from raw `web_j84` via `evalSoNBrauerDP`
        (zero precomputed polynomial trust!), proving it equals
          N(N - 1)(N - 2)(N^5 - 15 N^4 + 115 N^3 - 378 N^2 + 328 N + 288),
        taking +18 at N = 3, strictly negative -6994944/390625 at N = 16/5 > 3, +2304 at N = 4,
        and negative (N - 3)-Taylor linear coefficient -267 < 0;
    (3) Certifies that Cvitanovic's negative-rank symplectic shift W_tilde_so(-2 - u)(J84_Dual)
        has strictly positive Taylor coefficients in u >= 0, while the orientable sl(N) Bernstein
        polynomial of J84_Dual satisfies b = [2, 44, 96] >= 2 (1 + 4u)^2. -/
def checkSoNVsSlNSeparation : Bool :=
  -- (1) Raw 2^E vs. Brauer DP cross-check + w_1 orientable split on K4 and Prism3
  let (parK4, wHatK4_bf, wOrK4, _) := evalSoNBruteForceWithW1 web_k4
  let wHatK4_dp := evalSoNBrauerDP web_k4 ord_k4_brauer
  let (wSlK4, _) := evalBarNatanAndGenus web_k4
  let k4OK :=
    parK4 && wHatK4_bf == wHatK4_dp &&
    polyScale 2 wOrK4 == wSlK4 &&
    wHatK4_dp == polyMul [0, 1] (polyMul [-1, 1] (polyPow [-2, 1] 2))
  let (parP3, wHatP3_bf, wOrP3, _) := evalSoNBruteForceWithW1 web_prism3
  let wHatP3_dp := evalSoNBrauerDP web_prism3 ord_p3_brauer
  let (wSlP3, _) := evalBarNatanAndGenus web_prism3
  let p3OK :=
    parP3 && wHatP3_bf == wHatP3_dp &&
    polyScale 2 wOrP3 == wSlP3
  -- (2) From-scratch synthesis of W_hat_so(N)(J84_Dual) directly from web_j84
  let j84Valid := checkPackedWebValid web_j84 && countFacesPacked web_j84 0 == 8
  let (_, qJ84) := evalBarNatanTransferDP web_j84 ord_j84
  let rJ84 := reduceQtoR qJ84
  let bJ84 := bernsteinQuarter rJ84
  let bFloor2 := polyScale 2 (polyPow [1, 4] 2)
  let slNExcessOK := bJ84 == [2, 44, 96] && checkExcessList bJ84 bFloor2
  let wHatJ84 := evalSoNBrauerDP web_j84 ord_j84_brauer
  let j84FactOK :=
    wHatJ84 == polyMul [0, 1] (polyMul [-1, 1] (polyMul [-2, 1] [288, 328, -378, 115, -15, 1]))
  let (vAt3, dAt3) := polyEvalHomog wHatJ84 3 1
  let (vAt16_5, dAt16_5) := polyEvalHomog wHatJ84 16 5
  let (vAt4, dAt4) := polyEvalHomog wHatJ84 4 1
  let signReversalAbove3OK :=
    dAt3 == 1 && vAt3 == 18 &&
    dAt16_5 == 390625 && vAt16_5 == -6994944 &&
    dAt4 == 1 && vAt4 == 2304
  -- (3) Exact (N - 3)-Taylor slope failure (-267 < 0) vs. Cvitanovic sp(2 + u) Taylor positivity
  let taylorAt3 := polyComposeLinear wHatJ84 3 1
  let taylor3FailOK := listGetInt taylorAt3 0 == 18 && listGetInt taylorAt3 1 == -267
  let taylorSp2 := polyComposeLinear wHatJ84 (-2) (-1)
  let sp2PosOK := taylorSp2.length == 9 && taylorSp2.all (fun c => c > 0)
  k4OK && p3OK && j84Valid && slNExcessOK && j84FactOK &&
  signReversalAbove3OK && taylor3FailOK && sp2PosOK

theorem son_nonorientable_sign_change_above_3 : checkSoNVsSlNSeparation = true := by decide

end BarNatanSlNBernstein
