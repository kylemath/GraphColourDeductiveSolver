namespace BarNatanLieSkeinAndBernsteinControls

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

def polyEvalHomog (p : Poly) (num den : Int) : Int × Int :=
  let rec go : Poly → Int → Int → Int × Int
    | [], _, _ => (0, 1)
    | [c], _, _ => (c, 1)
    | c :: cs, n, d =>
        let (subN, subD) := go cs n d
        (c * subD * d + n * subN, subD * d)
  go (polyTrim p) num den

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

def Statement : Prop :=
  checkAllControls = true ∧
  (checkIHXTriple web_cube web_cube_H web_cube_X 0 1 &&
   checkIHXTriple web_prism3 web_p3_H web_p3_X 0 3) = true

end BarNatanLieSkeinAndBernsteinControls
