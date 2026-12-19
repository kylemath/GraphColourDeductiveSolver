namespace ZhuangDodecahedronChiralDisproof

abbrev Zs := Int × Int × Int × Int
abbrev Vec3 := Zs × Zs × Zs

def zZero : Zs := (0, 0, 0, 0)
def zOne  : Zs := (1, 0, 0, 0)

def zAdd (a b : Zs) : Zs :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def zSub (a b : Zs) : Zs :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

def zMul (a b : Zs) : Zs :=
  let (a0, a1, a2, a3) := a
  let (b0, b1, b2, b3) := b
  let c0 := a0*b0
  let c1 := a0*b1 + a1*b0
  let c2 := a0*b2 + a1*b1 + a2*b0
  let c3 := a0*b3 + a1*b2 + a2*b1 + a3*b0
  let c4 := a1*b3 + a2*b2 + a3*b1
  let c5 := a2*b3 + a3*b2
  let c6 := a3*b3
  (c0 + c4 - c6, c1 + c5, c2 - c4 + 2*c6, c3 - c5)

def vDot (u v : Vec3) : Zs :=
  zAdd (zAdd (zMul u.1 v.1) (zMul u.2.1 v.2.1)) (zMul u.2.2 v.2.2)

def vCross (u v : Vec3) : Vec3 :=
  (zSub (zMul u.2.1 v.2.2) (zMul u.2.2 v.2.1),
   zSub (zMul u.2.2 v.1)   (zMul u.1 v.2.2),
   zSub (zMul u.1 v.2.1)   (zMul u.2.1 v.1))

def vDet3 (u v w : Vec3) : Zs :=
  vDot u (vCross v w)

def dodVerts : Array (Nat × Nat × Nat) := #[
  (1, 2, 0),
  (0, 4, 3),
  (3, 6, 5),
  (5, 8, 7),
  (7, 9, 1),
  (11, 10, 2),
  (12, 13, 4),
  (14, 15, 6),
  (16, 17, 8),
  (18, 19, 9),
  (20, 12, 10),
  (21, 14, 13),
  (22, 16, 15),
  (23, 18, 17),
  (24, 11, 19),
  (25, 20, 26),
  (27, 21, 25),
  (28, 22, 27),
  (29, 23, 28),
  (26, 24, 29)
]

def dodU0 : Array Vec3 := #[
  ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0)),
  ((0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0)),
  ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
  ((0, -1, 0, 0), (0, 0, 0, 0), (0, 0, -1, 0)),
  ((0, 0, 1, 0), (0, 0, 0, 0), (0, -1, 0, 0)),
  ((0, 0, 0, 1), (0, 0, -1, 0), (0, 0, -1, 0)),
  ((-1, 0, 1, 0), (0, -1, 0, 0), (0, 0, 0, 1)),
  ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0)),
  ((1, 0, -1, 0), (0, 0, 0, -1), (0, 1, 0, 0)),
  ((0, 0, 1, 0), (0, -1, 0, 0), (0, 0, 0, 0)),
  ((0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 0)),
  ((0, 0, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0)),
  ((0, 0, -1, 0), (0, 0, 1, 0), (0, 0, 0, -1)),
  ((0, 0, 0, -1), (0, -1, 0, 0), (-1, 0, 1, 0)),
  ((1, 0, -1, 1), (0, 0, 0, -1), (1, 0, -1, -1)),
  ((0, 1, -1, -1), (-1, 0, 1, 0), (-1, 0, 1, -1)),
  ((0, 1, 1, -1), (-1, 0, 1, 1), (-1, 0, 1, 0)),
  ((1, 0, -1, -1), (-1, 0, 1, -1), (0, 0, 0, -1)),
  ((0, 0, 0, 1), (1, 0, -1, 0), (0, -1, 0, 0)),
  ((0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 0)),
  ((0, 1, 0, 0), (0, 0, 0, 1), (-1, 0, 1, 0)),
  ((-1, 0, 1, 1), (1, 0, -1, 0), (0, -1, -1, 1)),
  ((-1, 0, 2, 0), (0, -1, -1, 1), (0, -1, 1, 1)),
  ((1, 0, -1, 1), (0, 1, -1, -1), (1, 0, -1, 0)),
  ((0, -1, 0, 0), (1, 0, -1, 0), (0, 0, 0, 1)),
  ((-1, 0, 1, 0), (1, 0, -1, 1), (0, -1, 1, 1)),
  ((0, 0, 0, 1), (1, 0, -1, -1), (1, 0, -1, 1)),
  ((0, 1, 1, -1), (0, -1, 1, 1), (-1, 0, 2, 0)),
  ((0, -1, 1, 1), (1, 0, -2, 0), (0, -1, -1, 1)),
  ((-1, 0, 1, 0), (0, -1, -1, 1), (-1, 0, 1, 1))
]

def checkAllUnitNorm : Bool :=
  (List.range 30).all fun e => vDot dodU0[e]! dodU0[e]! == zOne

def checkAllVertexOrth : Bool :=
  (List.range 20).all fun v =>
    let (a, b, c) := dodVerts[v]!
    let ua := dodU0[a]!; let ub := dodU0[b]!; let uc := dodU0[c]!
    vDot ua ub == zZero && vDot ub uc == zZero && vDot uc ua == zZero

def checkAllLinesDistinct : Bool :=
  (List.range 30).all fun i =>
    (List.range 30).all fun j =>
      if i < j then
        let cr := vCross dodU0[i]! dodU0[j]!
        cr.1 != zZero || cr.2.1 != zZero || cr.2.2 != zZero
      else true

def dodTauEdge : Array Nat :=
  #[28,27,22,29,23,26,24,25,20,21,16,15,17,18,19,11,10,12,13,14,8,9,2,4,6,7,5,1,0,3]

def checkTauEdgeAut : Bool :=
  dodTauEdge.size == 30 &&
  (List.range 30).all (fun e => dodTauEdge[dodTauEdge[e]!]! == e && dodTauEdge[e]! != e) &&
  (List.range 20).all (fun v =>
    let (a, b, c) := dodVerts[v]!
    let ta := dodTauEdge[a]!; let tb := dodTauEdge[b]!; let tc := dodTauEdge[c]!
    (List.range 20).any fun w =>
      let (x, y, z) := dodVerts[w]!
      (ta == x || ta == y || ta == z) &&
      (tb == x || tb == y || tb == z) &&
      (tc == x || tc == y || tc == z))

def checkAntipodalDotsConst : Bool :=
  (List.range 30).all fun e =>
    let d := vDot dodU0[e]! dodU0[dodTauEdge[e]!]!
    zMul d d == (5, 0, -8, 0)

def Statement : Prop :=
  checkAllUnitNorm = true ∧
  checkAllVertexOrth = true ∧
  checkAllLinesDistinct = true ∧
  (vDet3 dodU0[0]! dodU0[1]! dodU0[2]! = (1, 0, 0, 0) ∧
   vDet3 dodU0[0]! dodU0[1]! dodU0[5]! = (0, 0, 0, 1) ∧
   vDet3 dodU0[0]! dodU0[2]! dodU0[5]! = (0, 0, 1, 0) ∧
   vDet3 dodU0[1]! dodU0[2]! dodU0[5]! = (0, 0, -1, 0)) ∧
  (checkTauEdgeAut = true ∧
   checkAntipodalDotsConst = true ∧
   zMul (vDot dodU0[0]! dodU0[16]!) (vDot dodU0[0]! dodU0[16]!) = (1, 2, -1, -4) ∧
   zMul (vDot dodU0[28]! dodU0[10]!) (vDot dodU0[28]! dodU0[10]!) = (1, -2, -1, 4)) ∧
  ((5 : Int)^4 + 5^2 - 1) % 11 = 0

end ZhuangDodecahedronChiralDisproof
