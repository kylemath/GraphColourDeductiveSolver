namespace DihedralD6GroupRingOrthogonalProjectors

structure ZD6 where
  r0 : Int
  r1 : Int
  r2 : Int
  r3 : Int
  r4 : Int
  r5 : Int
  s0 : Int
  s1 : Int
  s2 : Int
  s3 : Int
  s4 : Int
  s5 : Int
  deriving DecidableEq, Repr

def zd6Zero : ZD6 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def zd6One  : ZD6 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def zd6R    : ZD6 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def zd6S    : ZD6 := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩

def zd6Add (x y : ZD6) : ZD6 :=
  ⟨x.r0 + y.r0, x.r1 + y.r1, x.r2 + y.r2, x.r3 + y.r3, x.r4 + y.r4, x.r5 + y.r5,
   x.s0 + y.s0, x.s1 + y.s1, x.s2 + y.s2, x.s3 + y.s3, x.s4 + y.s4, x.s5 + y.s5⟩

def zd6Scale (c : Int) (x : ZD6) : ZD6 :=
  ⟨c * x.r0, c * x.r1, c * x.r2, c * x.r3, c * x.r4, c * x.r5,
   c * x.s0, c * x.s1, c * x.s2, c * x.s3, c * x.s4, c * x.s5⟩

def zd6Mul (x y : ZD6) : ZD6 :=
  { r0 := x.r0*y.r0 + x.r1*y.r5 + x.r2*y.r4 + x.r3*y.r3 + x.r4*y.r2 + x.r5*y.r1
        + x.s0*y.s0 + x.s1*y.s1 + x.s2*y.s2 + x.s3*y.s3 + x.s4*y.s4 + x.s5*y.s5,
    r1 := x.r0*y.r1 + x.r1*y.r0 + x.r2*y.r5 + x.r3*y.r4 + x.r4*y.r3 + x.r5*y.r2
        + x.s0*y.s5 + x.s1*y.s0 + x.s2*y.s1 + x.s3*y.s2 + x.s4*y.s3 + x.s5*y.s4,
    r2 := x.r0*y.r2 + x.r1*y.r1 + x.r2*y.r0 + x.r3*y.r5 + x.r4*y.r4 + x.r5*y.r3
        + x.s0*y.s4 + x.s1*y.s5 + x.s2*y.s0 + x.s3*y.s1 + x.s4*y.s2 + x.s5*y.s3,
    r3 := x.r0*y.r3 + x.r1*y.r2 + x.r2*y.r1 + x.r3*y.r0 + x.r4*y.r5 + x.r5*y.r4
        + x.s0*y.s3 + x.s1*y.s4 + x.s2*y.s5 + x.s3*y.s0 + x.s4*y.s1 + x.s5*y.s2,
    r4 := x.r0*y.r4 + x.r1*y.r3 + x.r2*y.r2 + x.r3*y.r1 + x.r4*y.r0 + x.r5*y.r5
        + x.s0*y.s2 + x.s1*y.s3 + x.s2*y.s4 + x.s3*y.s5 + x.s4*y.s0 + x.s5*y.s1,
    r5 := x.r0*y.r5 + x.r1*y.r4 + x.r2*y.r3 + x.r3*y.r2 + x.r4*y.r1 + x.r5*y.r0
        + x.s0*y.s1 + x.s1*y.s2 + x.s2*y.s3 + x.s3*y.s4 + x.s4*y.s5 + x.s5*y.s0,
    s0 := x.r0*y.s0 + x.r1*y.s5 + x.r2*y.s4 + x.r3*y.s3 + x.r4*y.s2 + x.r5*y.s1
        + x.s0*y.r0 + x.s1*y.r1 + x.s2*y.r2 + x.s3*y.r3 + x.s4*y.r4 + x.s5*y.r5,
    s1 := x.r0*y.s1 + x.r1*y.s0 + x.r2*y.s5 + x.r3*y.s4 + x.r4*y.s3 + x.r5*y.s2
        + x.s0*y.r5 + x.s1*y.r0 + x.s2*y.r1 + x.s3*y.r2 + x.s4*y.r3 + x.s5*y.r4,
    s2 := x.r0*y.s2 + x.r1*y.s1 + x.r2*y.s0 + x.r3*y.s5 + x.r4*y.s4 + x.r5*y.s3
        + x.s0*y.r4 + x.s1*y.r5 + x.s2*y.r0 + x.s3*y.r1 + x.s4*y.r2 + x.s5*y.r3,
    s3 := x.r0*y.s3 + x.r1*y.s2 + x.r2*y.s1 + x.r3*y.s0 + x.r4*y.s5 + x.r5*y.s4
        + x.s0*y.r3 + x.s1*y.r4 + x.s2*y.r5 + x.s3*y.r0 + x.s4*y.r1 + x.s5*y.r2,
    s4 := x.r0*y.s4 + x.r1*y.s3 + x.r2*y.s2 + x.r3*y.s1 + x.r4*y.s0 + x.r5*y.s5
        + x.s0*y.r2 + x.s1*y.r3 + x.s2*y.r4 + x.s3*y.r5 + x.s4*y.r0 + x.s5*y.r1,
    s5 := x.r0*y.s5 + x.r1*y.s4 + x.r2*y.s3 + x.r3*y.s2 + x.r4*y.s1 + x.r5*y.s0
        + x.s0*y.r1 + x.s1*y.r2 + x.s2*y.r3 + x.s3*y.r4 + x.s4*y.r5 + x.s5*y.r0 }

def pA1  : ZD6 := ⟨ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1⟩
def pA2  : ZD6 := ⟨ 1,  1,  1,  1,  1,  1, -1, -1, -1, -1, -1, -1⟩
def pB1  : ZD6 := ⟨ 1, -1,  1, -1,  1, -1,  1, -1,  1, -1,  1, -1⟩
def pB2  : ZD6 := ⟨ 1, -1,  1, -1,  1, -1, -1,  1, -1,  1, -1,  1⟩
def pE1p : ZD6 := zd6Mul ⟨2,  1, -1, -2, -1,  1, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0,  1, 0, 0, 0, 0, 0⟩
def pE1m : ZD6 := zd6Mul ⟨2,  1, -1, -2, -1,  1, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0⟩
def pE2p : ZD6 := zd6Mul ⟨2, -1, -1,  2, -1, -1, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0,  1, 0, 0, 0, 0, 0⟩
def pE2m : ZD6 := zd6Mul ⟨2, -1, -1,  2, -1, -1, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0⟩

def allEightProjectors : List ZD6 := [pA1, pA2, pB1, pB2, pE1p, pE1m, pE2p, pE2m]

def Statement : Prop :=
  (let r2 := zd6Mul zd6R zd6R
   let r3 := zd6Mul r2 zd6R
   let r5 := zd6Mul (zd6Mul r3 zd6R) zd6R
   let r6 := zd6Mul r5 zd6R
   r6 = zd6One ∧ zd6Mul zd6S zd6S = zd6One ∧ zd6Mul (zd6Mul zd6S zd6R) zd6S = r5) ∧
  (allEightProjectors.foldl zd6Add zd6Zero = zd6Scale 12 zd6One) ∧
  (allEightProjectors.all (fun p => zd6Mul p p == zd6Scale 12 p) = true) ∧
  (let idx := [0, 1, 2, 3, 4, 5, 6, 7]
   idx.all (fun i =>
     idx.all (fun j =>
       if i == j then true
       else match allEightProjectors[i]?, allEightProjectors[j]? with
            | some pi, some pj => zd6Mul pi pj == zd6Zero
            | _, _ => false)) = true) ∧
  (∀ (qW qK_pos qK_neg gW gK α : Int),
    0 ≤ qW → 0 ≤ qK_pos → 0 ≤ gW → 0 ≤ α → qK_neg ≤ α * gK →
    let hVal := qW + (qK_pos - qK_neg)
    let g1Val := gW + gK
    qW + qK_pos ≤ hVal + α * g1Val ∧
    0 ≤ hVal + α * g1Val ∧
    (qK_neg < α * gK → 0 < hVal + α * g1Val))

end DihedralD6GroupRingOrthogonalProjectors
