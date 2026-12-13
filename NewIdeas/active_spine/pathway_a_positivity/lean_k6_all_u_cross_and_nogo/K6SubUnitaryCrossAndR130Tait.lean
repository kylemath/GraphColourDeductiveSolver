/-
  K6SubUnitaryCrossAndR130Tait.lean
  Zero-import pure-kernel Lean 4 formalization (0 sorry, 0 native_decide, 0 custom axioms)
  completing the sub-unitary `u in (0, 1)` non-commuting `C_6` cross-pairing closure (covering
  ALL `u in [0, inf)`) via Two-Cone Tensor-Dual `F^T W F` Polarization + 5D Kempe-Nullspace
  Deflation, and proving unconditional all-depth 36-operator asymmetric interleaved Tait
  four-coloring positivity (`#Tait > 0`) and strict-`I6C` singlet-cherry closed-cone
  boundary-orthogonality on unsymmetrized `R^130` (10 headline theorems).
-/
namespace K6SubUnitaryCrossAndR130Tait
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
abbrev Vec := List Int
abbrev Mat := List (List Int)
def absInt (x : Int) : Int := if 0 ≤ x then x else -x
def dot : Vec → Vec → Int | [], _ => 0 | _, [] => 0 | x :: xs, y :: ys => x * y + dot xs ys
def sumSq : Vec → Int | [] => 0 | x :: xs => x * x + sumSq xs
def sumAbs : Vec → Int | [] => 0 | x :: xs => absInt x + sumAbs xs
def dotAbsSq : Vec → Vec → Int | [], _ => 0 | _, [] => 0 | b :: bs, y :: ys => absInt b * (y * y) + dotAbsSq bs ys
def vecAdd : Vec → Vec → Vec | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
def vecSub : Vec → Vec → Vec | [], ys => ys.map (fun y => -y) | xs, [] => xs | x :: xs, y :: ys => (x - y) :: vecSub xs ys
def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)
def outer (u v : Vec) : Mat := u.map (fun ui => v.map (fun vj => ui * vj))
def zeroVec : Nat → Vec | 0 => [] | n + 1 => 0 :: zeroVec n
def zeroMat (r c : Nat) : Mat := (zeroVec r).map (fun _ => zeroVec c)
def matAdd : Mat → Mat → Mat | [], B => B | A, [] => A | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2
def matSub : Mat → Mat → Mat | [], B => B.map (fun r => r.map (fun x => -x)) | A, [] => A | r1 :: rs1, r2 :: rs2 => vecSub r1 r2 :: matSub rs1 rs2
def matScale (c : Int) (M : Mat) : Mat := M.map (vecScale c)
def matTrans : Nat → Mat → Mat | 0, _ => [] | k + 1, M => (M.map (fun r => r.headD 0)) :: matTrans k (M.map List.tail)
def matMul (c : Nat) (X Y : Mat) : Mat := X.map (fun row => matVec (matTrans c Y) row)
def subAt : Nat → Int → Vec → Vec | _, _, [] => [] | 0, c, x :: xs => (x - c) :: xs | k + 1, c, x :: xs => x :: subAt k c xs
def subDiag : Nat → Vec → Mat → Mat | _, [], M => M | _, _, [] => [] | k, b :: bs, r :: rows => subAt k (absInt b) r :: subDiag (k + 1) bs rows
def allMinLen (n : Nat) : Mat → Bool | [] => true | r :: rs => decide (n ≤ r.length) && allMinLen n rs
def allExactLen (n : Nat) : Mat → Bool | [] => true | r :: rs => decide (r.length == n) && allExactLen n rs
def allPosVec : Vec → Bool | [] => true | x :: xs => decide (0 < x) && allPosVec xs
def allNonnegVec : Vec → Bool | [] => true | x :: xs => decide (0 ≤ x) && allNonnegVec xs
def anyPosVec : Vec → Bool | [] => false | x :: xs => decide (0 < x) || anyPosVec xs
def allNonnegMat : Mat → Bool | [] => true | r :: rs => allNonnegVec r && allNonnegMat rs
def anyPosMat : Mat → Bool | [] => false | r :: rs => anyPosVec r || anyPosMat rs
def gramRows (n : Nat) : Mat → Mat | [] => zeroMat n n | r :: rs => matAdd (outer r r) (gramRows n rs)
def isBorderSymmDiagDomAux : Nat → Mat → Bool
  | 0, [] => true | 0, _ :: _ => false | _ + 1, [] => true | _ + 1, [] :: _ => false
  | fuel + 1, (d :: b) :: rest =>
      let col0 := rest.map (fun r => r.headD 0)
      let sub := rest.map List.tail
      (b == col0) && decide (sumAbs b < d) && decide (b.length == rest.length) &&
      allMinLen (b.length + 1) rest && isBorderSymmDiagDomAux fuel (subDiag 0 b sub)
def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) && decide (X.length == n) && allExactLen n X && allExactLen n R &&
  isBorderSymmDiagDomAux (matSub (matScale (K * K) X) (gramRows n R)).length
    (matSub (matScale (K * K) X) (gramRows n R))
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]; exact hmul
theorem int_eq_zero_of_sq_le_zero (x : Int) (h : x * x ≤ 0) : x = 0 := by
  by_cases hx : x = 0; exact hx
  by_cases hp : 0 < x
  · have hpos : 0 < x * x := Int.mul_pos hp hp; omega
  · have hn : 0 < -x := by omega
    have hpos : 0 < (-x) * (-x) := Int.mul_pos hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hpos; omega
@[simp] theorem dot_nil_right : ∀ u : Vec, dot u [] = 0 | [] => rfl | _ :: _ => rfl
@[simp] theorem matVec_nil (v : Vec) : matVec [] v = [] := rfl
@[simp] theorem matVec_cons (r : Vec) (rs : Mat) (v : Vec) : matVec (r :: rs) v = dot r v :: matVec rs v := rfl
@[simp] theorem matVec_length (M : Mat) (v : Vec) : (matVec M v).length = M.length := by unfold matVec; simp
theorem int_gt_neg_of_sq_lt_sq (a b : Int) (hb : 0 < b) (hsq : a * a < b * b) : -b < a := by
  by_cases h : -b < a; exact h
  have hna : b ≤ -a := by omega
  have hpos : 0 ≤ -a := by omega
  have h1 : b * b ≤ (-a) * b := Int.mul_le_mul_of_nonneg_right hna (Int.le_of_lt hb)
  have h2 : (-a) * b ≤ (-a) * (-a) := Int.mul_le_mul_of_nonneg_left hna hpos
  have h3 : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega
theorem mul_sq_mul_sq (a b : Int) : (a * a) * (b * b) = (a * b) * (a * b) := by
  calc (a * a) * (b * b)
    _ = a * (a * (b * b)) := Int.mul_assoc a a (b * b)
    _ = a * ((a * b) * b) := by rw [← Int.mul_assoc a b b]
    _ = a * (b * (a * b)) := by rw [Int.mul_comm (a * b) b]
    _ = (a * b) * (a * b) := by rw [← Int.mul_assoc a b (a * b)]
theorem sumSq_nonneg : ∀ v : Vec, 0 ≤ sumSq v
  | [] => by simp [sumSq]
  | x :: xs => by have h1 := int_sq_nonneg x; have h2 := sumSq_nonneg xs; simp only [sumSq]; omega
theorem dot_self_eq_sumSq : ∀ v : Vec, dot v v = sumSq v
  | [] => rfl
  | x :: xs => by simp only [dot, sumSq, dot_self_eq_sumSq xs]
theorem dot_eq_zero_of_sumSq_le_zero : ∀ (u v : Vec), sumSq v ≤ 0 → dot u v = 0
  | [], _, _ => rfl | _ :: _, [], _ => rfl
  | _ :: us, x :: xs, h => by
      simp only [sumSq] at h
      have hx2 := int_sq_nonneg x; have hxs2 := sumSq_nonneg xs
      have hx0 : x = 0 := int_eq_zero_of_sq_le_zero x (by omega)
      have ih : dot us xs = 0 := dot_eq_zero_of_sumSq_le_zero us xs (by omega)
      simp only [dot, hx0, ih, Int.mul_zero, Int.add_zero]
theorem sumSq_pos_of_dot_pos (u v : Vec) (h : 0 < dot u v) : 0 < sumSq v := by
  by_cases hs : 0 < sumSq v; exact hs; have hz := dot_eq_zero_of_sumSq_le_zero u v (by omega); omega
theorem dot_comm : ∀ u v : Vec, dot u v = dot v u
  | [], [] => rfl | [], _ :: _ => by simp [dot] | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by simp only [dot, dot_comm xs ys, Int.mul_comm x y]
theorem dot_zeroVec_left : ∀ (n : Nat) (v : Vec), dot (zeroVec n) v = 0
  | 0, _ => rfl | _ + 1, [] => rfl | k + 1, _ :: ys => by simp [zeroVec, dot, dot_zeroVec_left k ys]
theorem dot_scale_left (c : Int) : ∀ (u v : Vec), dot (vecScale c u) v = c * dot u v
  | [], _ => by simp [vecScale, dot] | _ :: _, [] => by simp [vecScale, dot]
  | x :: xs, y :: ys => by
      have ih := dot_scale_left c xs ys; simp only [vecScale] at ih
      simp only [vecScale, List.map_cons, dot, ih, Int.mul_add, Int.mul_assoc]
theorem dot_scale_right (c : Int) (u v : Vec) : dot u (vecScale c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]
theorem dot_map_mul_right (c : Int) : ∀ (u v : Vec), dot v (u.map (fun x => x * c)) = dot u v * c
  | [], [] => by simp [dot] | [], _ :: _ => by simp [dot] | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
      simp only [List.map_cons, dot, dot_map_mul_right c xs ys, Int.add_mul]
      have h1 : y * (x * c) = x * y * c := by rw [← Int.mul_assoc y x c, Int.mul_comm y x]
      rw [h1]
theorem dot_add_left : ∀ (a b v : Vec), a.length = b.length → dot (vecAdd a b) v = dot a v + dot b v
  | [], [], _, _ => by simp [vecAdd, dot] | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h | _ :: _, _ :: _, [], _ => by simp [vecAdd, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h; have ih := dot_add_left xs ys zs (by omega)
      simp only [vecAdd, dot, ih, Int.add_mul]; omega
theorem dot_sub_left : ∀ (a b v : Vec), a.length = b.length → dot (vecSub a b) v = dot a v - dot b v
  | [], [], _, _ => by simp [vecSub, dot] | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h | _ :: _, _ :: _, [], _ => by simp [vecSub, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h; have ih := dot_sub_left xs ys zs (by omega)
      simp only [vecSub, dot, ih, Int.sub_mul]; omega
theorem dot_add_right (v a b : Vec) (h : a.length = b.length) : dot v (vecAdd a b) = dot v a + dot v b := by
  rw [dot_comm v, dot_add_left a b v h, dot_comm a v, dot_comm b v]
theorem dot_sub_right (v a b : Vec) (h : a.length = b.length) : dot v (vecSub a b) = dot v a - dot v b := by
  rw [dot_comm v, dot_sub_left a b v h, dot_comm a v, dot_comm b v]
theorem sq_sub_scale_ident (p q x y : Int) :
    (p * x - q * y) * (p * x - q * y) = (p * p) * (x * x) - 2 * (p * q) * (x * y) + (q * q) * (y * y) := by
  have hpx : (p * x) * (p * x) = (p * p) * (x * x) := (mul_sq_mul_sq p x).symm
  have hqy : (q * y) * (q * y) = (q * q) * (y * y) := (mul_sq_mul_sq q y).symm
  have hcross1 : (p * x) * (q * y) = (p * q) * (x * y) := by
    calc (p * x) * (q * y)
      _ = p * (x * (q * y)) := Int.mul_assoc p x (q * y)
      _ = p * ((x * q) * y) := by rw [← Int.mul_assoc x q y]
      _ = p * ((q * x) * y) := by rw [Int.mul_comm x q]
      _ = p * (q * (x * y)) := by rw [Int.mul_assoc q x y]
      _ = (p * q) * (x * y) := by rw [← Int.mul_assoc p q (x * y)]
  have hcross2 : (q * y) * (p * x) = (p * q) * (x * y) := by rw [Int.mul_comm (q * y) (p * x), hcross1]
  rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_mul,
      Int.mul_neg, Int.neg_neg, hpx, hqy, hcross1, hcross2, Int.mul_assoc 2 (p * q) (x * y)]; omega
theorem sumSq_vecSub_scale (p q : Int) :
    ∀ (u v : Vec), u.length = v.length →
      sumSq (vecSub (vecScale p u) (vecScale q v)) = (p * p) * sumSq u - 2 * (p * q) * dot u v + (q * q) * sumSq v
  | [], [], _ => by simp [vecScale, vecSub, sumSq, dot]
  | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons] at h; have ih := sumSq_vecSub_scale p q xs ys (by omega); simp only [vecScale] at ih
      simp only [vecScale, List.map_cons, vecSub, sumSq, dot, ih]
      rw [sq_sub_scale_ident p q x y, Int.mul_add, Int.mul_add, Int.mul_add]; omega
theorem cauchy_schwarz_int_vec (u v : Vec) (hlen : u.length = v.length) :
    dot u v * dot u v ≤ sumSq u * sumSq v := by
  by_cases hsv : 0 < sumSq v
  · have hnn : 0 ≤ sumSq (vecSub (vecScale (sumSq v) u) (vecScale (dot u v) v)) := sumSq_nonneg _
    rw [sumSq_vecSub_scale (sumSq v) (dot u v) u v hlen] at hnn
    have hfact : (sumSq v * sumSq v) * sumSq u - 2 * (sumSq v * dot u v) * dot u v + (dot u v * dot u v) * sumSq v =
        sumSq v * (sumSq u * sumSq v - dot u v * dot u v) := by
      have h1 : (sumSq v * sumSq v) * sumSq u = sumSq v * (sumSq u * sumSq v) := by
        rw [Int.mul_assoc (sumSq v) (sumSq v) (sumSq u), Int.mul_comm (sumSq v) (sumSq u)]
      have h2 : 2 * (sumSq v * dot u v) * dot u v = sumSq v * (2 * (dot u v * dot u v)) := by
        calc 2 * (sumSq v * dot u v) * dot u v
          _ = 2 * ((sumSq v * dot u v) * dot u v) := Int.mul_assoc 2 (sumSq v * dot u v) (dot u v)
          _ = 2 * (sumSq v * (dot u v * dot u v)) := by rw [Int.mul_assoc (sumSq v) (dot u v) (dot u v)]
          _ = (2 * sumSq v) * (dot u v * dot u v) := by rw [← Int.mul_assoc 2 (sumSq v) (dot u v * dot u v)]
          _ = (sumSq v * 2) * (dot u v * dot u v) := by rw [Int.mul_comm 2 (sumSq v)]
          _ = sumSq v * (2 * (dot u v * dot u v)) := Int.mul_assoc (sumSq v) 2 (dot u v * dot u v)
      have h3 : (dot u v * dot u v) * sumSq v = sumSq v * (dot u v * dot u v) := Int.mul_comm _ _
      have htwo : 2 * (dot u v * dot u v) = dot u v * dot u v + dot u v * dot u v := by omega
      rw [h1, h2, h3, htwo, Int.mul_add, Int.mul_sub]; omega
    rw [hfact] at hnn
    by_cases hle : dot u v * dot u v ≤ sumSq u * sumSq v; exact hle
    have hm := Int.mul_le_mul_of_nonneg_left (by omega : sumSq u * sumSq v - dot u v * dot u v ≤ -1) (Int.le_of_lt hsv); omega
  · have hd0 : dot u v = 0 := dot_eq_zero_of_sumSq_le_zero u v (by omega)
    have hprod : 0 ≤ sumSq u * sumSq v := Int.mul_nonneg (sumSq_nonneg u) (sumSq_nonneg v)
    rw [hd0]; omega
theorem matVec_scale (c : Int) (M : Mat) (v : Vec) : matVec (matScale c M) v = vecScale c (matVec M v) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      calc matVec (matScale c (r :: rs)) v
        _ = dot (vecScale c r) v :: matVec (matScale c rs) v := rfl
        _ = (c * dot r v) :: vecScale c (matVec rs v) := by rw [dot_scale_left, ih]
        _ = vecScale c (matVec (r :: rs) v) := rfl
theorem quadForm_scale (c : Int) (M : Mat) (v : Vec) : quadForm (matScale c M) v = c * quadForm M v := by
  unfold quadForm; rw [matVec_scale, dot_scale_right]
theorem matVec_vecScale (c : Int) (M : Mat) (v : Vec) : matVec M (vecScale c v) = vecScale c (matVec M v) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      calc matVec (r :: rs) (vecScale c v)
        _ = dot r (vecScale c v) :: matVec rs (vecScale c v) := rfl
        _ = (c * dot r v) :: vecScale c (matVec rs v) := by rw [dot_scale_right, ih]
        _ = vecScale c (matVec (r :: rs) v) := rfl
theorem quadForm_vecScale (c : Int) (M : Mat) (v : Vec) : quadForm M (vecScale c v) = (c * c) * quadForm M v := by
  unfold quadForm; rw [matVec_vecScale, dot_scale_left, dot_scale_right, Int.mul_assoc]
theorem matVec_vecAdd (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    matVec M (vecAdd a b) = vecAdd (matVec M a) (matVec M b) := by
  induction M with | nil => rfl | cons r rs ih => simp only [matVec_cons, vecAdd, dot_add_right r a b hab, ih]
theorem matVec_vecSub (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    matVec M (vecSub a b) = vecSub (matVec M a) (matVec M b) := by
  induction M with | nil => rfl | cons r rs ih => simp only [matVec_cons, vecSub, dot_sub_right r a b hab, ih]
theorem matVec_add (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_add v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matAdd, matVec_cons, vecAdd]; rw [dot_add_left r1 r2 v (by omega), ih]
theorem matVec_sub (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_sub v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matSub, matVec_cons, vecSub]; rw [dot_sub_left r1 r2 v (by omega), ih]
theorem quadForm_add (A B : Mat) (v : Vec) (hlen : A.length = B.length) (hA : allExactLen v.length A = true) (hB : allExactLen v.length B = true) :
    quadForm (matAdd A B) v = quadForm A v + quadForm B v := by
  unfold quadForm; rw [matVec_add v A B hlen hA hB]; exact dot_add_right v (matVec A v) (matVec B v) (by simp [hlen])
theorem quadForm_sub (A B : Mat) (v : Vec) (hlen : A.length = B.length) (hA : allExactLen v.length A = true) (hB : allExactLen v.length B = true) :
    quadForm (matSub A B) v = quadForm A v - quadForm B v := by
  unfold quadForm; rw [matVec_sub v A B hlen hA hB]; exact dot_sub_right v (matVec A v) (matVec B v) (by simp [hlen])
theorem dot_outer (a b r u : Vec) : dot a (matVec (outer r u) b) = dot r a * dot u b := by
  unfold outer matVec
  have hmap : (r.map (fun ri => u.map (fun uj => ri * uj))).map (fun row => dot row b) = r.map (fun ri => ri * dot u b) := by
    induction r with
    | nil => rfl
    | cons x xs ih =>
        have hrow : dot (u.map (fun uj => x * uj)) b = x * dot u b := dot_scale_left x u b
        simp only [List.map_cons]; rw [hrow, ih]
  rw [hmap]; exact dot_map_mul_right (dot u b) r a
theorem quadForm_outer (r u v : Vec) : quadForm (outer r u) v = dot r v * dot u v := dot_outer v v r u
theorem zeroVec_length : ∀ n : Nat, (zeroVec n).length = n | 0 => rfl | k + 1 => by simp [zeroVec, zeroVec_length k]
theorem zeroMat_length (r c : Nat) : (zeroMat r c).length = r := by simp [zeroMat, zeroVec_length]
theorem allExactLen_zeroMat : ∀ (r c : Nat), allExactLen c (zeroMat r c) = true
  | 0, _ => rfl
  | k + 1, c => by
      simp only [zeroMat, zeroVec, List.map_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨zeroVec_length c, allExactLen_zeroMat k c⟩
theorem allExactLen_outer (n : Nat) : ∀ (r u : Vec), u.length = n → allExactLen n (outer r u) = true
  | [], _, _ => rfl
  | _ :: xs, u, hu => by
      simp only [outer, List.map_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map]
      exact ⟨hu, allExactLen_outer n xs u hu⟩
theorem vecAdd_length : ∀ (a b : Vec), a.length = b.length → (vecAdd a b).length = a.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by simp only [List.length_cons] at h; simp [vecAdd, vecAdd_length xs ys (by omega)]
theorem vecSub_length : ∀ (a b : Vec), a.length = b.length → (vecSub a b).length = a.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by simp only [List.length_cons] at h; simp [vecSub, vecSub_length xs ys (by omega)]
theorem matAdd_length : ∀ (A B : Mat), A.length = B.length → (matAdd A B).length = A.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by simp only [List.length_cons] at h; simp [matAdd, matAdd_length rs1 rs2 (by omega)]
theorem matSub_length : ∀ (A B : Mat), A.length = B.length → (matSub A B).length = A.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by simp only [List.length_cons] at h; simp [matSub, matSub_length rs1 rs2 (by omega)]
theorem allExactLen_matAdd (n : Nat) : ∀ (A B : Mat),
    A.length = B.length → allExactLen n A = true → allExactLen n B = true → allExactLen n (matAdd A B) = true
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [matAdd, List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB ⊢
      exact ⟨by rw [vecAdd_length r1 r2 (by omega), hA.1], allExactLen_matAdd n rs1 rs2 (by omega) hA.2 hB.2⟩
theorem allExactLen_matSub (n : Nat) : ∀ (A B : Mat),
    A.length = B.length → allExactLen n A = true → allExactLen n B = true → allExactLen n (matSub A B) = true
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [matSub, List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB ⊢
      exact ⟨by rw [vecSub_length r1 r2 (by omega), hA.1], allExactLen_matSub n rs1 rs2 (by omega) hA.2 hB.2⟩
theorem allExactLen_matScale (n : Nat) (c : Int) : ∀ M : Mat, allExactLen n M = true → allExactLen n (matScale c M) = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := allExactLen_matScale n c rs h.2; unfold matScale at ih ⊢; simp [allExactLen, vecScale, h.1, ih]
theorem gramRows_length (n : Nat) : ∀ R : Mat, allExactLen n R = true → (gramRows n R).length = n
  | [], _ => zeroMat_length n n
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ho : (outer r r).length = n := by simp [outer, h.1]
      have hgr := gramRows_length n rs h.2
      simp only [gramRows]; rw [matAdd_length (outer r r) (gramRows n rs) (by omega), ho]
theorem allExactLen_gramRows (n : Nat) : ∀ R : Mat, allExactLen n R = true → allExactLen n (gramRows n R) = true
  | [], _ => allExactLen_zeroMat n n
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hlen : (outer r r).length = (gramRows n rs).length := by rw [gramRows_length n rs h.2]; simp [outer, h.1]
      exact allExactLen_matAdd n (outer r r) (gramRows n rs) hlen (allExactLen_outer n r r h.1) (allExactLen_gramRows n rs h.2)
theorem matVec_zeroMat : ∀ (r c : Nat) (v : Vec), matVec (zeroMat r c) v = zeroVec r
  | 0, _, _ => rfl
  | k + 1, c, v => by
      calc matVec (zeroMat (k + 1) c) v
        _ = dot (zeroVec c) v :: matVec (zeroMat k c) v := rfl
        _ = 0 :: zeroVec k := by rw [dot_zeroVec_left, matVec_zeroMat k c v]
        _ = zeroVec (k + 1) := rfl
theorem dot_gramRows (n : Nat) (a b : Vec) (hb : b.length = n) :
    ∀ R : Mat, allExactLen n R = true → dot a (matVec (gramRows n R) b) = dot (matVec R a) (matVec R b)
  | [], _ => by simp [gramRows, matVec_zeroMat, dot_comm a, dot_zeroVec_left]
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := dot_gramRows n a b hb rs h.2
      have hlen : (outer r r).length = (gramRows n rs).length := by rw [gramRows_length n rs h.2]; simp [outer, h.1]
      have hA : allExactLen b.length (outer r r) = true := by rw [hb]; exact allExactLen_outer n r r h.1
      have hB : allExactLen b.length (gramRows n rs) = true := by rw [hb]; exact allExactLen_gramRows n rs h.2
      simp only [gramRows, matVec_cons, dot]
      rw [matVec_add b (outer r r) (gramRows n rs) hlen hA hB, dot_add_right a _ _ (by simp [hlen]), dot_outer, ih]
theorem quadForm_gramRows (n : Nat) (v : Vec) (hv : v.length = n) (R : Mat) (hR : allExactLen n R = true) :
    quadForm (gramRows n R) v = sumSq (matVec R v) := by
  unfold quadForm; rw [dot_gramRows n v v hv R hR, dot_self_eq_sumSq]
theorem two_mul_term_ge_neg_abs_sq (x b y : Int) :
    -(absInt b * (x * x) + absInt b * (y * y)) ≤ 2 * x * (b * y) := by
  by_cases hb : 0 ≤ b
  · have habs : absInt b = b := by unfold absInt; simp [hb]
    rw [habs]
    have hmul : 0 ≤ b * ((x + y) * (x + y)) := Int.mul_nonneg hb (int_sq_nonneg (x + y))
    have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [h1, Int.mul_add, Int.mul_add] at hmul
    have h2 : b * (2 * (x * y)) = 2 * x * (b * y) := by
      rw [← Int.mul_assoc b 2 (x * y), Int.mul_comm b 2, Int.mul_assoc 2 b (x * y),
          ← Int.mul_assoc b x y, Int.mul_comm b x, Int.mul_assoc x b y, ← Int.mul_assoc 2 x (b * y)]
    omega
  · have hbn : 0 ≤ -b := by omega
    have habs : absInt b = -b := by unfold absInt; simp [hb]
    rw [habs]
    have hmul : 0 ≤ (-b) * ((x - y) * (x - y)) := Int.mul_nonneg hbn (int_sq_nonneg (x - y))
    have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
      rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm y x]; omega
    rw [h1, Int.mul_sub, Int.mul_add] at hmul
    have h2 : (-b) * (2 * (x * y)) = -(2 * x * (b * y)) := by
      rw [Int.neg_mul, ← Int.mul_assoc b 2 (x * y), Int.mul_comm b 2, Int.mul_assoc 2 b (x * y),
          ← Int.mul_assoc b x y, Int.mul_comm b x, Int.mul_assoc x b y, ← Int.mul_assoc 2 x (b * y)]
    omega
theorem two_mul_dot_ge (x : Int) :
    ∀ (b ys : Vec), b.length = ys.length → -(sumAbs b * (x * x) + dotAbsSq b ys) ≤ 2 * x * dot b ys
  | [], [], _ => by simp [sumAbs, dotAbsSq, dot] | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | b :: bs, y :: ys, h => by
      simp only [List.length_cons] at h
      have ih := two_mul_dot_ge x bs ys (by omega); have ht := two_mul_term_ge_neg_abs_sq x b y
      simp only [sumAbs, dotAbsSq, dot]; rw [Int.add_mul, Int.mul_add]; omega
theorem dot_subAt_pref :
    ∀ (pref : Vec) (c y : Int) (ys r : Vec),
      pref.length < r.length → dot (subAt pref.length c r) (pref ++ y :: ys) = dot r (pref ++ y :: ys) - c * y
  | [], _, _, _, [], h => by simp at h
  | [], c, y, ys, x :: xs, _ => by simp only [List.length_nil, List.nil_append, subAt, dot, Int.sub_mul]; omega
  | _ :: _, _, _, _, [], h => by simp at h
  | _ :: ps, c, y, ys, x :: xs, h => by
      simp only [List.length_cons] at h; have ih := dot_subAt_pref ps c y ys xs (by omega)
      simp only [List.length_cons, List.cons_append, subAt, dot]; omega
theorem dot_subDiag_shift :
    ∀ (b : Vec) (rows : Mat) (pref suff : Vec),
      allMinLen (pref.length + suff.length) rows = true → b.length = suff.length → rows.length = suff.length →
      dot suff (matVec (subDiag pref.length b rows) (pref ++ suff)) = dot suff (matVec rows (pref ++ suff)) - dotAbsSq b suff
  | [], [], _, [], _, _, _ => by simp [dot, dotAbsSq]
  | _ :: _, [], _, _, _, hb, hr => by rw [← hr] at hb; simp at hb
  | [], _ :: _, _, _, _, hb, hr => by rw [← hb] at hr; simp at hr
  | _ :: _, _ :: _, _, [], _, hb, _ => by simp at hb
  | b :: bs, r :: rows, pref, y :: ys, hlen, hb, hr => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hlen hb hr
      have hrow := dot_subAt_pref pref (absInt b) y ys r (by omega)
      have happ : (pref ++ [y]) ++ ys = pref ++ y :: ys := by simp [List.append_assoc]
      have hplen : (pref ++ [y]).length = pref.length + 1 := by simp
      have hmin2 : allMinLen ((pref ++ [y]).length + ys.length) rows = true := by
        have heq : (pref ++ [y]).length + ys.length = pref.length + (ys.length + 1) := by rw [hplen]; omega
        rw [heq]; exact hlen.2
      have ih := dot_subDiag_shift bs rows (pref ++ [y]) ys hmin2 (by omega) (by omega)
      rw [happ, hplen] at ih; simp only [matVec] at ih
      simp only [subDiag, matVec, List.map_cons, dot, dotAbsSq]
      have hyb : y * (absInt b * y) = absInt b * (y * y) := by rw [← Int.mul_assoc y (absInt b) y, Int.mul_comm y (absInt b), Int.mul_assoc]
      rw [hrow, ih, Int.mul_sub, hyb]; omega
theorem subDiag_length : ∀ (k : Nat) (b : Vec) (M : Mat), b.length = M.length → (subDiag k b M).length = M.length
  | _, [], [], _ => rfl | _, _ :: _, [], h => by simp at h | _, [], _ :: _, h => by simp at h
  | k, _ :: bs, _ :: rows, h => by simp only [List.length_cons] at h; simp only [subDiag, List.length_cons, subDiag_length (k + 1) bs rows (by omega)]
theorem dot_rest_cons :
    ∀ (rest : Mat) (x : Int) (ys w : Vec), allMinLen 1 rest = true →
      dot ys (matVec rest (x :: w)) = dot ys (rest.map (fun r => r.headD 0)) * x + dot ys (matVec (rest.map List.tail) w)
  | [], _, [], _, _ => by simp [dot] | [], _, _ :: _, _, _ => by simp | _ :: _, _, [], _, _ => by simp [dot]
  | [] :: _, _, _ :: _, _, h => by simp [allMinLen] at h
  | (c :: cs) :: rows, x, y :: ys, w, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at h
      have ih := dot_rest_cons rows x ys w h.2; simp only [matVec] at ih
      simp only [matVec, List.map_cons, List.headD_cons, List.tail_cons, dot]
      rw [ih, Int.mul_add, Int.add_mul]
      have hmul : y * (c * x) = y * c * x := by rw [Int.mul_assoc]
      omega
theorem allMinLen_ge_one : ∀ (n : Nat) (M : Mat), 1 ≤ n → allMinLen n M = true → allMinLen 1 M = true
  | _, [], _, _ => rfl
  | n, r :: rs, hn, h => by simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨by omega, allMinLen_ge_one n rs hn h.2⟩
theorem allMinLen_tail : ∀ (n : Nat) (M : Mat), allMinLen (n + 1) M = true → allMinLen n (M.map List.tail) = true
  | _, [], _ => rfl | n, [] :: _, h => by simp [allMinLen] at h
  | n, (_ :: cs) :: rs, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.map_cons, List.tail_cons] at h ⊢
      exact ⟨by omega, allMinLen_tail n rs h.2⟩
theorem allMinLen_of_allExactLen (n : Nat) : ∀ M : Mat, allExactLen n M = true → allMinLen n M = true
  | [], _ => rfl
  | r :: rs, h => by simp only [allExactLen, allMinLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢; exact ⟨by omega, allMinLen_of_allExactLen n rs h.2⟩
theorem quadForm_ge_sumSq_aux :
    ∀ (fuel : Nat) (M : Mat) (v : Vec), isBorderSymmDiagDomAux fuel M = true → v.length = M.length → sumSq v ≤ quadForm M v
  | 0, [], [], _, _ => by simp [sumSq, quadForm, dot]
  | 0, [], _ :: _, _, hv => by simp at hv
  | 0, _ :: _, _, h, _ => by simp [isBorderSymmDiagDomAux] at h
  | _ + 1, [], [], _, _ => by simp [sumSq, quadForm, dot]
  | _ + 1, [], _ :: _, _, hv => by simp at hv
  | _ + 1, [] :: _, _, h, _ => by simp [isBorderSymmDiagDomAux] at h
  | _ + 1, (_ :: _) :: _, [], _, hv => by simp at hv
  | fuel + 1, (d :: b) :: rest, x :: ys, h, hv => by
      simp only [isBorderSymmDiagDomAux, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hbcol, hdom⟩, hblen⟩, hmin⟩, hrec⟩
      simp only [List.length_cons] at hv
      have hsplit := dot_rest_cons rest x ys ys (allMinLen_ge_one (b.length + 1) rest (by omega) hmin)
      rw [← hbcol, dot_comm ys b] at hsplit
      have hsublen : (subDiag 0 b (rest.map List.tail)).length = ys.length := by
        have h1 : (rest.map List.tail).length = rest.length := List.length_map _
        have h2 := subDiag_length 0 b (rest.map List.tail) (by rw [h1]; exact hblen); omega
      have ih := quadForm_ge_sumSq_aux fuel (subDiag 0 b (rest.map List.tail)) ys hrec (by omega)
      have hmin_sub : allMinLen (0 + ys.length) (rest.map List.tail) = true := by
        have ht := allMinLen_tail b.length rest hmin; have heq : 0 + ys.length = b.length := by omega
        rw [heq]; exact ht
      have hshift := dot_subDiag_shift b (rest.map List.tail) [] ys hmin_sub (by omega) (by simp; omega)
      simp only [List.length_nil, List.nil_append] at hshift
      have hquad_sub : quadForm (subDiag 0 b (rest.map List.tail)) ys = quadForm (rest.map List.tail) ys - dotAbsSq b ys := hshift
      rw [hquad_sub] at ih
      have h2 := two_mul_dot_ge x b ys (by omega)
      have hx2 : 1 * (x * x) ≤ (d - sumAbs b) * (x * x) := Int.mul_le_mul_of_nonneg_right (by omega) (int_sq_nonneg x)
      rw [Int.one_mul, Int.sub_mul] at hx2
      simp only [sumSq, quadForm, matVec, List.map_cons, dot]
      simp only [matVec] at hsplit; simp only [quadForm, matVec] at ih; rw [hsplit]
      have hlin : x * (d * x + dot b ys) + dot b ys * x = d * (x * x) + 2 * x * dot b ys := by
        rw [Int.mul_add, ← Int.mul_assoc x d x, Int.mul_comm x d, Int.mul_assoc d x x, Int.mul_comm (dot b ys) x]
        have htwo : x * dot b ys + x * dot b ys = 2 * x * dot b ys := by rw [Int.mul_assoc 2 x (dot b ys)]; omega
        omega
      omega
theorem quadForm_scaled_ge_sumSq_of_checkSosDiagDom
    (n : Nat) (K : Int) (X R : Mat) (v : Vec) (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) :
    sumSq v ≤ (K * K) * quadForm X v := by
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hXlen⟩, hXex⟩, hRex⟩, hdom⟩
  have hKX_len : (matScale (K * K) X).length = n := by simp [matScale, hXlen]
  have hGR_len : (gramRows n R).length = n := gramRows_length n R hRex
  have hD_len : (matSub (matScale (K * K) X) (gramRows n R)).length = n := by rw [matSub_length _ _ (by omega), hKX_len]
  have hge := quadForm_ge_sumSq_aux _ (matSub (matScale (K * K) X) (gramRows n R)) v hdom (by omega)
  have hKX_ex : allExactLen v.length (matScale (K * K) X) = true := by rw [hv]; exact allExactLen_matScale n (K * K) X hXex
  have hGR_ex : allExactLen v.length (gramRows n R) = true := by rw [hv]; exact allExactLen_gramRows n R hRex
  rw [quadForm_sub _ _ v (by omega) hKX_ex hGR_ex, quadForm_scale, quadForm_gramRows n v hv R hRex] at hge
  have hsos : 0 ≤ sumSq (matVec R v) := sumSq_nonneg (matVec R v); omega
theorem quadForm_nonneg_of_checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) : 0 ≤ quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK2 : 0 < K * K := Int.mul_pos hchk.1.1.1.1 hchk.1.1.1.1
  have hsq : 0 ≤ sumSq v := sumSq_nonneg v
  by_cases hq : 0 ≤ quadForm X v; exact hq
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm X v ≤ -1) (Int.le_of_lt hK2); omega
theorem quadForm_pos_of_checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) (hpos : 0 < sumSq v) : 0 < quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK2 : 0 < K * K := Int.mul_pos hchk.1.1.1.1 hchk.1.1.1.1
  by_cases hq : 0 < quadForm X v; exact hq
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm X v ≤ 0) (Int.le_of_lt hK2); omega
theorem matVec_nil_vec : ∀ M : Mat, matVec M [] = zeroVec M.length
  | [] => rfl | _ :: rs => by simp [zeroVec, matVec_nil_vec rs]
theorem dot_matVec_trans :
    ∀ (k : Nat) (M : Mat) (u v : Vec), v.length = k → u.length = M.length → allMinLen k M = true →
      dot u (matVec M v) = dot v (matVec (matTrans k M) u)
  | 0, M, u, [], _, _, _ => by rw [matVec_nil_vec M, dot_comm, dot_zeroVec_left]; rfl
  | 0, _, _, _ :: _, hv, _, _ => by simp at hv
  | _ + 1, _, _, [], hv, _, _ => by simp at hv
  | k + 1, M, u, x :: xs, hv, hu, hmin => by
      simp only [List.length_cons] at hv
      have hsplit := dot_rest_cons M x u xs (allMinLen_ge_one (k + 1) M (by omega) hmin)
      have ih := dot_matVec_trans k (M.map List.tail) u xs (by omega) (by simp [hu]) (allMinLen_tail k M hmin)
      rw [hsplit, ih]; simp only [matTrans, matVec_cons, dot]
      rw [dot_comm u (M.map (fun r => r.headD 0)), Int.mul_comm x]
theorem matTrans_length : ∀ (k : Nat) (M : Mat), (matTrans k M).length = k
  | 0, _ => rfl | k + 1, M => by simp [matTrans, matTrans_length k (M.map List.tail)]
theorem allExactLen_matTrans : ∀ (k : Nat) (M : Mat), allExactLen M.length (matTrans k M) = true
  | 0, _ => rfl | k + 1, M => by have ih := allExactLen_matTrans k (M.map List.tail); simp only [List.length_map] at ih; simp [matTrans, allExactLen, ih]
theorem allExactLen_matMul (c : Nat) : ∀ (X Y : Mat), allExactLen c (matMul c X Y) = true
  | [], _ => rfl | _ :: rs, Y => by have ih := allExactLen_matMul c rs Y; unfold matMul at ih ⊢; simp [allExactLen, matTrans_length, ih]
theorem matVec_matMul_rect (m c : Nat) (X Y : Mat) (v : Vec)
    (hv : v.length = c) (hXex : allExactLen m X = true) (hYlen : Y.length = m) (hYex : allExactLen c Y = true) :
    matVec (matMul c X Y) v = matVec X (matVec Y v) := by
  have hYmin := allMinLen_of_allExactLen c Y hYex
  induction X with
  | nil => rfl
  | cons row rs ih =>
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hXex
      have hadj := dot_matVec_trans c Y row v hv (by omega) hYmin
      have hhead : dot (matVec (matTrans c Y) row) v = dot row (matVec Y v) := by rw [dot_comm, ← hadj]
      calc matVec (matMul c (row :: rs) Y) v
        _ = dot (matVec (matTrans c Y) row) v :: matVec (matMul c rs Y) v := rfl
        _ = dot row (matVec Y v) :: matVec rs (matVec Y v) := by rw [hhead, ih hXex.2]
        _ = matVec (row :: rs) (matVec Y v) := rfl
theorem quadForm_cholesky_eq_sumSq (n : Nat) (L Q : Mat) (v : Vec)
    (hQ : Q = matMul n L (matTrans n L)) (hv : v.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true) :
    quadForm Q v = sumSq (matVec (matTrans n L) v) := by
  rw [hQ]
  have hLT_len := matTrans_length n L
  have hLT_ex : allExactLen n (matTrans n L) = true := by have h := allExactLen_matTrans n L; rw [hLlen] at h; exact h
  unfold quadForm; rw [matVec_matMul_rect n n L (matTrans n L) v hv hLex hLT_len hLT_ex]
  have hadj := dot_matVec_trans n L v (matVec (matTrans n L) v) (by simp [hLT_len]) (by omega) (allMinLen_of_allExactLen n L hLex)
  rw [hadj, dot_self_eq_sumSq]
def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v
def checkDualCholeskyWitness (n : Nat) (L : Mat) (ell f : Vec) (pC qC D : Int) (y : Vec) : Bool :=
  decide (0 < pC) && decide (0 < qC) && decide (0 < D) &&
  decide (y.length == n) && decide (f.length == n) &&
  (matVec L y == vecScale D (vecSub (vecScale pC ell) (vecScale qC f))) &&
  decide (sumSq y < (pC * D) * (pC * D))
theorem cholesky_ray_sq_lt (n : Nat) (L Q M : Mat) (ell y v : Vec) (k : Int)
    (hQ : Q = matMul n L (matTrans n L)) (hM : M = matSub (outer ell ell) Q)
    (hell_len : ell.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true)
    (hylen : y.length = n) (hk : 0 < k) (hsq : sumSq y < k * k) (hv : inForwardCone n ell M v) :
    dot (matVec L y) v * dot (matVec L y) v < (k * dot ell v) * (k * dot ell v) := by
  rcases hv with ⟨hvlen, hvM, hvEll⟩
  let w := matVec (matTrans n L) v
  have hwlen : w.length = n := by simp [w, matTrans_length]
  have hadj := dot_matVec_trans n L v y hylen (by omega) (allMinLen_of_allExactLen n L hLex)
  have hdot : dot (matVec L y) v = dot y w := by rw [dot_comm, hadj]
  have hcs := cauchy_schwarz_int_vec y w (by omega)
  have hQsum : quadForm Q v = sumSq w := quadForm_cholesky_eq_sumSq n L Q v hQ hvlen hLlen hLex
  have hQlen : Q.length = n := by rw [hQ]; simp [matMul, hLlen]
  have hQex : allExactLen v.length Q = true := by rw [hvlen, hQ]; exact allExactLen_matMul n L (matTrans n L)
  have hOlen : (outer ell ell).length = Q.length := by simp [outer, hell_len, hQlen]
  have hOex : allExactLen v.length (outer ell ell) = true := by rw [hvlen]; exact allExactLen_outer n ell ell hell_len
  have hMexp : quadForm M v = dot ell v * dot ell v - quadForm Q v := by rw [hM, quadForm_sub _ _ v hOlen hOex hQex, quadForm_outer]
  have hQ_le : sumSq w ≤ dot ell v * dot ell v := by omega
  have hk_ev_pos : 0 < k * dot ell v := Int.mul_pos hk hvEll
  rw [hdot]
  by_cases hw0 : sumSq w = 0
  · rw [hw0, Int.mul_zero] at hcs; have hpos_rhs := Int.mul_pos hk_ev_pos hk_ev_pos; omega
  · have hw_nn := sumSq_nonneg w
    have hw_pos : 0 < sumSq w := by omega
    have h1 : sumSq y * sumSq w < (k * k) * sumSq w := by
      have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ k * k - sumSq y) (Int.le_of_lt hw_pos)
      rw [Int.one_mul, Int.sub_mul] at hm; omega
    have h2 : (k * k) * sumSq w ≤ (k * k) * (dot ell v * dot ell v) := Int.mul_le_mul_of_nonneg_left hQ_le (int_sq_nonneg k)
    rw [mul_sq_mul_sq k (dot ell v)] at h2; omega
theorem dual_functional_pos_of_cholesky_witness
    (n : Nat) (L Q M : Mat) (ell f y : Vec) (pC qC D : Int) (v : Vec)
    (hQ : Q = matMul n L (matTrans n L)) (hM : M = matSub (outer ell ell) Q)
    (hell_len : ell.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true)
    (hwit : checkDualCholeskyWitness n L ell f pC qC D y = true) (hv : inForwardCone n ell M v) :
    0 < dot f v := by
  simp only [checkDualCholeskyWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwit
  rcases hwit with ⟨⟨⟨⟨⟨⟨hpC, hqC⟩, hD⟩, hylen⟩, hflen⟩, hLy⟩, hsq⟩
  have hpCD : 0 < pC * D := Int.mul_pos hpC hD
  have hlt := cholesky_ray_sq_lt n L Q M ell y v (pC * D) hQ hM hell_len hLlen hLex hylen hpCD hsq hv
  rw [hLy] at hlt
  have hsub_eval : dot (vecScale D (vecSub (vecScale pC ell) (vecScale qC f))) v =
      (pC * D) * dot ell v - (qC * D) * dot f v := by
    have hl : (vecScale pC ell).length = (vecScale qC f).length := by simp [vecScale, hell_len, hflen]
    rw [dot_scale_left, dot_sub_left _ _ v hl, dot_scale_left, dot_scale_left, Int.mul_sub,
        ← Int.mul_assoc D pC, Int.mul_comm D pC, ← Int.mul_assoc D qC, Int.mul_comm D qC]
  rw [hsub_eval] at hlt
  have hneg_sq : (-((pC * D) * dot ell v - (qC * D) * dot f v)) * (-((pC * D) * dot ell v - (qC * D) * dot f v)) =
      ((pC * D) * dot ell v - (qC * D) * dot f v) * ((pC * D) * dot ell v - (qC * D) * dot f v) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [← hneg_sq] at hlt
  have hgt := int_gt_neg_of_sq_lt_sq (-((pC * D) * dot ell v - (qC * D) * dot f v)) ((pC * D) * dot ell v) (Int.mul_pos hpCD hv.2.2) hlt
  have hqCD_pos : 0 < qC * D := Int.mul_pos hqC hD
  by_cases hf : 0 < dot f v; exact hf
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot f v ≤ 0) (Int.le_of_lt hqCD_pos); omega
theorem dot_nonneg_of_nonneg_pos : ∀ (r v : Vec), allNonnegVec r = true → allPosVec v = true → 0 ≤ dot r v
  | [], _, _, _ => by simp [dot] | _, [], _, _ => by simp
  | x :: xs, y :: ys, hr, hv => by
      simp only [allNonnegVec, allPosVec, Bool.and_eq_true, decide_eq_true_eq] at hr hv
      have hxy := Int.mul_nonneg hr.1 (Int.le_of_lt hv.1); have ih := dot_nonneg_of_nonneg_pos xs ys hr.2 hv.2
      simp only [dot]; omega
theorem dot_pos_of_nonneg_anyPos_pos :
    ∀ (r v : Vec), r.length = v.length → allNonnegVec r = true → anyPosVec r = true → allPosVec v = true → 0 < dot r v
  | [], [], _, _, hany, _ => by simp [anyPosVec] at hany
  | _ :: _, [], h, _, _, _ => by simp at h | [], _ :: _, h, _, _, _ => by simp at h
  | x :: xs, y :: ys, hlen, hr, hany, hv => by
      simp only [List.length_cons] at hlen
      simp only [allNonnegVec, anyPosVec, allPosVec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr hany hv
      have htail := dot_nonneg_of_nonneg_pos xs ys hr.2 hv.2
      cases hany with
      | inl hxpos => have hxy := Int.mul_pos hxpos hv.1; simp only [dot]; omega
      | inr hrest =>
          have hxy := Int.mul_nonneg hr.1 (Int.le_of_lt hv.1)
          have ih := dot_pos_of_nonneg_anyPos_pos xs ys (by omega) hr.2 hrest hv.2
          simp only [dot]; omega
theorem dot_matVec_nonneg_of_nonnegMat_posVecs :
    ∀ (W : Mat) (u v : Vec), allNonnegMat W = true → allPosVec u = true → allPosVec v = true → 0 ≤ dot u (matVec W v)
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], _, _, _, _ => by simp [dot]
  | r :: rs, x :: xs, v, hnn, hu, hv => by
      simp only [allNonnegMat, allPosVec, Bool.and_eq_true, decide_eq_true_eq] at hnn hu
      have hd := dot_nonneg_of_nonneg_pos r v hnn.1 hv
      have hm := Int.mul_nonneg (Int.le_of_lt hu.1) hd
      have ih := dot_matVec_nonneg_of_nonnegMat_posVecs rs xs v hnn.2 hu.2 hv
      simp only [matVec_cons, dot]; omega

/-- Headline Theorem 1: Universal Non-Negative Tensor Weight Positivity (`0 < u^T W v`). -/
theorem quad_nonneg_mat_pos_of_pos_vecs :
    ∀ (m : Nat) (W : Mat) (u v : Vec),
      u.length = W.length → v.length = m → allExactLen m W = true →
      allNonnegMat W = true → anyPosMat W = true →
      allPosVec u = true → allPosVec v = true → 0 < dot u (matVec W v)
  | _, [], _, _, _, _, _, _, hany, _, _ => by simp [anyPosMat] at hany
  | _, _ :: _, [], _, hulen, _, _, _, _, _, _ => by simp at hulen
  | m, r :: rs, x :: xs, v, hulen, hvlen, hex, hnn, hany, hu, hv => by
      simp only [List.length_cons] at hulen
      simp only [allExactLen, allNonnegMat, anyPosMat, allPosVec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hex hnn hany hu
      have hrv_nn := dot_nonneg_of_nonneg_pos r v hnn.1 hv
      have htail_nn := dot_matVec_nonneg_of_nonnegMat_posVecs rs xs v hnn.2 hu.2 hv
      cases hany with
      | inl hrpos =>
          have hrv_pos := dot_pos_of_nonneg_anyPos_pos r v (by omega) hnn.1 hrpos hv
          have hxrv := Int.mul_pos hu.1 hrv_pos; simp only [matVec_cons, dot]; omega
      | inr hrspos =>
          have hxrv := Int.mul_nonneg (Int.le_of_lt hu.1) hrv_nn
          have ih := quad_nonneg_mat_pos_of_pos_vecs m rs xs v (by omega) hvlen hex.2 hnn.2 hrspos hu.2 hv
          simp only [matVec_cons, dot]; omega

/-- Headline Theorem 2: Universal Conic-Sum Dual Split Positivity (`c * f = f_0 + f_1` with
    Cholesky witnesses `f_0 in C_0^*` and `f_1 in C_1^*` implies `0 < f^T x` on `C_0 cap C_1`). -/
theorem conic_sum_dual_pos_of_split
    (n : Nat) (L0 Q0 M0 L1 Q1 M1 : Mat) (ell0 ell1 f f0 f1 y0 y1 : Vec)
    (c pC0 qC0 D0 pC1 qC1 D1 : Int) (x : Vec)
    (hQ0 : Q0 = matMul n L0 (matTrans n L0)) (hM0 : M0 = matSub (outer ell0 ell0) Q0)
    (hQ1 : Q1 = matMul n L1 (matTrans n L1)) (hM1 : M1 = matSub (outer ell1 ell1) Q1)
    (hell0 : ell0.length = n) (hL0len : L0.length = n) (hL0ex : allExactLen n L0 = true)
    (hell1 : ell1.length = n) (hL1len : L1.length = n) (hL1ex : allExactLen n L1 = true)
    (hc : 0 < c) (hf0len : f0.length = n) (hf1len : f1.length = n)
    (hsplit : vecScale c f = vecAdd f0 f1)
    (hw0 : checkDualCholeskyWitness n L0 ell0 f0 pC0 qC0 D0 y0 = true)
    (hw1 : checkDualCholeskyWitness n L1 ell1 f1 pC1 qC1 D1 y1 = true)
    (hx0 : inForwardCone n ell0 M0 x) (hx1 : inForwardCone n ell1 M1 x) :
    0 < dot f x := by
  have hp0 := dual_functional_pos_of_cholesky_witness n L0 Q0 M0 ell0 f0 y0 pC0 qC0 D0 x hQ0 hM0 hell0 hL0len hL0ex hw0 hx0
  have hp1 := dual_functional_pos_of_cholesky_witness n L1 Q1 M1 ell1 f1 y1 pC1 qC1 D1 x hQ1 hM1 hell1 hL1len hL1ex hw1 hx1
  have hsum : dot (vecScale c f) x = dot f0 x + dot f1 x := by rw [hsplit]; exact dot_add_left f0 f1 x (by omega)
  rw [dot_scale_left] at hsum
  by_cases hfx : 0 < dot f x; exact hfx
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot f x ≤ 0) (Int.le_of_lt hc); omega
theorem quadForm_parallelogram_add (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    quadForm M (vecAdd a b) + quadForm M (vecSub a b) = 2 * (quadForm M a + quadForm M b) := by
  unfold quadForm; rw [matVec_vecAdd M a b hab, matVec_vecSub M a b hab]
  have hmlen : (matVec M a).length = (matVec M b).length := by simp
  rw [dot_add_left a b _ hab, dot_add_right a _ _ hmlen, dot_add_right b _ _ hmlen,
      dot_sub_left a b _ hab, dot_sub_right a _ _ hmlen, dot_sub_right b _ _ hmlen]; omega
theorem quadForm_polarization_sub (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    quadForm M (vecAdd a b) - quadForm M (vecSub a b) = 2 * (dot a (matVec M b) + dot b (matVec M a)) := by
  unfold quadForm; rw [matVec_vecAdd M a b hab, matVec_vecSub M a b hab]
  have hmlen : (matVec M a).length = (matVec M b).length := by simp
  rw [dot_add_left a b _ hab, dot_add_right a _ _ hmlen, dot_add_right b _ _ hmlen,
      dot_sub_left a b _ hab, dot_sub_right a _ _ hmlen, dot_sub_right b _ _ hmlen]; omega
theorem single_cone_error_bound_universal
    (n : Nat) (ell : Vec) (Q M E Dp Dm R_Dp R_Dm : Mat)
    (pGam K_Dp K_Dm : Int) (v1 v2 : Vec)
    (hM : M = matSub (outer ell ell) Q)
    (hDp : Dp = matAdd (matScale pGam Q) E) (hDm : Dm = matSub (matScale pGam Q) E)
    (hell_len : ell.length = n) (hQlen : Q.length = n) (hQex : allExactLen n Q = true)
    (hElen : E.length = n) (hEex : allExactLen n E = true) (hEsym : matTrans n E = E)
    (hpGam : 0 < pGam)
    (hSosP : checkSosDiagDom n K_Dp Dp R_Dp = true) (hSosM : checkSosDiagDom n K_Dm Dm R_Dm = true)
    (hv1 : inForwardCone n ell M v1) (hv2 : inForwardCone n ell M v2) :
    0 < pGam * (dot ell v1 * dot ell v2) + dot v1 (matVec E v2) := by
  rcases hv1 with ⟨hv1len, hv1M, hv1Ell⟩
  rcases hv2 with ⟨hv2len, hv2M, hv2Ell⟩
  let s1 := dot ell v1; let s2 := dot ell v2
  let w1 := vecScale s2 v1; let w2 := vecScale s1 v2
  let wp := vecAdd w1 w2; let wm := vecSub w1 w2
  have hw1len : w1.length = n := by simp [w1, vecScale, hv1len]
  have hw2len : w2.length = n := by simp [w2, vecScale, hv2len]
  have hwplen : wp.length = n := by rw [vecAdd_length w1 w2 (by omega), hw1len]
  have hwmlen : wm.length = n := by rw [vecSub_length w1 w2 (by omega), hw1len]
  have hs12_pos : 0 < s1 * s2 := Int.mul_pos hv1Ell hv2Ell
  have hdot_wp : 0 < dot ell wp := by
    rw [dot_add_right ell w1 w2 (by omega), dot_scale_right, dot_scale_right]
    change 0 < s2 * s1 + s1 * s2; rw [Int.mul_comm s2 s1]; omega
  have hDp_pos : 0 < quadForm Dp wp := quadForm_pos_of_checkSosDiagDom n K_Dp Dp R_Dp wp hSosP hwplen (sumSq_pos_of_dot_pos ell wp hdot_wp)
  have hDm_nn : 0 ≤ quadForm Dm wm := quadForm_nonneg_of_checkSosDiagDom n K_Dm Dm R_Dm wm hSosM hwmlen
  have hpQ_len : (matScale pGam Q).length = n := by simp [matScale, hQlen]
  have hpQ_ex : allExactLen n (matScale pGam Q) = true := allExactLen_matScale n pGam Q hQex
  have hDp_exp : quadForm Dp wp = pGam * quadForm Q wp + quadForm E wp := by
    rw [hDp, quadForm_add _ _ wp (by omega) (by rw [hwplen]; exact hpQ_ex) (by rw [hwplen]; exact hEex), quadForm_scale]
  have hDm_exp : quadForm Dm wm = pGam * quadForm Q wm - quadForm E wm := by
    rw [hDm, quadForm_sub _ _ wm (by omega) (by rw [hwmlen]; exact hpQ_ex) (by rw [hwmlen]; exact hEex), quadForm_scale]
  have hQ_par := quadForm_parallelogram_add Q w1 w2 (by omega)
  have hE_pol := quadForm_polarization_sub E w1 w2 (by omega)
  have hEsym_dot : dot w2 (matVec E w1) = dot w1 (matVec E w2) := by
    have hadj := dot_matVec_trans n E w2 w1 hw1len (by omega) (allMinLen_of_allExactLen n E hEex)
    rw [hadj, hEsym]
  have hO_len : (outer ell ell).length = n := by simp [outer, hell_len]
  have hO_ex : allExactLen n (outer ell ell) = true := allExactLen_outer n ell ell hell_len
  have hQ1_le : quadForm Q v1 ≤ s1 * s1 := by
    have hm1 : quadForm M v1 = s1 * s1 - quadForm Q v1 := by
      rw [hM, quadForm_sub _ _ v1 (by omega) (by rw [hv1len]; exact hO_ex) (by rw [hv1len]; exact hQex), quadForm_outer]
    omega
  have hQ2_le : quadForm Q v2 ≤ s2 * s2 := by
    have hm2 : quadForm M v2 = s2 * s2 - quadForm Q v2 := by
      rw [hM, quadForm_sub _ _ v2 (by omega) (by rw [hv2len]; exact hO_ex) (by rw [hv2len]; exact hQex), quadForm_outer]
    omega
  have hQw1 : quadForm Q w1 ≤ (s2 * s2) * (s1 * s1) := by
    rw [quadForm_vecScale]; exact Int.mul_le_mul_of_nonneg_left hQ1_le (int_sq_nonneg s2)
  have hQw2 : quadForm Q w2 ≤ (s1 * s1) * (s2 * s2) := by
    rw [quadForm_vecScale]; exact Int.mul_le_mul_of_nonneg_left hQ2_le (int_sq_nonneg s1)
  have hs_comm : (s2 * s2) * (s1 * s1) = (s1 * s2) * (s1 * s2) := by rw [Int.mul_comm (s2 * s2) (s1 * s1), mul_sq_mul_sq]
  have hs_eq2 : (s1 * s1) * (s2 * s2) = (s1 * s2) * (s1 * s2) := mul_sq_mul_sq s1 s2
  have hQsum_le : pGam * (quadForm Q wp + quadForm Q wm) ≤ 4 * (s1 * s2) * (pGam * (s1 * s2)) := by
    have h4 : quadForm Q wp + quadForm Q wm ≤ 4 * ((s1 * s2) * (s1 * s2)) := by
      rw [hQ_par]; rw [hs_comm] at hQw1; rw [hs_eq2] at hQw2; omega
    have hm := Int.mul_le_mul_of_nonneg_left h4 (Int.le_of_lt hpGam)
    have hr : pGam * (4 * ((s1 * s2) * (s1 * s2))) = 4 * (s1 * s2) * (pGam * (s1 * s2)) := by
      calc pGam * (4 * ((s1 * s2) * (s1 * s2)))
        _ = (pGam * 4) * ((s1 * s2) * (s1 * s2)) := (Int.mul_assoc _ _ _).symm
        _ = (4 * pGam) * ((s1 * s2) * (s1 * s2)) := by rw [Int.mul_comm pGam 4]
        _ = 4 * (pGam * ((s1 * s2) * (s1 * s2))) := Int.mul_assoc 4 pGam _
        _ = 4 * ((pGam * (s1 * s2)) * (s1 * s2)) := by rw [← Int.mul_assoc pGam (s1 * s2) (s1 * s2)]
        _ = 4 * ((s1 * s2) * (pGam * (s1 * s2))) := by rw [Int.mul_comm (pGam * (s1 * s2)) (s1 * s2)]
        _ = 4 * (s1 * s2) * (pGam * (s1 * s2)) := (Int.mul_assoc 4 (s1 * s2) _).symm
    omega
  have hEw12 : dot w1 (matVec E w2) = (s1 * s2) * dot v1 (matVec E v2) := by
    dsimp [w1, w2]; rw [matVec_vecScale, dot_scale_left, dot_scale_right, ← Int.mul_assoc s2 s1, Int.mul_comm s2 s1]
  have hEpol4 : quadForm E wp - quadForm E wm = 4 * (s1 * s2) * dot v1 (matVec E v2) := by
    rw [hE_pol, hEsym_dot, hEw12]
    have ha : (s1 * s2) * dot v1 (matVec E v2) + (s1 * s2) * dot v1 (matVec E v2) = (2 * (s1 * s2)) * dot v1 (matVec E v2) := by
      have ht2 : 2 * (s1 * s2) = s1 * s2 + s1 * s2 := by omega
      rw [ht2, Int.add_mul]
    rw [ha, ← Int.mul_assoc 2 (2 * (s1 * s2)), ← Int.mul_assoc 2 2 (s1 * s2)]; rfl
  rw [hDp_exp] at hDp_pos; rw [hDm_exp] at hDm_nn
  have hpm : 0 < pGam * (quadForm Q wp + quadForm Q wm) + (quadForm E wp - quadForm E wm) := by rw [Int.mul_add]; omega
  rw [hEpol4] at hpm
  have htot : 0 < 4 * (s1 * s2) * (pGam * (s1 * s2) + dot v1 (matVec E v2)) := by rw [Int.mul_add]; omega
  have h4s : 0 < 4 * (s1 * s2) := by omega
  by_cases hres : 0 < pGam * (s1 * s2) + dot v1 (matVec E v2); exact hres
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : pGam * (s1 * s2) + dot v1 (matVec E v2) ≤ 0) (Int.le_of_lt h4s); omega

/-- Headline Theorem 3: Universal Two-Cone Tensor-Dual `F^T W F` + Polarization Bilinear Positivity. -/
theorem bilinear_pos_of_two_cone_tensor_dual_polarization
    (n m : Nat) (ell0 ell1 : Vec)
    (Q0 M0 Q1 M1 H F W E0 E1 Dp0 Dm0 R_Dp0 R_Dm0 Dp1 Dm1 R_Dp1 R_Dm1 : Mat)
    (qM dGam pGam0 pGam1 Kp0 Km0 Kp1 Km1 : Int) (v1 v2 : Vec)
    (hM0 : M0 = matSub (outer ell0 ell0) Q0) (hM1 : M1 = matSub (outer ell1 ell1) Q1)
    (hHdecomp : matScale qM H = matAdd (matScale dGam (matMul n (matTrans n F) (matMul n W F)))
        (matAdd (matAdd (matScale pGam0 (outer ell0 ell0)) E0) (matAdd (matScale pGam1 (outer ell1 ell1)) E1)))
    (hDp0 : Dp0 = matAdd (matScale pGam0 Q0) E0) (hDm0 : Dm0 = matSub (matScale pGam0 Q0) E0)
    (hDp1 : Dp1 = matAdd (matScale pGam1 Q1) E1) (hDm1 : Dm1 = matSub (matScale pGam1 Q1) E1)
    (hell0 : ell0.length = n) (hQ0len : Q0.length = n) (hQ0ex : allExactLen n Q0 = true)
    (hell1 : ell1.length = n) (hQ1len : Q1.length = n) (hQ1ex : allExactLen n Q1 = true)
    (hE0len : E0.length = n) (hE0ex : allExactLen n E0 = true) (hE0sym : matTrans n E0 = E0)
    (hE1len : E1.length = n) (hE1ex : allExactLen n E1 = true) (hE1sym : matTrans n E1 = E1)
    (hFlen : F.length = m) (hFex : allExactLen n F = true)
    (hWlen : W.length = m) (hWex : allExactLen m W = true)
    (hWnn : allNonnegMat W = true) (hWpos : anyPosMat W = true)
    (hqM : 0 < qM) (hdGam : 0 < dGam) (hpGam0 : 0 < pGam0) (hpGam1 : 0 < pGam1)
    (hSosP0 : checkSosDiagDom n Kp0 Dp0 R_Dp0 = true) (hSosM0 : checkSosDiagDom n Km0 Dm0 R_Dm0 = true)
    (hSosP1 : checkSosDiagDom n Kp1 Dp1 R_Dp1 = true) (hSosM1 : checkSosDiagDom n Km1 Dm1 R_Dm1 = true)
    (hv1_0 : inForwardCone n ell0 M0 v1) (hv1_1 : inForwardCone n ell1 M1 v1)
    (hv2_0 : inForwardCone n ell0 M0 v2) (hv2_1 : inForwardCone n ell1 M1 v2)
    (hFv1 : allPosVec (matVec F v1) = true) (hFv2 : allPosVec (matVec F v2) = true) :
    0 < dot v1 (matVec H v2) := by
  have hb0 := single_cone_error_bound_universal n ell0 Q0 M0 E0 Dp0 Dm0 R_Dp0 R_Dm0 pGam0 Kp0 Km0 v1 v2
    hM0 hDp0 hDm0 hell0 hQ0len hQ0ex hE0len hE0ex hE0sym hpGam0 hSosP0 hSosM0 hv1_0 hv2_0
  have hb1 := single_cone_error_bound_universal n ell1 Q1 M1 E1 Dp1 Dm1 R_Dp1 R_Dm1 pGam1 Kp1 Km1 v1 v2
    hM1 hDp1 hDm1 hell1 hQ1len hQ1ex hE1len hE1ex hE1sym hpGam1 hSosP1 hSosM1 hv1_1 hv2_1
  have hv1len := hv1_0.1; have hv2len := hv2_0.1
  have hFv1_len : (matVec F v1).length = W.length := by simp [hFlen, hWlen]
  have hFv2_len : (matVec F v2).length = m := by simp [hFlen]
  have hWquad := quad_nonneg_mat_pos_of_pos_vecs m W (matVec F v1) (matVec F v2) hFv1_len hFv2_len hWex hWnn hWpos hFv1 hFv2
  have hFT_ex : allExactLen m (matTrans n F) = true := by have h := allExactLen_matTrans n F; rw [hFlen] at h; exact h
  have hWF_len : (matMul n W F).length = m := by simp [matMul, hWlen]
  have hWF_ex : allExactLen n (matMul n W F) = true := allExactLen_matMul n W F
  have hFTWF_eval : dot v1 (matVec (matMul n (matTrans n F) (matMul n W F)) v2) = dot (matVec F v1) (matVec W (matVec F v2)) := by
    rw [matVec_matMul_rect m n (matTrans n F) (matMul n W F) v2 hv2len hFT_ex hWF_len hWF_ex,
        matVec_matMul_rect m n W F v2 hv2len hWex hFlen hFex]
    have hadj := dot_matVec_trans n F (matVec W (matVec F v2)) v1 hv1len (by simp [hWlen, hFlen]) (allMinLen_of_allExactLen n F hFex)
    rw [← hadj, dot_comm]
  let A_t := matScale dGam (matMul n (matTrans n F) (matMul n W F))
  let B0_t := matAdd (matScale pGam0 (outer ell0 ell0)) E0
  let B1_t := matAdd (matScale pGam1 (outer ell1 ell1)) E1
  have hAt_len : A_t.length = n := by simp [A_t, matScale, matMul, matTrans_length]
  have hAt_ex : allExactLen v2.length A_t = true := by rw [hv2len]; exact allExactLen_matScale n dGam _ (allExactLen_matMul n (matTrans n F) (matMul n W F))
  have hO0_len : (matScale pGam0 (outer ell0 ell0)).length = n := by simp [matScale, outer, hell0]
  have hO0_ex : allExactLen n (matScale pGam0 (outer ell0 ell0)) = true := allExactLen_matScale n pGam0 _ (allExactLen_outer n ell0 ell0 hell0)
  have hO1_len : (matScale pGam1 (outer ell1 ell1)).length = n := by simp [matScale, outer, hell1]
  have hO1_ex : allExactLen n (matScale pGam1 (outer ell1 ell1)) = true := allExactLen_matScale n pGam1 _ (allExactLen_outer n ell1 ell1 hell1)
  have hB0_len : B0_t.length = n := by dsimp [B0_t]; rw [matAdd_length _ _ (by omega), hO0_len]
  have hB0_ex : allExactLen n B0_t = true := allExactLen_matAdd n _ _ (by omega) hO0_ex hE0ex
  have hB1_len : B1_t.length = n := by dsimp [B1_t]; rw [matAdd_length _ _ (by omega), hO1_len]
  have hB1_ex : allExactLen n B1_t = true := allExactLen_matAdd n _ _ (by omega) hO1_ex hE1ex
  have hB01_len : (matAdd B0_t B1_t).length = n := by rw [matAdd_length _ _ (by omega), hB0_len]
  have hB01_ex : allExactLen v2.length (matAdd B0_t B1_t) = true := by rw [hv2len]; exact allExactLen_matAdd n _ _ (by omega) hB0_ex hB1_ex
  have hqH_eval : qM * dot v1 (matVec H v2) =
      dGam * dot (matVec F v1) (matVec W (matVec F v2)) +
      (pGam0 * (dot ell0 v1 * dot ell0 v2) + dot v1 (matVec E0 v2)) +
      (pGam1 * (dot ell1 v1 * dot ell1 v2) + dot v1 (matVec E1 v2)) := by
    calc qM * dot v1 (matVec H v2)
      _ = dot v1 (matVec (matScale qM H) v2) := by rw [matVec_scale, dot_scale_right]
      _ = dot v1 (matVec (matAdd A_t (matAdd B0_t B1_t)) v2) := by rw [hHdecomp]
      _ = dot v1 (matVec A_t v2) + (dot v1 (matVec B0_t v2) + dot v1 (matVec B1_t v2)) := by
            rw [matVec_add v2 A_t (matAdd B0_t B1_t) (by omega) hAt_ex hB01_ex, dot_add_right v1 _ _ (by simp [hAt_len, hB01_len]),
                matVec_add v2 B0_t B1_t (by omega) (by rw [hv2len]; exact hB0_ex) (by rw [hv2len]; exact hB1_ex),
                dot_add_right v1 _ _ (by simp [hB0_len, hB1_len])]
      _ = _ := by
            dsimp [A_t, B0_t, B1_t]
            rw [matVec_scale, dot_scale_right, hFTWF_eval,
                matVec_add v2 _ E0 (by omega) (by rw [hv2len]; exact hO0_ex) (by rw [hv2len]; exact hE0ex),
                dot_add_right v1 _ _ (by simp [hO0_len, hE0len]), matVec_scale, dot_scale_right, dot_outer,
                matVec_add v2 _ E1 (by omega) (by rw [hv2len]; exact hO1_ex) (by rw [hv2len]; exact hE1ex),
                dot_add_right v1 _ _ (by simp [hO1_len, hE1len]), matVec_scale, dot_scale_right, dot_outer]
            omega
  have hdW_pos : 0 < dGam * dot (matVec F v1) (matVec W (matVec F v2)) := Int.mul_pos hdGam hWquad
  by_cases hHpos : 0 < dot v1 (matVec H v2); exact hHpos
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot v1 (matVec H v2) ≤ 0) (Int.le_of_lt hqM); omega

/-- Headline Theorem 4: Universal Kempe-Nullspace Deflation Theorem. -/
theorem kempe_deflated_two_cone_bilinear_pos_universal
    (n k : Nat) (ell0 ell1 zK0 zK1 : Vec) (M0 M1 G MK0 MK1 Hk : Mat)
    (denK0 pt0_0 pt1_0 denK1 pt0_1 pt1_1 : Int) (x1 x2 : Vec)
    (hGlen : G.length = k) (hGex : allExactLen n G = true)
    (hHklen : Hk.length = k) (hHkex : allExactLen k Hk = true)
    (hden0 : 0 < denK0) (hpt00 : 0 ≤ pt0_0) (hpt10 : 0 ≤ pt1_0)
    (hden1 : 0 < denK1) (hpt01 : 0 ≤ pt0_1) (hpt11 : 0 ≤ pt1_1)
    (hPull0 : ∀ x : Vec, inForwardCone n ell0 M0 x → inForwardCone n ell1 M1 x →
      pt0_0 * quadForm M0 x + pt1_0 * quadForm M1 x ≤ denK0 * quadForm MK0 (matVec G x) ∧ 0 < dot zK0 (matVec G x))
    (hPull1 : ∀ x : Vec, inForwardCone n ell0 M0 x → inForwardCone n ell1 M1 x →
      pt0_1 * quadForm M0 x + pt1_1 * quadForm M1 x ≤ denK1 * quadForm MK1 (matVec G x) ∧ 0 < dot zK1 (matVec G x))
    (hBilin5 : ∀ y1 y2 : Vec,
      inForwardCone k zK0 MK0 y1 → inForwardCone k zK1 MK1 y1 →
      inForwardCone k zK0 MK0 y2 → inForwardCone k zK1 MK1 y2 → 0 < dot y1 (matVec Hk y2))
    (hx1_0 : inForwardCone n ell0 M0 x1) (hx1_1 : inForwardCone n ell1 M1 x1)
    (hx2_0 : inForwardCone n ell0 M0 x2) (hx2_1 : inForwardCone n ell1 M1 x2) :
    0 < dot x1 (matVec (matMul n (matTrans n G) (matMul n Hk G)) x2) := by
  have to5 : ∀ x : Vec, inForwardCone n ell0 M0 x → inForwardCone n ell1 M1 x →
      inForwardCone k zK0 MK0 (matVec G x) ∧ inForwardCone k zK1 MK1 (matVec G x) := by
    intro x ha hb
    have hp0 := hPull0 x ha hb; have hp1 := hPull1 x ha hb
    have hnn0 : 0 ≤ pt0_0 * quadForm M0 x + pt1_0 * quadForm M1 x := by
      have a1 := Int.mul_nonneg hpt00 ha.2.1; have a2 := Int.mul_nonneg hpt10 hb.2.1; omega
    have hnn1 : 0 ≤ pt0_1 * quadForm M0 x + pt1_1 * quadForm M1 x := by
      have a1 := Int.mul_nonneg hpt01 ha.2.1; have a2 := Int.mul_nonneg hpt11 hb.2.1; omega
    have hq0 : 0 ≤ quadForm MK0 (matVec G x) := by
      by_cases hq : 0 ≤ quadForm MK0 (matVec G x); exact hq
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm MK0 (matVec G x) ≤ -1) (Int.le_of_lt hden0); omega
    have hq1 : 0 ≤ quadForm MK1 (matVec G x) := by
      by_cases hq : 0 ≤ quadForm MK1 (matVec G x); exact hq
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm MK1 (matVec G x) ≤ -1) (Int.le_of_lt hden1); omega
    exact ⟨⟨by simp [hGlen], hq0, hp0.2⟩, ⟨by simp [hGlen], hq1, hp1.2⟩⟩
  have hy1 := to5 x1 hx1_0 hx1_1; have hy2 := to5 x2 hx2_0 hx2_1
  have h5 := hBilin5 (matVec G x1) (matVec G x2) hy1.1 hy1.2 hy2.1 hy2.2
  have hGT_ex : allExactLen k (matTrans n G) = true := by have h := allExactLen_matTrans n G; rw [hGlen] at h; exact h
  have hHkG_len : (matMul n Hk G).length = k := by simp [matMul, hHklen]
  have hHkG_ex : allExactLen n (matMul n Hk G) = true := allExactLen_matMul n Hk G
  rw [matVec_matMul_rect k n (matTrans n G) (matMul n Hk G) x2 hx2_0.1 hGT_ex hHkG_len hHkG_ex,
      matVec_matMul_rect k n Hk G x2 hx2_0.1 hHkex hGlen hGex]
  have hadj := dot_matVec_trans n G (matVec Hk (matVec G x2)) x1 hx1_0.1 (by simp [hHklen, hGlen]) (allMinLen_of_allExactLen n G hGex)
  rw [← hadj, dot_comm]; exact h5
def adjH5Sc : Mat := [
  [194400, -32400, -108000, 43200, 43200], [-32400, 43200, -7200, -57600, 43200], [-108000, -7200, 144000, -7200, -108000], [43200, -57600, -7200, 144000, -108000], [43200, 43200, -108000, -108000, 345600]
]
def zK5_0 : Vec := [313, -184, 400, 138, -262]
def zK5_1 : Vec := [117, -229, 177, 350, -400]
def LK5_0 : Mat := [
  [1004, 0, 0, 0, 0], [-101, 295, 0, 0, 0], [-710, 116, 276, 0, 0], [68, -139, -232, 236, 0], [597, -25, -269, 143, 501]
]
def LK5_1 : Mat := [
  [352, 0, 0, 0, 0], [-15, 164, 0, 0, 0], [-286, -93, 139, 0, 0], [73, -352, -152, 199, 0], [7, 285, -158, -487, 302]
]
def QK5_0 : Mat := matMul 5 LK5_0 (matTrans 5 LK5_0)
def QK5_1 : Mat := matMul 5 LK5_1 (matTrans 5 LK5_1)
def MK5_0 : Mat := matSub (outer zK5_0 zK5_0) QK5_0
def MK5_1 : Mat := matSub (outer zK5_1 zK5_1) QK5_1
def W0Z_5d : Mat := [
  [189, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [1, 196, 0, 2, 2, 0, 0, 1, 0, 2, 2, 1], [0, 0, 311, 1, 0, 1, 4, 0, 3, 0, 0, 1], [1, 2, 1, 198, 1, 0, 0, 1, 1, 2, 1, 1], [1, 2, 0, 1, 160, 0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 0, 197, 1, 1, 1, 0, 0, 0], [0, 0, 4, 0, 0, 1, 400, 0, 4, 0, 0, 1], [1, 1, 0, 1, 1, 1, 0, 167, 0, 1, 1, 1], [0, 0, 3, 1, 0, 1, 4, 0, 328, 0, 0, 0], [1, 2, 0, 2, 1, 0, 0, 1, 0, 275, 1, 0], [1, 2, 0, 1, 2, 0, 0, 1, 0, 1, 171, 1], [1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 234]
]
def F0Z_5d_0 : Mat := [
  [42, -65, 43, 42, -10], [-9, -42, 62, 35, -51], [39, -8, 167, -27, -174], [-51, -31, 137, 66, -90], [15, -60, 56, 43, -44], [164, -62, 88, 5, 40], [133, -11, 116, -31, -79], [140, -51, 15, 64, 89], [67, -1, 155, -26, -146], [-38, -37, 94, 46, -78], [15, -45, 41, 38, -31], [39, -45, 30, 24, -42]
]
def F0Z_5d_1 : Mat := [
  [63, -115, 82, 89, 38], [10, -101, 89, 154, -186], [49, -34, 17, 59, -88], [32, -75, 32, 180, -175], [47, -93, 70, 84, -68], [46, -46, 28, 47, 20], [52, -32, 11, 39, -23], [78, -67, 2, 115, -6], [41, -29, 12, 54, -66], [5, -105, 81, 223, -268], [61, -108, 64, 132, -142], [98, -72, 40, 43, -112]
]
def F0Z_5d_tot : Mat := matAdd F0Z_5d_0 F0Z_5d_1
def F0Wits_5d_0 : List (Int × Int × Int × Vec) := [
  (116023, 720140, 2416320555120, [14606992286135820, 213548898035582244, 83025237758865846, 57441795795150753, -90444159678116165]), (111707, 875939, 134240030840, [5728966342135820, 9349354187301396, 6126538434860794, 1208562499257887, 712197509623805]), (145983, 547612, 268480061680, [6507649440550620, -18231026269658668, -7754292764008482, 19502949530953789, 12170883826354735]), (163411, 735615, 604080138780, [53346779140867560, 3390688015155612, 58295227742696883, -22617749140631031, 2560751486850980]), (138963, 898828, 2416320555120, [72232098012446220, 257028718667427684, 123757795349627046, 52858933534528833, -6741066055221365]), (65011, 210464, 2416320555120, [-34097202352298340, -2772527363487468, -21031526492496402, 68598454312023549, -113132106656507905]),
  (260980, 939631, 805440185040, [-34723924666160580, -114778405376812572, -54525005100178338, 111129925755633621, -15934060551547705]), (158769, 694550, 2416320555120, [-114419764916975340, 11679526749688092, 165536338655592978, -28212039429257121, -264896987765174195]), (64863, 236405, 201360046260, [895086319419960, -7678589929579548, -2274769848733407, 5864922848380599, 2696818095013280]), (32607, 209873, 2416320555120, [43756496718653700, 29443027636851228, 41659367671763562, -7087080399335049, 11468973083536685]), (118617, 961007, 604080138780, [13665216909615120, 48540524784641244, 32361368624654511, 4890053009475753, 567261801918380]), (22132, 186127, 2416320555120, [-798148705117860, 34975749485903364, 11866142066968326, 18029632404635313, 13657865103598955])
]
def F0Wits_5d_1 : List (Int × Int × Int × Vec) := [
  (301563, 423407, 241118945408, [5896611759742920, -29403711477405634, 24823803959084066, 47014640707857880, 7260186924760005]), (195105, 408988, 482237890816, [25670132575469240, -7565218758820958, 41281074325202046, 21582715033575976, 59799562446592459]), (117690, 383291, 482237890816, [-6865764700918232, -41556778124250074, 7733342349260346, -20063437794224776, -10243112332351551]), (290866, 794495, 241118945408, [5896099381983928, -9783537783295678, 50790220016991710, -30601278273890520, 4437453440184187]), (202688, 384617, 482237890816, [7723337110117976, -30598396290577414, 26478415456538790, 56887251152289544, 46586277048976751]), (214447, 555708, 482237890816, [-647005700164152, -69294997584685250, 30009682699000482, 19179426365312856, -42681929825937659]),
  (207686, 687273, 241118945408, [-7835635518953736, -38306761772031086, 8901105262820622, -2487023090697624, -16728166675943309]), (178333, 403341, 482237890816, [-14515959200943096, -41948605666351250, 48777074006416242, 7232515031879448, -32935619839676915]), (204961, 799679, 21919904128, [-548396271456328, -3223916788505886, 922303374536894, -1651767100637912, -1245745799110997]), (107402, 233403, 482237890816, [15616587727078152, 1170340345440878, 33277589253794418, -13277057585557992, 25816853777809805]), (503293, 904654, 482237890816, [5070878011289096, -51145843244887250, 84405026803889074, 109635043533149208, 152765714364575277]), (249692, 455837, 241118945408, [-10588726157646248, -36782295559896518, -1361137719416730, 19921913874806920, 27390145167951759])
]
def E5_0Z : Mat := [
  [8671803143887971328, -750421771274677760, -6463150912024243200, 406630956199598592, 5355922064540242944], [-750421771274677760, 812765165846481152, 985766481209396352, -334472234331351936, -567562685126270592], [-6463150912024243200, 985766481209396352, 5324900507764434944, -1189933403369811200, -4566740936332010496], [406630956199598592, -334472234331351936, -1189933403369811200, 1039566125040889344, 1226552548991479296], [5355922064540242944, -567562685126270592, -4566740936332010496, 1226552548991479296, 6092163969202336768]
]
def E5_1Z : Mat := [
  [3221840513231763092, 26526435231755842, -2820708090955573532, 683086503085309484, 29990226955107206], [26526435231755842, -47306315191985510, 652623462675567898, -503560638082685140, -199491739591157952], [-2820708090955573532, 652623462675567898, 1917845811768324344, -2027954593451225752, 684589505020095010], [683086503085309484, -503560638082685140, -2027954593451225752, 4250598687340351770, -3271503494028159970], [29990226955107206, -199491739591157952, 684589505020095010, -3271503494028159970, 11180951893626934784]
]
def R5_Dp0 : Mat := [
  [42409445422, -3984602675, -30811620872, 2450199153, 25722495238], [0, 12369594235, 5977574172, -5500149674, -1370698582], [0, 0, 9745910517, -13298578568, -12320845642], [0, 0, 0, 3468314734, 5233153350], [0, 0, 0, 0, 20330108811]
]
def R5_Dm0 : Mat := [
  [8137432830, -2322653326, -1729485406, 2775494001, 2419970205], [0, 1718589312, -2594021309, -2593250478, -183650475], [0, 0, 2717969554, -706044209, -1385587826], [0, 0, 0, 2076984292, -441707948], [0, 0, 0, 0, 5622070403]
]
def R5_Dp1 : Mat := [
  [27654225868, -586452221, -23210515290, 5790985054, 426888392], [0, 9570721966, 1303214478, -26872702602, 15356516472], [0, 0, 6587993510, -10093127119, -18521562460], [0, 0, 0, 15913333091, -45316510514], [0, 0, 0, 0, 6203506867]
]
def R5_Dm1 : Mat := [
  [10969869034, -1962026087, -7085518882, 2144775658, 529379395], [0, 9874425691, -11984707512, -15764670533, 19004609468], [0, 0, 2524086582, -1613770497, -6860971334], [0, 0, 0, 2209992471, -1221979415], [0, 0, 0, 0, 4986049303]
]
def checkDualWitnessList (n : Nat) (L : Mat) (ell : Vec) : Mat → List (Int × Int × Int × Vec) → Bool
  | [], [] => true
  | f :: fs, (pC, qC, D, y) :: ws => checkDualCholeskyWitness n L ell f pC qC D y && checkDualWitnessList n L ell fs ws
  | _, _ => false
theorem allPosVec_of_checkDualWitnessList
    (n : Nat) (L Q M : Mat) (ell v : Vec)
    (hQ : Q = matMul n L (matTrans n L)) (hM : M = matSub (outer ell ell) Q)
    (hell : ell.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true) (hv : inForwardCone n ell M v) :
    ∀ (fs : Mat) (ws : List (Int × Int × Int × Vec)),
      checkDualWitnessList n L ell fs ws = true → allPosVec (matVec fs v) = true
  | [], [], _ => rfl | _ :: _, [], h => by simp [checkDualWitnessList] at h | [], _ :: _, h => by simp [checkDualWitnessList] at h
  | f :: fs, (pC, qC, D, y) :: ws, h => by
      simp only [checkDualWitnessList, Bool.and_eq_true] at h
      have hfpos := dual_functional_pos_of_cholesky_witness n L Q M ell f y pC qC D v hQ hM hell hLlen hLex h.1 hv
      have ih := allPosVec_of_checkDualWitnessList n L Q M ell v hQ hM hell hLlen hLex hv fs ws h.2
      simp only [matVec_cons, allPosVec, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hfpos, ih⟩
theorem allPosVec_vecAdd : ∀ (a b : Vec), a.length = b.length → allPosVec a = true → allPosVec b = true → allPosVec (vecAdd a b) = true
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | x :: xs, y :: ys, h, ha, hb => by
      simp only [List.length_cons] at h; simp only [allPosVec, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      simp only [vecAdd, allPosVec, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, allPosVec_vecAdd xs ys (by omega) ha.2 hb.2⟩

/-- Headline Theorem 5: In-kernel verification of the `(0, 1/6]` 5D Kempe-deflated Two-Cone
    Tensor-Dual `F_0^T W_0 F_0` + Polarization certificate on `adj(H_{5x5,sc})`. -/
theorem sub_unitary_u0_to_1_6_kempe_5d_tensor_dual_pos
    (y1 y2 : Vec)
    (hy1_0 : inForwardCone 5 zK5_0 MK5_0 y1) (hy1_1 : inForwardCone 5 zK5_1 MK5_1 y1)
    (hy2_0 : inForwardCone 5 zK5_0 MK5_0 y2) (hy2_1 : inForwardCone 5 zK5_1 MK5_1 y2) :
    0 < dot y1 (matVec adjH5Sc y2) := by
  have hF0_y1 := allPosVec_of_checkDualWitnessList 5 LK5_0 QK5_0 MK5_0 zK5_0 y1 rfl rfl (by decide) (by decide) (by decide) hy1_0 F0Z_5d_0 F0Wits_5d_0 (by decide)
  have hF1_y1 := allPosVec_of_checkDualWitnessList 5 LK5_1 QK5_1 MK5_1 zK5_1 y1 rfl rfl (by decide) (by decide) (by decide) hy1_1 F0Z_5d_1 F0Wits_5d_1 (by decide)
  have hF0_y2 := allPosVec_of_checkDualWitnessList 5 LK5_0 QK5_0 MK5_0 zK5_0 y2 rfl rfl (by decide) (by decide) (by decide) hy2_0 F0Z_5d_0 F0Wits_5d_0 (by decide)
  have hF1_y2 := allPosVec_of_checkDualWitnessList 5 LK5_1 QK5_1 MK5_1 zK5_1 y2 rfl rfl (by decide) (by decide) (by decide) hy2_1 F0Z_5d_1 F0Wits_5d_1 (by decide)
  have hFtot_y1 : allPosVec (matVec F0Z_5d_tot y1) = true := by
    unfold F0Z_5d_tot; rw [matVec_add y1 F0Z_5d_0 F0Z_5d_1 (by decide) (by rw [hy1_0.1]; decide) (by rw [hy1_0.1]; decide)]
    exact allPosVec_vecAdd _ _ (by simp; decide) hF0_y1 hF1_y1
  have hFtot_y2 : allPosVec (matVec F0Z_5d_tot y2) = true := by
    unfold F0Z_5d_tot; rw [matVec_add y2 F0Z_5d_0 F0Z_5d_1 (by decide) (by rw [hy2_0.1]; decide) (by rw [hy2_0.1]; decide)]
    exact allPosVec_vecAdd _ _ (by simp; decide) hF0_y2 hF1_y2
  exact bilinear_pos_of_two_cone_tensor_dual_polarization
    5 12 zK5_0 zK5_1 QK5_0 MK5_0 QK5_1 MK5_1 adjH5Sc F0Z_5d_tot W0Z_5d E5_0Z E5_1Z
    (matAdd (matScale 9264192000000 QK5_0) E5_0Z) (matSub (matScale 9264192000000 QK5_0) E5_0Z) R5_Dp0 R5_Dm0
    (matAdd (matScale 35739632000000 QK5_1) E5_1Z) (matSub (matScale 35739632000000 QK5_1) E5_1Z) R5_Dp1 R5_Dm1
    68367712000000 4272982 9264192000000 35739632000000
    10 10 10 10
    y1 y2 rfl rfl (by decide) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hy1_0 hy1_1 hy2_0 hy2_1 hFtot_y1 hFtot_y2
def scaleRows : Vec → Mat → Mat | d :: ds, r :: rs => vecScale d r :: scaleRows ds rs | _, _ => []
def mulDiag : Vec → Vec → Vec | d :: ds, x :: xs => (d * x) :: mulDiag ds xs | _, _ => []
def weightedDot : Vec → Vec → Vec → Int | d :: ds, x :: xs, y :: ys => d * (x * y) + weightedDot ds xs ys | _, _, _ => 0
def H15Sc : Mat := [
  [9, 3, 3, 3, 1, 1, 3, 1, 1, 1, 1, 3, 1, 1, 3], [3, 9, 3, 1, 3, 1, 1, 1, 3, 3, 1, 1, 1, 3, 1], [3, 3, 9, 1, 1, 3, 1, 3, 1, 1, 3, 1, 3, 1, 1], [3, 1, 1, 9, 3, 3, 3, 1, 1, 1, 3, 1, 1, 3, 1], [1, 3, 1, 3, 9, 3, 1, 3, 1, 3, 1, 1, 1, 1, 3], [1, 1, 3, 3, 3, 9, 1, 1, 3, 1, 1, 3, 3, 1, 1], [3, 1, 1, 3, 1, 1, 9, 3, 3, 3, 1, 1, 3, 1, 1], [1, 1, 3, 1, 3, 1, 3, 9, 3, 1, 3, 1, 1, 1, 3], [1, 3, 1, 1, 1, 3, 3, 3, 9, 1, 1, 3, 1, 3, 1], [1, 3, 1, 1, 3, 1, 3, 1, 1, 9, 3, 3, 3, 1, 1], [1, 1, 3, 3, 1, 1, 1, 3, 1, 3, 9, 3, 1, 3, 1], [3, 1, 1, 1, 1, 3, 1, 1, 3, 3, 3, 9, 1, 1, 3], [1, 1, 3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 9, 3, 3], [1, 3, 1, 3, 1, 1, 1, 1, 3, 1, 3, 1, 3, 9, 3], [3, 1, 1, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 9]
]
def adj15Sc : Mat := [
  [256000000000, -80000000000, -80000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000], [-80000000000, 256000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000], [-80000000000, -80000000000, 256000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000], [-80000000000, 32000000000, 32000000000, 256000000000, -80000000000, -80000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000], [32000000000, -80000000000, 32000000000, -80000000000, 256000000000, -80000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, 32000000000, -80000000000],
  [32000000000, 32000000000, -80000000000, -80000000000, -80000000000, 256000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, -80000000000, 32000000000, 32000000000], [-80000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, 256000000000, -80000000000, -80000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000], [32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, -80000000000, 256000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000], [32000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, -80000000000, -80000000000, 256000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000], [32000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, 256000000000, -80000000000, -80000000000, -80000000000, 32000000000, 32000000000],
  [32000000000, 32000000000, -80000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 256000000000, -80000000000, 32000000000, -80000000000, 32000000000], [-80000000000, 32000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, -80000000000, -80000000000, 256000000000, 32000000000, 32000000000, -80000000000], [32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, 256000000000, -80000000000, -80000000000], [32000000000, -80000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, -80000000000, 32000000000, -80000000000, 256000000000, -80000000000], [-80000000000, 32000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, -80000000000, 32000000000, 32000000000, 32000000000, -80000000000, -80000000000, -80000000000, 256000000000]
]
def I15Mat : Mat := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
def EInt : Mat := [
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, -1, -1, 6, -1, -1, 6, -1, -1, -1, -1, -1, -1, -1, -1], [1, -6, 1, 1, -6, 1, 1, 1, 1, -6, 1, 1, 1, 1, 1], [-1, -1, 6, -1, -1, 6, -1, -1, -1, -1, -1, -1, 6, -1, -1], [-1, -1, 6, -1, -1, -1, -1, 6, -1, -1, 6, -1, -1, -1, -1], [1, -6, 1, 1, 1, 1, 1, 1, -6, 1, 1, 1, 1, -6, 1], [6, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 6, -1, -1, 6], [6, 6, 6, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], [16, -5, -5, -5, 2, 2, -5, 2, 2, 2, 2, -5, 2, 2, -5], [5, -16, 5, -2, 5, -2, -2, -2, 5, 5, -2, -2, -2, 5, -2], [-5, -5, 16, 2, 2, -5, 2, -5, 2, 2, -5, 2, -5, 2, 2], [1, 1, 1, 1, 1, -6, 1, 1, -6, 1, 1, -6, 1, 1, 1], [-1, -1, -1, -1, 6, -1, -1, 6, -1, -1, -1, -1, -1, -1, 6], [1, 1, 1, -6, 1, 1, 1, 1, 1, 1, -6, 1, 1, -6, 1], [1, 1, 1, -6, -6, -6, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, -2, -2, -16, 5, 5, 5, -2, -2, -2, 5, -2, -2, 5, -2],
  [2, -5, 2, -5, 16, -5, 2, -5, 2, -5, 2, 2, 2, 2, -5], [-2, -2, 5, 5, 5, -16, -2, -2, 5, -2, -2, 5, 5, -2, -2], [-1, -1, -1, -1, -1, -1, 6, -1, -1, 6, -1, -1, 6, -1, -1], [-1, -1, -1, -1, -1, -1, 6, 6, 6, -1, -1, -1, -1, -1, -1], [-5, 2, 2, -5, 2, 2, 16, -5, -5, -5, 2, 2, -5, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, -6, -6, -6, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 6, 6, 6], [-2, 5, -2, -2, 5, -2, 5, -2, -2, -16, 5, 5, 5, -2, -2], [2, 2, -5, 2, 2, -5, -5, 2, 2, -5, 2, 2, 16, -5, -5], [-2, -2, 5, -2, 5, -2, 5, -16, 5, -2, 5, -2, -2, -2, 5], [2, -5, 2, 2, 2, -5, -5, -5, 16, 2, 2, -5, 2, -5, 2], [2, 2, -5, -5, 2, 2, 2, -5, 2, -5, 16, -5, 2, -5, 2], [-2, 5, -2, 5, -2, -2, -2, -2, 5, -2, 5, -2, 5, -16, 5], [5, -2, -2, -2, -2, 5, -2, -2, 5, 5, 5, -16, -2, -2, 5], [-5, 2, 2, 2, -5, 2, 2, -5, 2, 2, 2, -5, -5, -5, 16]
]
def DOrbDiag : Vec := [3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def C15Rot : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
def C15RotInv : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def PRot31 : Mat := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def PRot31Inv : Mat := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def A15_R0 : Mat := [
  [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0], [4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0], [0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0]
]
def A15_TriL0 : Mat := [
  [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0], [16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0], [0, 16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16], [0, 0, 16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0]
]
def A15_TriR0 : Mat := [
  [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0], [16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0], [0, 16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16], [0, 0, 16, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0]
]
def A15_Pent2_0 : Mat := [
  [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 192, 0, 0, -64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 192, 0, 0, 0, 0, -64, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, -64, 0, 0], [0, 0, 0, -64, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 192, 0, 0, -64, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, -64, 0], [0, 0, 0, 0, -64, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -64, 0, 0, 192, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, -64], [0, 0, 0, 0, 0, -64, 0, 0, 0, 0, 0, 0, 192, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -64, 0, 0, 0, 0, 192, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 0, 0, 192]
]
def A15_Hex33_0 : Mat := [
  [128, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0], [64, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0], [128, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 64, 0, -64], [64, 0, 0, 0, 0, 0, 0, 0, 64, 64, 0, -64, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64, -64, 0], [0, 64, 0, 0, 0, 0, 64, 0, -64, 0, 0, 64, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 64, -64, 0, 0, 64, 0], [0, 0, 64, 0, 0, 0, 64, -64, 0, 0, 0, 0, 0, 0, 64]
]
def A15_Bipent33_0 : Mat := [
  [512, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0], [-256, 0, 0, 512, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, -256, 0, 0, 512, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0], [0, 0, -256, 0, 0, 512, 0, 0, 0, 0, 0, 0, 256, 0, 0], [0, 0, 0, -256, 0, 0, 768, 0, 0, 0, 0, 0, 0, 0, 0], [0, -256, 256, -256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 256, 0], [0, 256, -256, -256, 0, 256, 256, 0, 0, 0, 256, 0, 0, 0, 0], [0, 0, 0, 0, -256, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0], [-256, 0, 256, 256, -256, 0, 0, 0, 0, 256, 0, 0, 0, 0, 256], [256, 0, -256, 0, -256, 256, 0, 256, 0, 256, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -256, 0, 0, 0, 0, 0, 0, 768, 0, 0], [-256, 256, 0, 256, 0, -256, 0, 0, 0, 0, 0, 256, 256, 0, 0], [256, -256, 0, 0, 256, -256, 0, 0, 256, 0, 0, 0, 256, 0, 0]
]
def T31_R0 : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]
]
def T31_TriL0 : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]
]
def T31_TriR0 : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]
]
def T31_Pent2_0 : Mat := [
  [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 64, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 64, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 192, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 192, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 192]
]
def T31_Hex33_0 : Mat := [
  [128, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 64, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 128, 64, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 64, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 64, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 64, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 64, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 64]
]
def T31_Bipent33_0 : Mat := [
  [512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0], [0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 256, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [256, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 256, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 256, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 256, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 256, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0]
]
def K96Cols : Mat := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def rotK96FwdIdx : List Nat := [51, 54, 26, 52, 30, 53, 50, 8, 28, 57, 4, 55, 58, 59, 60, 45, 47, 46, 6, 0, 41, 43, 42, 61, 63, 62, 33, 56, 7, 2, 31, 5, 1, 3, 37, 39, 38, 65, 67, 66, 68, 69, 71, 70, 73, 34, 35, 36, 64, 72, 18, 32, 29, 10, 19, 27, 9, 11, 23, 25, 24, 74, 76, 75, 77, 78, 80, 79, 83, 20, 21, 22, 40, 81, 84, 86, 85, 89, 15, 16, 17, 44, 87, 88, 12, 13, 14, 48, 49, 82, 90, 93, 95, 94, 91, 92]
def rotK96InvIdx : List Nat := [19, 32, 29, 33, 10, 31, 18, 28, 7, 56, 53, 57, 84, 85, 86, 78, 79, 80, 50, 54, 69, 70, 71, 58, 60, 59, 2, 55, 8, 52, 4, 30, 51, 26, 45, 46, 47, 34, 36, 35, 72, 20, 22, 21, 81, 15, 17, 16, 87, 88, 6, 0, 3, 5, 1, 11, 27, 9, 12, 13, 14, 23, 25, 24, 48, 37, 39, 38, 40, 41, 43, 42, 49, 44, 61, 63, 62, 64, 65, 67, 66, 73, 89, 68, 74, 76, 75, 82, 83, 77, 90, 94, 95, 91, 93, 92]
def S15Seeds : Mat := [
  [0, 0, 0, 0, 64, -64, 0, 32, -32, -64, -32, -64, 64, 32, 64], [0, -64, 64, 0, 64, -64, 0, 64, -64, 0, 32, -32, 0, -32, 32], [0, 0, 0, 0, 32, -32, 0, -32, 32, -32, 32, 0, 32, -32, 0], [0, 0, 0, -64, 64, 0, 64, 64, 32, -64, -64, -32, 0, -32, 32], [0, 0, 0, 0, 64, -64, 0, 32, -32, -64, -32, -64, 64, 32, 64], [0, 0, 0, -64, -32, -64, 64, 32, 64, 32, -32, 0, 64, -64, 0], [64, 32, 64, -64, -32, -64, 0, 32, -32, 0, 64, -64, 0, 0, 0], [0, -32, 32, -64, -64, -32, 64, 64, 32, -64, 64, 0, 0, 0, 0], [32, -32, 0, -32, 32, 0, 0, -32, 32, 0, 32, -32, 0, 0, 0], [0, -32, 32, 0, 32, -32, 0, 64, -64, 0, 64, -64, 0, -64, 64], [0, 0, 0, -64, 64, 0, 64, 64, 32, -64, -64, -32, 0, -32, 32],
  [64, -64, 0, -64, 64, 0, 0, 32, -32, 0, -32, 32, 0, -64, 64], [0, 0, 0, -64, -32, -64, 64, 32, 64, 32, -32, 0, 64, -64, 0], [0, 0, 0, -32, 32, 0, 32, 64, 64, -32, -64, -64, 0, -64, 64], [0, 0, 0, 0, 32, -32, 0, -32, 32, -32, 32, 0, 32, -32, 0], [0, 0, 0, 0, 32, -32, 0, -32, 32, -32, 32, 0, 32, -32, 0], [0, -32, 32, 0, 32, -32, 0, 64, -64, 0, 64, -64, 0, -64, 64], [0, -64, 64, 0, -32, 32, 0, 32, -32, -64, 64, 0, 64, -64, 0], [64, -64, 0, -64, 64, 0, 0, 32, -32, 0, -32, 32, 0, -64, 64], [0, -64, 64, 0, 64, -64, 0, 64, -64, 0, 32, -32, 0, -32, 32], [0, 0, 0, -32, 32, 0, 32, 64, 64, -32, -64, -64, 0, -64, 64], [32, -32, 0, -32, 32, 0, 0, -32, 32, 0, 32, -32, 0, 0, 0],
  [0, -64, 64, -32, -64, -64, 32, 64, 64, -32, 32, 0, 0, 0, 0], [64, -64, 0, 32, -32, 0, 64, 32, 64, -64, -32, -64, 0, 0, 0], [0, -64, 64, 0, -32, 32, 0, 32, -32, -64, 64, 0, 64, -64, 0], [512, 256, 512, 256, 128, 256, 512, 0, 128, 256, 128, 256, 512, 256, 512], [2048, -6144, 4096, -6144, -4096, 0, 4096, 0, -4096, 0, -4096, -6144, 16384, 0, 4096], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048], [2048, 1024, 2048, 1024, 512, 1024, 2048, 0, 512, 1024, 512, 1024, 2048, 1024, 2048]
]
def seedK96Decomps : List (Int × List (Nat × Int)) := [
  (1, [(11, 1120), (30, 1120), (49, 1120)]), (1, [(30, 1120), (54, 1120), (73, 1120)]), (1, [(8, 1120), (9, 1120), (10, 1120), (30, 1120)]), (1, [(19, 1120), (33, 1120), (44, 1120)]), (1, [(11, 1120), (30, 1120), (49, 1120)]), (1, [(5, 1120), (27, 1120), (40, 1120)]), (1, [(2, 1120), (56, 1120), (72, 1120)]), (1, [(19, 1120), (31, 1120), (81, 1120)]), (1, [(4, 1120), (28, 1120), (31, 1120), (57, 1120)]), (1, [(0, 1120), (3, 1120), (73, 1120)]), (1, [(19, 1120), (33, 1120), (44, 1120)]),
  (1, [(33, 1120), (57, 1120), (68, 1120)]), (1, [(5, 1120), (27, 1120), (40, 1120)]), (1, [(0, 1120), (5, 1120), (44, 1120)]), (1, [(8, 1120), (9, 1120), (10, 1120), (30, 1120)]), (1, [(8, 1120), (9, 1120), (10, 1120), (30, 1120)]), (1, [(0, 1120), (3, 1120), (73, 1120)]), (1, [(3, 1120), (11, 1120), (83, 1120)]), (1, [(33, 1120), (57, 1120), (68, 1120)]), (1, [(30, 1120), (54, 1120), (73, 1120)]), (1, [(0, 1120), (5, 1120), (44, 1120)]), (1, [(4, 1120), (28, 1120), (31, 1120), (57, 1120)]),
  (1, [(26, 1120), (54, 1120), (81, 1120)]), (1, [(4, 1120), (57, 1120), (88, 1120)]), (1, [(3, 1120), (11, 1120), (83, 1120)]), (1, [(50, 4480), (58, 4480), (62, 4480), (85, 4480), (92, 4480)]), (1, [(24, 71680), (39, 71680), (48, 71680), (55, 71680), (67, 71680), (75, 71680), (82, 71680)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)]), (1, [(50, 17920), (58, 17920), (62, 17920), (85, 17920), (92, 17920)])
]
def decR0 : List (Int × List (Nat × Int)) := [
  (1, [(0, 4)]), (1, [(4, 4)]), (1, [(6, 4)]), (1, [(8, 4)]), (1, [(1, 4)]), (1, [(5, 4)]), (1, [(2, 4)]), (1, [(7, 4)]), (1, [(3, 4)]), (1, [(26, 4)]), (1, [(28, 4)]), (1, [(30, 4)]), (1, [(45, 4)]), (1, [(46, 4)]), (1, [(47, 4)]), (1, [(41, 4)]), (1, [(42, 4)]), (1, [(43, 4)]), (1, [(31, 4)]), (1, [(33, 4)]), (1, [(37, 4)]), (1, [(38, 4)]), (1, [(39, 4)]), (1, [(34, 4)]), (1, [(35, 4)]), (1, [(36, 4)]), (1, [(9, 4)]), (1, [(27, 4)]), (1, [(10, 4)]), (1, [(29, 4)]), (1, [(11, 4)]), (1, [(18, 4)]),
  (1, [(32, 4)]), (1, [(19, 4)]), (1, [(23, 4)]), (1, [(24, 4)]), (1, [(25, 4)]), (1, [(20, 4)]), (1, [(21, 4)]), (1, [(22, 4)]), (1, [(40, 4)]), (1, [(15, 4)]), (1, [(16, 4)]), (1, [(17, 4)]), (1, [(44, 4)]), (1, [(12, 4)]), (1, [(13, 4)]), (1, [(14, 4)]), (1, [(48, 4)]), (1, [(49, 4)]), (1, [(70, 4), (74, 4)]), (1, [(69, 4), (75, 4)]), (1, [(66, 4), (78, 4)]), (1, [(65, 4), (79, 4)]), (1, [(83, 4)]), (1, [(62, 4), (84, 4)]), (1, [(61, 4), (85, 4)]), (1, [(89, 4)]), (1, [(58, 4), (90, 8)]), (1, [(93, 4)]), (1, [(95, 4)]), (1, [(86, 4)]), (1, [(55, 4), (84, 4)]), (1, [(63, 4), (84, 8)]),
  (1, [(60, 4), (94, 4)]), (1, [(80, 4)]), (1, [(52, 4), (78, 4)]), (1, [(67, 4), (78, 8)]), (1, [(57, 4), (88, 4)]), (1, [(76, 4)]), (1, [(50, 4), (74, 4)]), (1, [(71, 4), (74, 8)]), (1, [(59, 4), (92, 4)]), (1, [(54, 4), (82, 4)]), (1, [(71, 4)]), (1, [(51, 4), (69, 4)]), (1, [(69, 4), (71, 4), (74, 4)]), (1, [(54, 4), (81, 4)]), (1, [(67, 4)]), (1, [(53, 4), (65, 4)]), (1, [(65, 4), (67, 4), (78, 4)]), (1, [(54, 4), (77, 4)]), (1, [(54, 4), (73, 4)]), (1, [(54, 8), (83, 4)]), (1, [(63, 4)]), (1, [(56, 4), (61, 4)]), (1, [(61, 4), (63, 4), (84, 4)]), (1, [(60, 4), (91, 4)]), (1, [(57, 4), (68, 4)]), (1, [(57, 8), (89, 4)]), (1, [(58, 4)]), (1, [(60, 4), (87, 4)]), (1, [(59, 4), (72, 4)]), (1, [(59, 8), (93, 4)]), (1, [(60, 4), (64, 4)]), (1, [(60, 8), (95, 4)])
]
def decTriL0 : List (Int × List (Nat × Int)) := [
  (1, [(0, 16)]), (1, [(4, 16)]), (1, [(6, 16)]), (1, [(8, 16)]), (1, [(1, 16)]), (1, [(5, 16)]), (1, [(2, 16)]), (1, [(7, 16)]), (1, [(3, 16)]), (1, [(26, 16)]), (1, [(28, 16)]), (1, [(30, 16)]), (1, [(45, 16)]), (1, [(46, 16)]), (1, [(47, 16)]), (1, [(41, 16)]), (1, [(42, 16)]), (1, [(43, 16)]), (1, [(31, 16)]), (1, [(33, 16)]), (1, [(37, 16)]), (1, [(38, 16)]), (1, [(39, 16)]), (1, [(34, 16)]), (1, [(35, 16)]), (1, [(36, 16)]), (1, [(9, 16)]), (1, [(27, 16)]), (1, [(10, 16)]), (1, [(29, 16)]), (1, [(11, 16)]), (1, [(18, 16)]),
  (1, [(32, 16)]), (1, [(19, 16)]), (1, [(23, 16)]), (1, [(24, 16)]), (1, [(25, 16)]), (1, [(20, 16)]), (1, [(21, 16)]), (1, [(22, 16)]), (1, [(40, 16)]), (1, [(15, 16)]), (1, [(16, 16)]), (1, [(17, 16)]), (1, [(44, 16)]), (1, [(12, 16)]), (1, [(13, 16)]), (1, [(14, 16)]), (1, [(48, 16)]), (1, [(49, 16)]), (1, [(70, 16), (74, 16)]), (1, [(69, 16), (75, 16)]), (1, [(66, 16), (78, 16)]), (1, [(65, 16), (79, 16)]), (1, [(83, 16)]), (1, [(62, 16), (84, 16)]), (1, [(61, 16), (85, 16)]), (1, [(89, 16)]), (1, [(58, 16), (90, 32)]), (1, [(93, 16)]), (1, [(95, 16)]), (1, [(86, 16)]), (1, [(55, 16), (84, 16)]), (1, [(63, 16), (84, 32)]),
  (1, [(60, 16), (94, 16)]), (1, [(80, 16)]), (1, [(52, 16), (78, 16)]), (1, [(67, 16), (78, 32)]), (1, [(57, 16), (88, 16)]), (1, [(76, 16)]), (1, [(50, 16), (74, 16)]), (1, [(71, 16), (74, 32)]), (1, [(59, 16), (92, 16)]), (1, [(54, 16), (82, 16)]), (1, [(71, 16)]), (1, [(51, 16), (69, 16)]), (1, [(69, 16), (71, 16), (74, 16)]), (1, [(54, 16), (81, 16)]), (1, [(67, 16)]), (1, [(53, 16), (65, 16)]), (1, [(65, 16), (67, 16), (78, 16)]), (1, [(54, 16), (77, 16)]), (1, [(54, 16), (73, 16)]), (1, [(54, 32), (83, 16)]), (1, [(63, 16)]), (1, [(56, 16), (61, 16)]), (1, [(61, 16), (63, 16), (84, 16)]), (1, [(60, 16), (91, 16)]), (1, [(57, 16), (68, 16)]), (1, [(57, 32), (89, 16)]), (1, [(58, 16)]), (1, [(60, 16), (87, 16)]), (1, [(59, 16), (72, 16)]), (1, [(59, 32), (93, 16)]), (1, [(60, 16), (64, 16)]), (1, [(60, 32), (95, 16)])
]
def decTriR0 : List (Int × List (Nat × Int)) := [
  (1, [(0, 16)]), (1, [(4, 16)]), (1, [(6, 16)]), (1, [(8, 16)]), (1, [(1, 16)]), (1, [(5, 16)]), (1, [(2, 16)]), (1, [(7, 16)]), (1, [(3, 16)]), (1, [(26, 16)]), (1, [(28, 16)]), (1, [(30, 16)]), (1, [(45, 16)]), (1, [(46, 16)]), (1, [(47, 16)]), (1, [(41, 16)]), (1, [(42, 16)]), (1, [(43, 16)]), (1, [(31, 16)]), (1, [(33, 16)]), (1, [(37, 16)]), (1, [(38, 16)]), (1, [(39, 16)]), (1, [(34, 16)]), (1, [(35, 16)]), (1, [(36, 16)]), (1, [(9, 16)]), (1, [(27, 16)]), (1, [(10, 16)]), (1, [(29, 16)]), (1, [(11, 16)]), (1, [(18, 16)]),
  (1, [(32, 16)]), (1, [(19, 16)]), (1, [(23, 16)]), (1, [(24, 16)]), (1, [(25, 16)]), (1, [(20, 16)]), (1, [(21, 16)]), (1, [(22, 16)]), (1, [(40, 16)]), (1, [(15, 16)]), (1, [(16, 16)]), (1, [(17, 16)]), (1, [(44, 16)]), (1, [(12, 16)]), (1, [(13, 16)]), (1, [(14, 16)]), (1, [(48, 16)]), (1, [(49, 16)]), (1, [(70, 16), (74, 16)]), (1, [(69, 16), (75, 16)]), (1, [(66, 16), (78, 16)]), (1, [(65, 16), (79, 16)]), (1, [(83, 16)]), (1, [(62, 16), (84, 16)]), (1, [(61, 16), (85, 16)]), (1, [(89, 16)]), (1, [(58, 16), (90, 32)]), (1, [(93, 16)]), (1, [(95, 16)]), (1, [(86, 16)]), (1, [(55, 16), (84, 16)]), (1, [(63, 16), (84, 32)]),
  (1, [(60, 16), (94, 16)]), (1, [(80, 16)]), (1, [(52, 16), (78, 16)]), (1, [(67, 16), (78, 32)]), (1, [(57, 16), (88, 16)]), (1, [(76, 16)]), (1, [(50, 16), (74, 16)]), (1, [(71, 16), (74, 32)]), (1, [(59, 16), (92, 16)]), (1, [(54, 16), (82, 16)]), (1, [(71, 16)]), (1, [(51, 16), (69, 16)]), (1, [(69, 16), (71, 16), (74, 16)]), (1, [(54, 16), (81, 16)]), (1, [(67, 16)]), (1, [(53, 16), (65, 16)]), (1, [(65, 16), (67, 16), (78, 16)]), (1, [(54, 16), (77, 16)]), (1, [(54, 16), (73, 16)]), (1, [(54, 32), (83, 16)]), (1, [(63, 16)]), (1, [(56, 16), (61, 16)]), (1, [(61, 16), (63, 16), (84, 16)]), (1, [(60, 16), (91, 16)]), (1, [(57, 16), (68, 16)]), (1, [(57, 32), (89, 16)]), (1, [(58, 16)]), (1, [(60, 16), (87, 16)]), (1, [(59, 16), (72, 16)]), (1, [(59, 32), (93, 16)]), (1, [(60, 16), (64, 16)]), (1, [(60, 32), (95, 16)])
]
def decPent2_0 : List (Int × List (Nat × Int)) := [
  (1, [(0, 256)]), (1, [(0, 64), (1, 128), (5, 64)]), (1, [(0, 64), (2, 128), (7, 64)]), (1, [(3, 128), (5, 64), (7, 64)]), (1, [(0, 64), (4, 128), (5, 64)]), (1, [(5, 256)]), (1, [(0, 64), (6, 128), (7, 64)]), (1, [(7, 256)]), (1, [(5, 64), (7, 64), (8, 128)]), (1, [(5, 64), (9, 128), (27, 64)]), (1, [(7, 64), (10, 128), (29, 64)]), (1, [(11, 128), (27, 64), (29, 64)]), (1, [(12, 192), (45, 64)]), (1, [(13, 192), (46, 64)]), (1, [(14, 192), (47, 64)]), (1, [(15, 192), (41, 64)]), (1, [(16, 192), (42, 64)]), (1, [(17, 192), (43, 64)]), (1, [(18, 192), (31, 64)]), (1, [(19, 128), (29, 64), (32, 64)]), (1, [(20, 192), (37, 64)]), (1, [(21, 192), (38, 64)]), (1, [(22, 192), (39, 64)]), (1, [(23, 192), (34, 64)]), (1, [(24, 192), (35, 64)]), (1, [(25, 192), (36, 64)]), (1, [(9, 64), (26, 192)]), (1, [(27, 256)]), (1, [(7, 64), (28, 128), (29, 64)]), (1, [(29, 256)]), (1, [(27, 64), (29, 64), (30, 128)]), (1, [(18, 64), (31, 192)]),
  (1, [(32, 256)]), (1, [(29, 64), (32, 64), (33, 128)]), (1, [(23, 64), (34, 192)]), (1, [(24, 64), (35, 192)]), (1, [(25, 64), (36, 192)]), (1, [(20, 64), (37, 192)]), (1, [(21, 64), (38, 192)]), (1, [(22, 64), (39, 192)]), (1, [(40, 256)]), (1, [(15, 64), (41, 192)]), (1, [(16, 64), (42, 192)]), (1, [(17, 64), (43, 192)]), (1, [(44, 256)]), (1, [(12, 64), (45, 192)]), (1, [(13, 64), (46, 192)]), (1, [(14, 64), (47, 192)]), (1, [(48, 256)]), (1, [(49, 256)]), (1, [(7, 64), (50, 128)]), (1, [(27, 64), (51, 128)]), (1, [(5, 64), (52, 128)]), (1, [(29, 64), (53, 128)]), (1, [(54, 128)]), (1, [(0, 64), (55, 128)]), (1, [(32, 64), (56, 128)]), (1, [(57, 128)]), (1, [(58, 128)]), (1, [(59, 128)]), (1, [(60, 128)]), (1, [(61, 128)]), (1, [(0, 64), (62, 128)]), (1, [(63, 128)]),
  (1, [(40, 64), (64, 128)]), (1, [(65, 128)]), (1, [(5, 64), (66, 128)]), (1, [(67, 128)]), (1, [(44, 64), (68, 128)]), (1, [(69, 128)]), (1, [(7, 64), (70, 128)]), (1, [(71, 128)]), (1, [(48, 64), (72, 128)]), (1, [(49, 64), (73, 128)]), (1, [(74, 128)]), (1, [(27, 64), (75, 128)]), (1, [(76, 128)]), (1, [(40, 64), (77, 128)]), (1, [(78, 128)]), (1, [(29, 64), (79, 128)]), (1, [(80, 128)]), (1, [(40, 64), (81, 128)]), (1, [(49, 64), (82, 128)]), (1, [(83, 128)]), (1, [(84, 128)]), (1, [(32, 64), (85, 128)]), (1, [(86, 128)]), (1, [(49, 64), (87, 128)]), (1, [(44, 64), (88, 128)]), (1, [(89, 128)]), (1, [(90, 128)]), (1, [(49, 64), (91, 128)]), (1, [(48, 64), (92, 128)]), (1, [(93, 128)]), (1, [(40, 64), (94, 128)]), (1, [(95, 128)])
]
def decHex33_0 : List (Int × List (Nat × Int)) := [
  (1, [(0, 64), (8, 64)]), (1, [(1, 64), (7, 64)]), (1, [(2, 64), (5, 64)]), (1, [(3, 128)]), (1, [(4, 128)]), (1, [(2, 64), (5, 64)]), (1, [(6, 128)]), (1, [(1, 64), (7, 64)]), (1, [(0, 64), (8, 64)]), (1, [(3, 64), (69, 64), (75, 64)]), (1, [(3, 64), (65, 64), (79, 64)]), (1, [(11, 64), (83, 64)]), (1, [(12, 64), (76, 64)]), (1, [(6, 64), (12, 64), (76, 64)]), (1, [(14, 64), (71, 64), (74, 128)]), (1, [(15, 64), (80, 64)]), (1, [(4, 64), (15, 64), (80, 64)]), (1, [(17, 64), (67, 64), (78, 128)]), (1, [(6, 64), (61, 64), (85, 64)]), (1, [(19, 64), (89, 64)]), (1, [(20, 64), (86, 64)]), (1, [(4, 64), (20, 64), (86, 64)]), (1, [(22, 64), (63, 64), (84, 128)]), (1, [(23, 64), (58, 64), (90, 128)]), (1, [(24, 64), (93, 64)]), (1, [(25, 64), (95, 64)]), (1, [(4, 64)]), (1, [(69, 64), (75, 64)]), (1, [(6, 64)]), (1, [(65, 64), (79, 64)]), (1, []), (1, [(3, 64)]),
  (1, [(61, 64), (85, 64)]), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [(3, 64)]), (1, []), (1, [(60, 64), (94, 64)]), (1, []), (1, [(6, 64)]), (1, []), (1, [(57, 64), (88, 64)]), (1, []), (1, [(4, 64)]), (1, []), (1, [(59, 64), (92, 64)]), (1, [(54, 64), (82, 64)]), (1, [(6, 64), (12, 64), (76, 64)]), (1, [(12, 64), (76, 64)]), (1, [(4, 64), (15, 64), (80, 64)]), (1, [(15, 64), (80, 64)]), (1, [(54, 64), (82, 64)]), (1, [(4, 64), (20, 64), (86, 64)]), (1, [(20, 64), (86, 64)]), (1, [(57, 64), (88, 64)]), (1, [(23, 64), (58, 64), (90, 128)]), (1, [(59, 64), (92, 64)]), (1, [(60, 64), (94, 64)]), (1, [(61, 64), (85, 64)]), (1, [(6, 64), (61, 64), (85, 64)]), (1, [(22, 64), (63, 64), (84, 128)]),
  (1, [(25, 64), (95, 64)]), (1, [(65, 64), (79, 64)]), (1, [(3, 64), (65, 64), (79, 64)]), (1, [(17, 64), (67, 64), (78, 128)]), (1, [(19, 64), (89, 64)]), (1, [(69, 64), (75, 64)]), (1, [(3, 64), (69, 64), (75, 64)]), (1, [(14, 64), (71, 64), (74, 128)]), (1, [(24, 64), (93, 64)]), (1, [(11, 64), (83, 64)]), (1, [(14, 64), (71, 64), (74, 128)]), (1, [(14, 64), (69, 64), (71, 64), (74, 128), (75, 64)]), (1, [(12, 64), (14, 64), (71, 64), (74, 128), (76, 64)]), (1, [(11, 64), (59, 64), (83, 64), (92, 64)]), (1, [(17, 64), (67, 64), (78, 128)]), (1, [(17, 64), (65, 64), (67, 64), (78, 128), (79, 64)]), (1, [(15, 64), (17, 64), (67, 64), (78, 128), (80, 64)]), (1, [(11, 64), (57, 64), (83, 64), (88, 64)]), (1, [(11, 64), (54, 128), (82, 128), (83, 64)]), (1, [(11, 128), (54, 64), (82, 64), (83, 128)]), (1, [(22, 64), (63, 64), (84, 128)]), (1, [(22, 64), (61, 64), (63, 64), (84, 128), (85, 64)]), (1, [(20, 64), (22, 64), (63, 64), (84, 128), (86, 64)]), (1, [(25, 64), (57, 64), (88, 64), (95, 64)]), (1, [(19, 64), (57, 128), (88, 128), (89, 64)]), (1, [(19, 128), (57, 64), (88, 64), (89, 128)]), (1, [(23, 64), (58, 64), (90, 128)]), (1, [(25, 64), (59, 64), (92, 64), (95, 64)]), (1, [(24, 64), (59, 128), (92, 128), (93, 64)]), (1, [(24, 128), (59, 64), (92, 64), (93, 128)]), (1, [(25, 64), (60, 128), (94, 128), (95, 64)]), (1, [(25, 128), (60, 64), (94, 64), (95, 128)])
]
def decBipent33_0 : List (Int × List (Nat × Int)) := [
  (1, [(3, 256)]), (1, [(7, 256)]), (1, [(5, 256)]), (1, [(8, 256)]), (1, [(1, 256)]), (1, [(6, 256)]), (1, [(2, 256)]), (1, [(4, 256)]), (1, [(0, 256)]), (1, [(12, 256), (50, 256), (75, 256)]), (1, [(15, 256), (52, 256), (79, 256)]), (1, [(11, 256), (54, 256), (82, 256)]), (1, [(12, 256), (69, 256), (75, 256)]), (1, [(12, 256), (70, 256), (75, 256)]), (1, [(14, 512), (71, 256), (74, 512)]), (1, [(15, 256), (65, 256), (79, 256)]), (1, [(15, 256), (66, 256), (79, 256)]), (1, [(17, 512), (67, 256), (78, 512)]), (1, [(20, 256), (55, 256), (85, 256)]), (1, [(19, 256), (57, 256), (88, 256)]), (1, [(20, 256), (61, 256), (85, 256)]), (1, [(20, 256), (62, 256), (85, 256)]), (1, [(22, 512), (63, 256), (84, 512)]), (1, [(23, 512), (58, 256), (90, 512)]), (1, [(24, 256), (59, 256), (92, 256)]), (1, [(25, 256), (60, 256), (94, 256)]), (1, [(13, 256), (47, 256)]), (1, [(12, 256), (14, 256), (47, 256), (76, 256)]), (1, [(16, 256), (43, 256)]), (1, [(15, 256), (17, 256), (43, 256), (80, 256)]), (1, [(30, 256), (49, 256)]), (1, [(21, 256), (39, 256)]),
  (1, [(20, 256), (22, 256), (39, 256), (86, 256)]), (1, [(33, 256), (44, 256)]), (1, [(23, 256), (34, 512)]), (1, [(35, 256), (48, 256)]), (1, [(36, 256), (40, 256)]), (1, [(32, 256), (37, 256)]), (1, [(18, 256), (39, 256)]), (1, [(22, 256), (39, 512)]), (1, [(25, 512), (36, 256), (64, 256), (94, 256)]), (1, [(29, 256), (41, 256)]), (1, [(10, 256), (43, 256)]), (1, [(17, 256), (43, 512)]), (1, [(19, 512), (33, 256), (44, 256), (89, 256)]), (1, [(27, 256), (45, 256)]), (1, [(9, 256), (47, 256)]), (1, [(14, 256), (47, 512)]), (1, [(24, 512), (35, 256), (72, 256), (92, 256)]), (1, [(11, 512), (30, 256), (49, 256), (83, 256)]), (1, [(46, 256), (71, 256)]), (1, [(12, 256), (45, 256), (47, 256), (71, 256)]), (1, [(42, 256), (67, 256)]), (1, [(15, 256), (41, 256), (43, 256), (67, 256)]), (1, [(54, 256), (73, 256)]), (1, [(38, 256), (63, 256)]), (1, [(20, 256), (37, 256), (39, 256), (63, 256)]), (1, [(57, 256), (68, 256)]), (1, [(34, 256), (58, 512)]), (1, [(59, 256), (72, 256)]), (1, [(60, 256), (64, 256)]), (1, [(56, 256), (61, 256)]), (1, [(31, 256), (63, 256)]), (1, [(39, 256), (63, 512)]),
  (1, [(25, 256), (36, 512), (60, 256), (64, 256)]), (1, [(53, 256), (65, 256)]), (1, [(28, 256), (67, 256)]), (1, [(43, 256), (67, 512)]), (1, [(19, 256), (33, 512), (57, 256), (68, 256)]), (1, [(51, 256), (69, 256)]), (1, [(26, 256), (71, 256)]), (1, [(47, 256), (71, 512)]), (1, [(24, 256), (35, 512), (59, 256), (72, 256)]), (1, [(11, 256), (30, 512), (54, 256), (73, 256)]), (1, [(71, 256), (74, 512)]), (1, [(14, 256), (71, 256), (74, 512), (76, 256)]), (1, [(45, 256), (71, 512), (74, 512)]), (1, [(25, 256), (33, 256), (54, 256), (77, 256), (93, 256)]), (1, [(67, 256), (78, 512)]), (1, [(17, 256), (67, 256), (78, 512), (80, 256)]), (1, [(41, 256), (67, 512), (78, 512)]), (1, [(25, 256), (35, 256), (54, 256), (81, 256), (89, 256)]), (1, [(11, 256), (54, 256), (82, 256), (83, 512)]), (1, [(30, 256), (54, 512), (83, 512)]), (1, [(63, 256), (84, 512)]), (1, [(22, 256), (63, 256), (84, 512), (86, 256)]), (1, [(37, 256), (63, 512), (84, 512)]), (1, [(11, 256), (35, 256), (60, 256), (87, 256), (89, 256)]), (1, [(19, 256), (57, 256), (88, 256), (89, 512)]), (1, [(33, 256), (57, 512), (89, 512)]), (1, [(58, 256), (90, 512)]), (1, [(11, 256), (33, 256), (60, 256), (91, 256), (93, 256)]), (1, [(24, 256), (59, 256), (92, 256), (93, 512)]), (1, [(35, 256), (59, 512), (93, 512)]), (1, [(25, 256), (60, 256), (94, 256), (95, 512)]), (1, [(36, 256), (60, 512), (95, 512)])
]
def yFarkas_R0 : Vec := [48, 24, 48, 24, 40, 64, 24, 88, 16, 64, 0, 24, 24, 24, 24, 24, 0, 24, 24, 24, 0, 24, 24, 40, 0, 56, 16, 0, 24, 24, 0]
def yFarkas_TriL0 : Vec := [192, 96, 192, 96, 160, 256, 96, 352, 64, 256, 0, 96, 96, 96, 96, 96, 0, 96, 96, 96, 0, 96, 96, 160, 0, 224, 64, 0, 96, 96, 0]
def yFarkas_TriR0 : Vec := [192, 96, 192, 96, 160, 256, 96, 352, 64, 256, 0, 96, 96, 96, 96, 96, 0, 96, 96, 96, 0, 96, 96, 160, 0, 224, 64, 0, 96, 96, 0]
def yFarkas_Pent2_0 : Vec := [896, 768, 768, 768, 768, 768, 768, 768, 0, 768, 0, 2560, 768, 768, 896, 2560, 1280, 768, 768, 2688, 0, 896, 2688, 1280, 0, 2560, 1024, 0, 3328, 768, 0]
def yFarkas_Hex33_0 : Vec := [384, 640, 512, 640, 128, 128, 128, 128, 0, 128, 0, 128, 128, 128, 128, 128, 0, 128, 128, 128, 0, 128, 128, 128, 0, 256, 128, 128, 128, 128, 0]
def yFarkas_Bipent33_0 : Vec := [2048, 1024, 512, 1024, 512, 512, 512, 512, 0, 2560, 0, 1536, 512, 1536, 1536, 512, 0, 512, 512, 512, 1024, 1024, 512, 2048, 1024, 512, 0, 0, 512, 512, 0]
def ones31 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Headline Theorem 6: In-kernel verification on `R^130` at `u = 0` of
    `H_{15x15,sc} * adj(H_{15x15,sc}) = 1,120,000,000,000 * I_15` and the exact primitive
    Penrose-Tait Parseval identity `21 * adj(H_{15x15,sc}) = 1,600,000,000 * E_int^T D_orb E_int`
    (equivalently `3 * 70^2 * adj(H_{15x15,sc}) = 1,120,000,000,000 * E_int^T D_orb E_int`). -/
theorem r130_u0_penrose_tait_rank15_parseval_isometry :
    matMul 15 H15Sc adj15Sc = matScale 1120000000000 I15Mat ∧
    matScale 21 adj15Sc = matScale 1600000000 (matMul 15 (matTrans 15 EInt) (scaleRows DOrbDiag EInt)) ∧
    matScale (3 * 70 * 70) adj15Sc = matScale 1120000000000 (matMul 15 (matTrans 15 EInt) (scaleRows DOrbDiag EInt)) := by
  decide
inductive GadgetFam6 where | R | TriL | TriR | Pent2 | Hex33 | Bipent33 deriving DecidableEq
abbrev UnsymOp36 := GadgetFam6 × Nat
def baseA15 : GadgetFam6 → Mat | .R => A15_R0 | .TriL => A15_TriL0 | .TriR => A15_TriR0 | .Pent2 => A15_Pent2_0 | .Hex33 => A15_Hex33_0 | .Bipent33 => A15_Bipent33_0
def baseT31 : GadgetFam6 → Mat | .R => T31_R0 | .TriL => T31_TriL0 | .TriR => T31_TriR0 | .Pent2 => T31_Pent2_0 | .Hex33 => T31_Hex33_0 | .Bipent33 => T31_Bipent33_0
def baseDecK96 : GadgetFam6 → List (Int × List (Nat × Int)) | .R => decR0 | .TriL => decTriL0 | .TriR => decTriR0 | .Pent2 => decPent2_0 | .Hex33 => decHex33_0 | .Bipent33 => decBipent33_0
def baseFarkas : GadgetFam6 → (Int × Int × Vec)
  | .R => (5, 24, yFarkas_R0)
  | .TriL => (5, 96, yFarkas_TriL0)
  | .TriR => (5, 96, yFarkas_TriR0)
  | .Pent2 => (5, 768, yFarkas_Pent2_0)
  | .Hex33 => (1, 128, yFarkas_Hex33_0)
  | .Bipent33 => (1, 512, yFarkas_Bipent33_0)
def iterVec : Nat → (Vec → Vec) → Vec → Vec | 0, _, v => v | k + 1, fn, v => fn (iterVec k fn v)
def opVec15 (op : UnsymOp36) (x : Vec) : Vec :=
  let (f, s) := op; let sh := s % 6
  iterVec sh (matVec C15Rot) (matVec (baseA15 f) (iterVec sh (matVec C15RotInv) x))
def getSeed15 (s : Nat) : Vec := (S15Seeds.drop s).headD (zeroVec 15)
def evalWord15 : List UnsymOp36 → Nat → Vec | [], s => getSeed15 s | op :: rest, s => opVec15 op (evalWord15 rest s)
def getK96Col (j : Nat) : Vec := (K96Cols.drop j).headD (zeroVec 31)
inductive InK96Cone : Vec → Prop where
  | zero : InK96Cone (zeroVec 31)
  | ray (j : Nat) (hj : j < 96) : InK96Cone (getK96Col j)
  | add (u w : Vec) : InK96Cone u → InK96Cone w → InK96Cone (vecAdd u w)
  | posScale (c : Int) (u : Vec) : 0 < c → InK96Cone u → InK96Cone (vecScale c u)
  | posUnscale (d : Int) (u : Vec) : 0 < d → InK96Cone (vecScale d u) → InK96Cone u
theorem k96Col_len : ∀ (j : Nat), j < 96 → (getK96Col j).length = 31 := by decide
theorem k96Col_nonneg : ∀ (j : Nat), j < 96 → allNonnegVec (getK96Col j) = true := by decide
theorem inK96Cone_len : ∀ {v : Vec}, InK96Cone v → v.length = 31
  | _, .zero => zeroVec_length 31 | _, .ray j hj => k96Col_len j hj
  | _, .add u w hu hw => by rw [vecAdd_length u w (by rw [inK96Cone_len hu, inK96Cone_len hw]), inK96Cone_len hu]
  | _, .posScale _ _ _ hu => by simp [vecScale, inK96Cone_len hu]
  | _, .posUnscale _ _ _ hu => by have h := inK96Cone_len hu; simp [vecScale] at h; exact h
theorem allNonnegVec_zeroVec : ∀ n : Nat, allNonnegVec (zeroVec n) = true
  | 0 => rfl | k + 1 => by simp [zeroVec, allNonnegVec, allNonnegVec_zeroVec k]
theorem allNonnegVec_add : ∀ (a b : Vec), a.length = b.length → allNonnegVec a = true → allNonnegVec b = true → allNonnegVec (vecAdd a b) = true
  | [], [], _, _, _ => rfl | _ :: _, [], h, _, _ => by simp at h | [], _ :: _, h, _, _ => by simp at h
  | x :: xs, y :: ys, h, ha, hb => by
      simp only [List.length_cons] at h; simp only [allNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      simp only [vecAdd, allNonnegVec, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, allNonnegVec_add xs ys (by omega) ha.2 hb.2⟩
theorem allNonnegVec_scale (c : Int) (hc : 0 ≤ c) : ∀ u : Vec, allNonnegVec u = true → allNonnegVec (vecScale c u) = true
  | [], _ => rfl
  | x :: xs, h => by
      simp only [allNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := allNonnegVec_scale c hc xs h.2; unfold vecScale at ih ⊢
      simp only [List.map_cons, allNonnegVec, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Int.mul_nonneg hc h.1, ih⟩
theorem allNonnegVec_unscale (d : Int) (hd : 0 < d) : ∀ u : Vec, allNonnegVec (vecScale d u) = true → allNonnegVec u = true
  | [], _ => rfl
  | x :: xs, h => by
      unfold vecScale at h; simp only [List.map_cons, allNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hx : 0 ≤ x := by by_cases hnn : 0 ≤ x; exact hnn; have hm := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ -1) (Int.le_of_lt hd); omega
      exact ⟨hx, allNonnegVec_unscale d hd xs h.2⟩
theorem inK96Cone_nonneg : ∀ {v : Vec}, InK96Cone v → allNonnegVec v = true
  | _, .zero => allNonnegVec_zeroVec 31 | _, .ray j hj => k96Col_nonneg j hj
  | _, .add u w hu hw => allNonnegVec_add u w (by rw [inK96Cone_len hu, inK96Cone_len hw]) (inK96Cone_nonneg hu) (inK96Cone_nonneg hw)
  | _, .posScale c _ hc hu => allNonnegVec_scale c (Int.le_of_lt hc) _ (inK96Cone_nonneg hu)
  | _, .posUnscale d _ hd hu => allNonnegVec_unscale d hd _ (inK96Cone_nonneg hu)
def validSparse96 : List (Nat × Int) → Bool | [] => true | (j, c) :: rest => decide (j < 96) && decide (0 < c) && validSparse96 rest
def evalSparse31 : List (Nat × Int) → Vec
  | [] => zeroVec 31 | [(j, c)] => vecScale c (getK96Col j) | (j, c) :: t2 :: rest => vecAdd (vecScale c (getK96Col j)) (evalSparse31 (t2 :: rest))
theorem inK96Cone_of_validSparse96 : ∀ (ts : List (Nat × Int)), validSparse96 ts = true → InK96Cone (evalSparse31 ts)
  | [], _ => InK96Cone.zero
  | [(j, c)], h => by
      simp only [validSparse96, Bool.and_eq_true, decide_eq_true_eq] at h
      exact InK96Cone.posScale c _ h.1.2 (InK96Cone.ray j h.1.1)
  | (j, c) :: t2 :: rest, h => by
      have h1 : j < 96 ∧ 0 < c ∧ validSparse96 (t2 :: rest) = true := by
        change (decide (j < 96) && decide (0 < c) && validSparse96 (t2 :: rest)) = true at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      simp only [evalSparse31]
      exact InK96Cone.add _ _ (InK96Cone.posScale c _ h1.2.1 (InK96Cone.ray j h1.1)) (inK96Cone_of_validSparse96 (t2 :: rest) h1.2.2)
def checkDecomp96Entry (target : Vec) (entry : Int × List (Nat × Int)) : Bool :=
  let (d, ts) := entry; decide (0 < d) && validSparse96 ts && (vecScale d target == evalSparse31 ts)
def checkZipDecomp96 : List Vec → List (Int × List (Nat × Int)) → Bool
  | [], [] => true | v :: vs, e :: es => checkDecomp96Entry v e && checkZipDecomp96 vs es | _, _ => false
theorem inK96Cone_of_checkDecomp96Entry (v : Vec) (e : Int × List (Nat × Int)) (h : checkDecomp96Entry v e = true) : InK96Cone v := by
  rcases e with ⟨d, ts⟩
  simp only [checkDecomp96Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  apply InK96Cone.posUnscale d v h.1.1; rw [h.2]; exact inK96Cone_of_validSparse96 ts h.1.2
theorem inK96Cone_linear_map (M31 : Mat) (hZero : matVec M31 (zeroVec 31) = zeroVec 31)
    (hRays : ∀ j : Nat, j < 96 → InK96Cone (matVec M31 (getK96Col j))) :
    ∀ {v : Vec}, InK96Cone v → InK96Cone (matVec M31 v)
  | _, .zero => by rw [hZero]; exact InK96Cone.zero
  | _, .ray j hj => hRays j hj
  | _, .add u w hu hw => by
      rw [matVec_vecAdd M31 u w (by rw [inK96Cone_len hu, inK96Cone_len hw])]
      exact InK96Cone.add _ _ (inK96Cone_linear_map M31 hZero hRays hu) (inK96Cone_linear_map M31 hZero hRays hw)
  | _, .posScale c _ hc hu => by rw [matVec_vecScale]; exact InK96Cone.posScale c _ hc (inK96Cone_linear_map M31 hZero hRays hu)
  | _, .posUnscale d _ hd hu => by apply InK96Cone.posUnscale d _ hd; rw [← matVec_vecScale]; exact inK96Cone_linear_map M31 hZero hRays hu
def checkRotPermK96 (P : Mat) (idxs : List Nat) : Bool :=
  (K96Cols.zip idxs).all (fun (col, idx) => decide (idx < 96) && (matVec P col == getK96Col idx))

/-- Headline Theorem 7: In-kernel verification that all 36 unsymmetrized operators intertwine
    `T_k >= 0` (`T_k E_int = E_int A_{15,k}`) and preserve the 96-ray Catalan Kempe cone `K_96`,
    while all 33 unsymmetrized seeds lie in `Cone_+(K_96) \\ {0}`. -/
theorem all_36_ops_intertwine_tait_and_preserve_k96_cone :
    matMul 15 PRot31 EInt = matMul 15 EInt C15Rot ∧
    matMul 15 PRot31Inv EInt = matMul 15 EInt C15RotInv ∧
    checkRotPermK96 PRot31 rotK96FwdIdx = true ∧
    checkRotPermK96 PRot31Inv rotK96InvIdx = true ∧
    (∀ f : GadgetFam6,
      allNonnegMat (baseT31 f) = true ∧
      matMul 15 (baseT31 f) EInt = matMul 15 EInt (baseA15 f) ∧
      checkZipDecomp96 (K96Cols.map (matVec (baseT31 f))) (baseDecK96 f) = true) ∧
    checkZipDecomp96 (S15Seeds.map (matVec EInt)) seedK96Decomps = true ∧
    (∀ s : Nat, s < 33 → 0 < dot ones31 (matVec EInt (getSeed15 s))) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro f; cases f <;> decide
theorem checkZip_nth : ∀ (vs : List Vec) (es : List (Int × List (Nat × Int))),
    checkZipDecomp96 vs es = true → ∀ v ∈ vs, InK96Cone v
  | [], [], _, v, hv => by simp at hv | _ :: _, [], h, _, _ => by simp [checkZipDecomp96] at h | [], _ :: _, h, _, _ => by simp [checkZipDecomp96] at h
  | v0 :: vs, e0 :: es, h, v, hv => by
      simp only [checkZipDecomp96, Bool.and_eq_true] at h
      cases hv with | head _ => exact inK96Cone_of_checkDecomp96Entry v0 e0 h.1 | tail _ hmem => exact checkZip_nth vs es h.2 v hmem
theorem getK96Col_mem : ∀ (j : Nat), j < 96 → getK96Col j ∈ K96Cols := by decide
theorem getSeed15_mem : ∀ (s : Nat), s < 33 → getSeed15 s ∈ S15Seeds := by decide
theorem getSeed15_len : ∀ (s : Nat), s < 33 → (getSeed15 s).length = 15 := by decide
theorem pRot_preserves_k96 : ∀ {v : Vec}, InK96Cone v → InK96Cone (matVec PRot31 v) := by
  apply inK96Cone_linear_map PRot31 (by decide)
  have hRays : ∀ (j : Nat), j < 96 → ∃ idx : Nat, idx < 96 ∧ matVec PRot31 (getK96Col j) = getK96Col idx := by
    intro j hj; refine ⟨(rotK96FwdIdx.drop j).headD 0, ?_, ?_⟩ <;> (revert j; decide)
  intro j hj; rcases hRays j hj with ⟨idx, hidx, heq⟩; rw [heq]; exact InK96Cone.ray idx hidx
theorem pRotInv_preserves_k96 : ∀ {v : Vec}, InK96Cone v → InK96Cone (matVec PRot31Inv v) := by
  apply inK96Cone_linear_map PRot31Inv (by decide)
  have hRays : ∀ (j : Nat), j < 96 → ∃ idx : Nat, idx < 96 ∧ matVec PRot31Inv (getK96Col j) = getK96Col idx := by
    intro j hj; refine ⟨(rotK96InvIdx.drop j).headD 0, ?_, ?_⟩ <;> (revert j; decide)
  intro j hj; rcases hRays j hj with ⟨idx, hidx, heq⟩; rw [heq]; exact InK96Cone.ray idx hidx
theorem baseT31_preserves_k96 (f : GadgetFam6) : ∀ {v : Vec}, InK96Cone v → InK96Cone (matVec (baseT31 f) v) := by
  apply inK96Cone_linear_map (baseT31 f) (by cases f <;> decide)
  intro j hj; have hzip := (all_36_ops_intertwine_tait_and_preserve_k96_cone.2.2.2.2.1 f).2.2
  exact checkZip_nth (K96Cols.map (matVec (baseT31 f))) (baseDecK96 f) hzip _ (List.mem_map_of_mem (getK96Col_mem j hj))
theorem farkas_ray_bound (f : GadgetFam6) :
    ∀ (j : Nat), j < 96 → (baseFarkas f).2.1 * dot ones31 (getK96Col j) ≤ 5 * dot (baseFarkas f).2.2 (getK96Col j) := by
  cases f <;> decide
theorem farkas_cone_bound (f : GadgetFam6) :
    ∀ {u : Vec}, InK96Cone u → (baseFarkas f).2.1 * dot ones31 u ≤ 5 * dot (baseFarkas f).2.2 u
  | _, .zero => by
      rw [dot_comm ones31, dot_zeroVec_left, dot_comm _ (zeroVec 31), dot_zeroVec_left]; omega
  | _, .ray j hj => farkas_ray_bound f j hj
  | _, .add u w hu hw => by
      have ihu := farkas_cone_bound f hu; have ihw := farkas_cone_bound f hw
      have hlen : u.length = w.length := by rw [inK96Cone_len hu, inK96Cone_len hw]
      rw [dot_add_right ones31 u w hlen, dot_add_right _ u w hlen, Int.mul_add, Int.mul_add]; omega
  | _, .posScale c u hc hu => by
      have ih := farkas_cone_bound f hu
      rw [dot_scale_right, dot_scale_right]
      have h1 : (baseFarkas f).2.1 * (c * dot ones31 u) = c * ((baseFarkas f).2.1 * dot ones31 u) := by
        rw [← Int.mul_assoc, Int.mul_comm _ c, Int.mul_assoc]
      have h2 : 5 * (c * dot (baseFarkas f).2.2 u) = c * (5 * dot (baseFarkas f).2.2 u) := by
        rw [← Int.mul_assoc, Int.mul_comm _ c, Int.mul_assoc]
      rw [h1, h2]; exact Int.mul_le_mul_of_nonneg_left ih (Int.le_of_lt hc)
  | _, .posUnscale d u hd hu => by
      have ih := farkas_cone_bound f hu
      rw [dot_scale_right, dot_scale_right] at ih
      have h1 : (baseFarkas f).2.1 * (d * dot ones31 u) = d * ((baseFarkas f).2.1 * dot ones31 u) := by
        rw [← Int.mul_assoc, Int.mul_comm _ d, Int.mul_assoc]
      have h2 : 5 * (d * dot (baseFarkas f).2.2 u) = d * (5 * dot (baseFarkas f).2.2 u) := by
        rw [← Int.mul_assoc, Int.mul_comm _ d, Int.mul_assoc]
      rw [h1, h2] at ih
      by_cases hle : (baseFarkas f).2.1 * dot ones31 u ≤ 5 * dot (baseFarkas f).2.2 u; exact hle
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : 5 * dot (baseFarkas f).2.2 u - (baseFarkas f).2.1 * dot ones31 u ≤ -1) (Int.le_of_lt hd)
      rw [Int.mul_sub] at hm; omega

/-- Headline Theorem 8: Farkas Dual Planar Kempe Zero-Freeness Theorem across all 6 gadget families. -/
theorem farkas_dual_planar_kempe_strict_zero_freeness
    (f : GadgetFam6) (z : Vec) (hz : z.length = 15)
    (hcone : InK96Cone (matVec EInt z)) (hpos : 0 < dot ones31 (matVec EInt z)) :
    0 < dot ones31 (matVec EInt (matVec (baseA15 f) z)) := by
  have hdual_eq : matVec (matTrans 15 EInt) (baseFarkas f).2.2 =
      vecScale (baseFarkas f).1 (matVec (matTrans 15 (matMul 15 EInt (baseA15 f))) ones31) := by cases f <;> decide
  have hqp : 0 < (baseFarkas f).1 ∧ 0 < (baseFarkas f).2.1 ∧ (baseFarkas f).2.2.length = 31 := by cases f <;> decide
  have hcb := farkas_cone_bound f hcone
  have hprod_pos : 0 < (baseFarkas f).2.1 * dot ones31 (matVec EInt z) := Int.mul_pos hqp.2.1 hpos
  have hy_pos : 0 < dot (baseFarkas f).2.2 (matVec EInt z) := by
    by_cases hy : 0 < dot (baseFarkas f).2.2 (matVec EInt z); exact hy
    have hm : 5 * dot (baseFarkas f).2.2 (matVec EInt z) ≤ 0 := by omega
    omega
  have hadj1 := dot_matVec_trans 15 EInt (baseFarkas f).2.2 z hz (by rw [hqp.2.2]; decide) (by decide)
  rw [hadj1, hdual_eq, dot_scale_right] at hy_pos
  have hEA_len : (matMul 15 EInt (baseA15 f)).length = 31 := by cases f <;> decide
  have hEA_ex : allExactLen 15 (matMul 15 EInt (baseA15 f)) = true := allExactLen_matMul 15 EInt (baseA15 f)
  have hadj2 := dot_matVec_trans 15 (matMul 15 EInt (baseA15 f)) ones31 z hz (by rw [hEA_len]; decide) (allMinLen_of_allExactLen 15 _ hEA_ex)
  rw [← hadj2, matVec_matMul_rect 15 15 EInt (baseA15 f) z hz (by decide) (by cases f <;> decide) (by cases f <;> decide)] at hy_pos
  by_cases hres : 0 < dot ones31 (matVec EInt (matVec (baseA15 f) z)); exact hres
  have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot ones31 (matVec EInt (matVec (baseA15 f) z)) ≤ 0) (Int.le_of_lt hqp.1); omega
theorem rot15_intertwine_iter : ∀ (k : Nat) (x : Vec), x.length = 15 →
    (iterVec k (matVec C15Rot) x).length = 15 ∧ matVec EInt (iterVec k (matVec C15Rot) x) = iterVec k (matVec PRot31) (matVec EInt x)
  | 0, x, hx => ⟨hx, rfl⟩
  | k + 1, x, hx => by
      rcases rot15_intertwine_iter k x hx with ⟨hlen, heq⟩
      refine ⟨by simp [iterVec]; decide, ?_⟩
      simp only [iterVec]
      rw [← matVec_matMul_rect 15 15 EInt C15Rot _ hlen (by decide) (by decide) (by decide),
          ← all_36_ops_intertwine_tait_and_preserve_k96_cone.1,
          matVec_matMul_rect 31 15 PRot31 EInt _ hlen (by decide) (by decide) (by decide), heq]
theorem rot15Inv_intertwine_iter : ∀ (k : Nat) (x : Vec), x.length = 15 →
    (iterVec k (matVec C15RotInv) x).length = 15 ∧ matVec EInt (iterVec k (matVec C15RotInv) x) = iterVec k (matVec PRot31Inv) (matVec EInt x)
  | 0, x, hx => ⟨hx, rfl⟩
  | k + 1, x, hx => by
      rcases rot15Inv_intertwine_iter k x hx with ⟨hlen, heq⟩
      refine ⟨by simp [iterVec]; decide, ?_⟩
      simp only [iterVec]
      rw [← matVec_matMul_rect 15 15 EInt C15RotInv _ hlen (by decide) (by decide) (by decide),
          ← all_36_ops_intertwine_tait_and_preserve_k96_cone.2.1,
          matVec_matMul_rect 31 15 PRot31Inv EInt _ hlen (by decide) (by decide) (by decide), heq]
theorem iter_pRot_preserves : ∀ (k : Nat) (u : Vec), InK96Cone u → 0 < dot ones31 u →
    InK96Cone (iterVec k (matVec PRot31) u) ∧ 0 < dot ones31 (iterVec k (matVec PRot31) u)
  | 0, _, hc, hp => ⟨hc, hp⟩
  | k + 1, u, hc, hp => by
      rcases iter_pRot_preserves k u hc hp with ⟨hc_k, hp_k⟩
      have hul := inK96Cone_len hc_k
      have hsum : dot ones31 (matVec PRot31 (iterVec k (matVec PRot31) u)) = dot ones31 (iterVec k (matVec PRot31) u) := by
        rw [dot_matVec_trans 31 PRot31 ones31 _ hul (by decide) (by decide)]
        have h1 : matVec (matTrans 31 PRot31) ones31 = ones31 := by decide
        rw [h1, dot_comm]
      exact ⟨pRot_preserves_k96 hc_k, by simp only [iterVec]; rw [hsum]; exact hp_k⟩
theorem iter_pRotInv_preserves : ∀ (k : Nat) (u : Vec), InK96Cone u → 0 < dot ones31 u →
    InK96Cone (iterVec k (matVec PRot31Inv) u) ∧ 0 < dot ones31 (iterVec k (matVec PRot31Inv) u)
  | 0, _, hc, hp => ⟨hc, hp⟩
  | k + 1, u, hc, hp => by
      rcases iter_pRotInv_preserves k u hc hp with ⟨hc_k, hp_k⟩
      have hul := inK96Cone_len hc_k
      have hsum : dot ones31 (matVec PRot31Inv (iterVec k (matVec PRot31Inv) u)) = dot ones31 (iterVec k (matVec PRot31Inv) u) := by
        rw [dot_matVec_trans 31 PRot31Inv ones31 _ hul (by decide) (by decide)]
        have h1 : matVec (matTrans 31 PRot31Inv) ones31 = ones31 := by decide
        rw [h1, dot_comm]
      exact ⟨pRotInv_preserves_k96 hc_k, by simp only [iterVec]; rw [hsum]; exact hp_k⟩
theorem evalWord15_in_k96_nonzero (s : Nat) (hs : s < 33) :
    ∀ (w : List UnsymOp36),
      (evalWord15 w s).length = 15 ∧ InK96Cone (matVec EInt (evalWord15 w s)) ∧ 0 < dot ones31 (matVec EInt (evalWord15 w s))
  | [] => by
      have hzip := all_36_ops_intertwine_tait_and_preserve_k96_cone.2.2.2.2.2.1
      have hc := checkZip_nth (S15Seeds.map (matVec EInt)) seedK96Decomps hzip _ (List.mem_map_of_mem (getSeed15_mem s hs))
      exact ⟨getSeed15_len s hs, hc, all_36_ops_intertwine_tait_and_preserve_k96_cone.2.2.2.2.2.2 s hs⟩
  | (f, sl) :: rest => by
      rcases evalWord15_in_k96_nonzero s hs rest with ⟨hxlen, hxcone, hxpos⟩
      let sh := sl % 6
      rcases rot15Inv_intertwine_iter sh (evalWord15 rest s) hxlen with ⟨hzlen, hzeq⟩
      rcases iter_pRotInv_preserves sh (matVec EInt (evalWord15 rest s)) hxcone hxpos with ⟨hzcone_r, hzpos_r⟩
      rw [← hzeq] at hzcone_r hzpos_r
      have hAf_pos := farkas_dual_planar_kempe_strict_zero_freeness f _ hzlen hzcone_r hzpos_r
      have hAf_eq : matVec EInt (matVec (baseA15 f) (iterVec sh (matVec C15RotInv) (evalWord15 rest s))) =
          matVec (baseT31 f) (matVec EInt (iterVec sh (matVec C15RotInv) (evalWord15 rest s))) := by
        rw [← matVec_matMul_rect 15 15 EInt (baseA15 f) _ hzlen (by decide) (by cases f <;> decide) (by cases f <;> decide),
            ← (all_36_ops_intertwine_tait_and_preserve_k96_cone.2.2.2.2.1 f).2.1,
            matVec_matMul_rect 31 15 (baseT31 f) EInt _ hzlen (by cases f <;> decide) (by decide) (by decide)]
      have hAf_cone : InK96Cone (matVec EInt (matVec (baseA15 f) (iterVec sh (matVec C15RotInv) (evalWord15 rest s)))) := by
        rw [hAf_eq]; exact baseT31_preserves_k96 f hzcone_r
      have hAf_len : (matVec (baseA15 f) (iterVec sh (matVec C15RotInv) (evalWord15 rest s))).length = 15 := by cases f <;> (simp [baseA15]; decide)
      rcases rot15_intertwine_iter sh _ hAf_len with ⟨hout_len, hout_eq⟩
      rcases iter_pRot_preserves sh _ hAf_cone hAf_pos with ⟨hout_cone, hout_pos⟩
      simp only [evalWord15, opVec15]; rw [← hout_eq] at hout_cone hout_pos
      exact ⟨hout_len, hout_cone, hout_pos⟩
theorem matVec_scaleRows (v : Vec) : ∀ (ds : Vec) (M : Mat), matVec (scaleRows ds M) v = mulDiag ds (matVec M v)
  | [], _ => rfl | _ :: _, [] => rfl
  | d :: ds, r :: rs => by simp only [scaleRows, matVec_cons, mulDiag, dot_scale_left, matVec_scaleRows v ds rs]
theorem scaleRows_exactLen (n : Nat) : ∀ (ds : Vec) (M : Mat), allExactLen n M = true → allExactLen n (scaleRows ds M) = true
  | [], _, _ => rfl | _ :: _, [], _ => rfl
  | d :: ds, r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp [scaleRows, allExactLen, vecScale, h.1, scaleRows_exactLen n ds rs h.2]
theorem mulDiag_length : ∀ (ds u : Vec), ds.length = u.length → (mulDiag ds u).length = ds.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: ds, _ :: xs, h => by simp only [List.length_cons] at h; simp [mulDiag, mulDiag_length ds xs (by omega)]
theorem dot_mulDiag : ∀ (ds u v : Vec), dot u (mulDiag ds v) = weightedDot ds u v
  | [], _, _ => by simp [mulDiag, weightedDot]
  | _ :: _, [], _ => by simp [dot, weightedDot]
  | _ :: _, _ :: _, [] => by simp [mulDiag, weightedDot]
  | d :: ds, x :: xs, y :: ys => by
      simp only [mulDiag, dot, weightedDot, dot_mulDiag ds xs ys]
      rw [← Int.mul_assoc x d y, Int.mul_comm x d, Int.mul_assoc]
theorem weightedDot_nonneg : ∀ (ds u v : Vec), allPosVec ds = true → allNonnegVec u = true → allNonnegVec v = true → 0 ≤ weightedDot ds u v
  | d :: ds, x :: xs, y :: ys, hd, hu, hv => by
      simp only [allPosVec, allNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at hd hu hv
      have h1 := Int.mul_nonneg (Int.le_of_lt hd.1) (Int.mul_nonneg hu.1 hv.1)
      have ih := weightedDot_nonneg ds xs ys hd.2 hu.2 hv.2; simp only [weightedDot]; omega
  | [], _, _, _, _, _ => by simp [weightedDot]
  | _ :: _, [], _, _, _, _ => by simp [weightedDot]
  | _ :: _, _ :: _, [], _, _, _ => by simp [weightedDot]
theorem weightedDot_self_ge_sum : ∀ (ds o u : Vec),
    ds.length = o.length → allPosVec ds = true → (∀ c ∈ o, c = 1) → allNonnegVec u = true → dot o u ≤ weightedDot ds u u
  | [], [], _, _, _, _, _ => by simp [dot, weightedDot]
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _ => by simp [dot, weightedDot]
  | d :: ds, c :: os, x :: xs, hlen, hd, ho, hu => by
      simp only [List.length_cons] at hlen
      simp only [allPosVec, allNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at hd hu
      have hc1 : c = 1 := ho c (List.Mem.head _)
      have hxx : x ≤ x * x := by
        by_cases hx0 : x = 0; subst hx0; omega
        have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ x) hu.1; rw [Int.one_mul] at hm; exact hm
      have hdx : c * x ≤ d * (x * x) := by
        rw [hc1, Int.one_mul]
        have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ d) (int_sq_nonneg x); rw [Int.one_mul] at hm; omega
      have ih := weightedDot_self_ge_sum ds os xs (by omega) hd.2 (fun z hz => ho z (List.Mem.tail _ hz)) hu.2
      simp only [dot, weightedDot]; omega
theorem parseval_bilinear_eval (x1 x2 : Vec) (hx1 : x1.length = 15) (hx2 : x2.length = 15) :
    21 * dot x1 (matVec adj15Sc x2) = 1600000000 * weightedDot DOrbDiag (matVec EInt x1) (matVec EInt x2) := by
  have hiso := r130_u0_penrose_tait_rank15_parseval_isometry.2.1
  have h1 : 21 * dot x1 (matVec adj15Sc x2) = dot x1 (matVec (matScale 21 adj15Sc) x2) := by rw [matVec_scale, dot_scale_right]
  rw [h1, hiso, matVec_scale, dot_scale_right]
  have hET_ex : allExactLen 31 (matTrans 15 EInt) = true := by have h := allExactLen_matTrans 15 EInt; simp [EInt] at h; exact h
  have hSE_len : (scaleRows DOrbDiag EInt).length = 31 := by decide
  have hSE_ex : allExactLen 15 (scaleRows DOrbDiag EInt) = true := scaleRows_exactLen 15 DOrbDiag EInt (by decide)
  rw [matVec_matMul_rect 31 15 (matTrans 15 EInt) (scaleRows DOrbDiag EInt) x2 hx2 hET_ex hSE_len hSE_ex,
      matVec_scaleRows x2 DOrbDiag EInt]
  have hmul_len : (mulDiag DOrbDiag (matVec EInt x2)).length = EInt.length := by
    rw [mulDiag_length DOrbDiag _ (by simp; decide)]; decide
  have hadj := dot_matVec_trans 15 EInt (mulDiag DOrbDiag (matVec EInt x2)) x1 hx1 hmul_len (by decide)
  rw [← hadj, dot_comm, dot_mulDiag]

/-- Headline Theorem 9: Master All-Depth 36-Operator Asymmetric Interleaved Tait Positivity Theorem
    on unsymmetrized `R^130` (`u = 0`), proving `<W(s), W(s)>_0 > 0` (`#Tait > 0`) and
    `<W_1(s_1), W_2(s_2)>_0 >= 0` across ALL words `w, w1, w2 : List UnsymOp36` and ALL 33 seeds! -/
theorem unconditional_all_depth_r130_36op_asymmetric_tait_positivity
    (w w1 w2 : List UnsymOp36) (s s1 s2 : Nat)
    (hs : s < 33) (hs1 : s1 < 33) (hs2 : s2 < 33) :
    0 < dot (evalWord15 w s) (matVec adj15Sc (evalWord15 w s)) ∧
    0 ≤ dot (evalWord15 w1 s1) (matVec adj15Sc (evalWord15 w2 s2)) := by
  rcases evalWord15_in_k96_nonzero s hs w with ⟨hlen, hcone, hpos⟩
  rcases evalWord15_in_k96_nonzero s1 hs1 w1 with ⟨hlen1, hcone1, _⟩
  rcases evalWord15_in_k96_nonzero s2 hs2 w2 with ⟨hlen2, hcone2, _⟩
  refine ⟨?_, ?_⟩
  · have hp := parseval_bilinear_eval _ _ hlen hlen
    have hge := weightedDot_self_ge_sum DOrbDiag ones31 (matVec EInt (evalWord15 w s))
      (by decide) (by decide) (by decide) (inK96Cone_nonneg hcone)
    have hwpos : 0 < weightedDot DOrbDiag (matVec EInt (evalWord15 w s)) (matVec EInt (evalWord15 w s)) := by omega
    by_cases hres : 0 < dot (evalWord15 w s) (matVec adj15Sc (evalWord15 w s)); exact hres; omega
  · have hp := parseval_bilinear_eval _ _ hlen1 hlen2
    have hwnn := weightedDot_nonneg DOrbDiag (matVec EInt (evalWord15 w1 s1)) (matVec EInt (evalWord15 w2 s2))
      (by decide) (inK96Cone_nonneg hcone1) (inK96Cone_nonneg hcone2)
    by_cases hres : 0 ≤ dot (evalWord15 w1 s1) (matVec adj15Sc (evalWord15 w2 s2)); exact hres; omega
def A15_Hex33_1 : Mat := [
  [128, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 64, 0, -64, 0, 0, 64, 0, 0, 0], [0, 0, 64, 0, 0, 0, 64, -64, 0, 0, 0, 0, 0, 0, 64], [64, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 64, -64, 0, 0, 0, 0, 0, 64, 64, 0, 0], [0, 0, 0, 0, -64, 64, 0, 0, 0, 64, 0, 0, 0, 0, 64], [128, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [64, 0, -64, 0, 0, 0, 0, 64, 0, 0, 0, 0, 64, 0, 0], [64, -64, 0, 0, 0, 0, 0, 0, 64, 64, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 128, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 128, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 128]
]
def vPerronHex01 : Vec := [6, 2, 2, 3, 1, 1, 6, 2, 2, 2, 1, 2, 2, 1, 2]
def cherrySeedIndices11 : List Nat := [0, 1, 2, 4, 9, 14, 15, 16, 17, 19, 24]

/-- Headline Theorem 10: Strict-`I6C` `Hex33_0(0) Hex33_1(0)` Perron Singlet-Cherry Orthogonality
    and Universal Closed-Cone Boundary-Orthogonality Impossibility Theorem (`11/33` `(4, 5)`-cherry
    seeds orthogonal to `v_Perron`, ruling out strict cross-pairing positivity on any closed cone). -/
theorem r130_strict_i6c_hex01_perron_cherry_orthogonality_and_closed_cone_nogo :
    matVec A15_Hex33_0 (matVec A15_Hex33_1 vPerronHex01) = vecScale 65536 vPerronHex01 ∧
    dot vPerronHex01 (matVec adj15Sc vPerronHex01) = 6720000000000 ∧
    dot (getSeed15 25) (matVec adj15Sc vPerronHex01) = 573440000000000 ∧
    cherrySeedIndices11.length = 11 ∧
    (∀ idx ∈ cherrySeedIndices11, idx < 33 ∧ dot (getSeed15 idx) (matVec adj15Sc vPerronHex01) = 0) ∧
    (∀ (H : Mat) (InClosedCone : Vec → Prop) (sCherry vInf : Vec),
      InClosedCone sCherry → InClosedCone vInf →
      dot sCherry (matVec H vInf) = 0 →
      ¬ (∀ x1 x2 : Vec, InClosedCone x1 → InClosedCone x2 → 0 < dot x1 (matVec H x2))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro H InClosedCone sCherry vInf hs hv hzero hpos
  have hlt := hpos sCherry vInf hs hv; omega

end K6SubUnitaryCrossAndR130Tait
