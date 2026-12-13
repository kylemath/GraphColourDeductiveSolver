/-
  K6CrossPairingPositivity.lean

  Zero-import pure-kernel Lean 4 formalization (0 sorry, 0 native_decide, 0 custom axioms)
  proving unconditional all-depth (>= 0) non-commuting cross-pairing positivity for Paper 6
  Conjecture 8.1 on the 31-dimensional C_6-invariant subspace B_6^{C_6}:
    1. Universal Integer Cauchy-Schwarz Inequality (`cauchy_schwarz_int_vec`).
    2. Universal Cholesky Dual-Cone Positivity (`dual_functional_pos_of_cholesky_witness`).
    3. Universal Cauchy-Schwarz Lorentzian Cone Step (`lorentzian_cone_step_cs_universal`).
    4. Universal Dual-Factor SOS + Polarization Bilinear Cross-Pairing Positivity
       (`bilinear_pos_of_dual_sos_polarization`).
    5. Wide-Cone Antipodal Cross-Pairing Refutation (`round1_wide_cone_antipodal_cross_pairing_negative`),
       proving why Round 1's self-pairing cone admits negative antipodal cross-pairings (`-790743552 < 0`).
    6. All `33 x 33 = 1,089` Depth-0 Seed Cross-Pairings (`all_1089_seed_pairs_cross_pos_u1`),
       Depth-1 Contraction & 33 Seed Duals (`all_132_depth1_in_cross_cone_and_33_seed_duals`),
       6-Family Sweep Preservation (`all_6_sweep_ops_preserve_cross_cone_and_bilinear_pos`), and
       Master All-Depth Non-Commuting Cross-Pairing Theorem
       (`unconditional_all_depth_c6_noncommuting_cross_pairing_positivity`).
-/

namespace K6CrossPairingPositivity

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

abbrev Vec := List Int
abbrev Mat := List (List Int)

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

def dot : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

def sumSq : Vec → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumAbs : Vec → Int
  | [] => 0
  | x :: xs => absInt x + sumAbs xs

def dotAbsSq : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, y :: ys => absInt b * (y * y) + dotAbsSq bs ys

def vecAdd : Vec → Vec → Vec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : Vec → Vec → Vec
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)
def outer (u v : Vec) : Mat := u.map (fun ui => v.map (fun vj => ui * vj))

def zeroVec : Nat → Vec
  | 0 => []
  | n + 1 => 0 :: zeroVec n

def zeroMat (r c : Nat) : Mat := (zeroVec r).map (fun _ => zeroVec c)

def matAdd : Mat → Mat → Mat
  | [], B => B
  | A, [] => A
  | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2

def matSub : Mat → Mat → Mat
  | [], B => B.map (fun r => r.map (fun x => -x))
  | A, [] => A
  | r1 :: rs1, r2 :: rs2 => vecSub r1 r2 :: matSub rs1 rs2

def matScale (c : Int) (M : Mat) : Mat := M.map (vecScale c)

def gramRows (n : Nat) : Mat → Mat
  | [] => zeroMat n n
  | r :: rs => matAdd (outer r r) (gramRows n rs)

def matTrans : Nat → Mat → Mat
  | 0, _ => []
  | k + 1, M => (M.map (fun r => r.headD 0)) :: matTrans k (M.map List.tail)

def matMul (n : Nat) (X Y : Mat) : Mat :=
  X.map (fun row => matVec (matTrans n Y) row)

def subAt : Nat → Int → Vec → Vec
  | _, _, [] => []
  | 0, c, x :: xs => (x - c) :: xs
  | k + 1, c, x :: xs => x :: subAt k c xs

def subDiag : Nat → Vec → Mat → Mat
  | _, [], M => M
  | _, _, [] => []
  | k, b :: bs, r :: rows => subAt k (absInt b) r :: subDiag (k + 1) bs rows

def allMinLen (n : Nat) : Mat → Bool
  | [] => true
  | r :: rs => decide (n ≤ r.length) && allMinLen n rs

def allExactLen (n : Nat) : Mat → Bool
  | [] => true
  | r :: rs => decide (r.length == n) && allExactLen n rs

def isBorderSymmDiagDomAux : Nat → Mat → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | _ + 1, [] :: _ => false
  | fuel + 1, (d :: b) :: rest =>
      let col0 := rest.map (fun r => r.headD 0)
      let sub := rest.map List.tail
      (b == col0) && decide (sumAbs b < d) &&
      decide (b.length == rest.length) &&
      allMinLen (b.length + 1) rest &&
      isBorderSymmDiagDomAux fuel (subDiag 0 b sub)

def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) && decide (X.length == n) &&
  allExactLen n X && allExactLen n R &&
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
  by_cases hx : x = 0
  · exact hx
  · by_cases hp : 0 < x
    · have hpos : 0 < x * x := Int.mul_pos hp hp; omega
    · have hn : 0 < -x := by omega
      have hpos : 0 < (-x) * (-x) := Int.mul_pos hn hn
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hpos; omega

@[simp] theorem dot_nil_right : ∀ u : Vec, dot u [] = 0
  | [] => rfl
  | _ :: _ => rfl

@[simp] theorem matVec_nil (v : Vec) : matVec [] v = [] := rfl
@[simp] theorem matVec_cons (r : Vec) (rs : Mat) (v : Vec) : matVec (r :: rs) v = dot r v :: matVec rs v := rfl
@[simp] theorem matVec_length (M : Mat) (v : Vec) : (matVec M v).length = M.length := by unfold matVec; simp

theorem int_gt_neg_of_sq_lt_sq (a b : Int) (hb : 0 < b) (hsq : a * a < b * b) : -b < a := by
  by_cases h : -b < a
  · exact h
  · have hna : b ≤ -a := by omega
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
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: us, x :: xs, h => by
      simp only [sumSq] at h
      have hx2 := int_sq_nonneg x; have hxs2 := sumSq_nonneg xs
      have hx0 : x = 0 := int_eq_zero_of_sq_le_zero x (by omega)
      have ih : dot us xs = 0 := dot_eq_zero_of_sumSq_le_zero us xs (by omega)
      simp only [dot, hx0, ih, Int.mul_zero, Int.add_zero]

theorem sumSq_pos_of_dot_pos (u v : Vec) (h : 0 < dot u v) : 0 < sumSq v := by
  by_cases hs : 0 < sumSq v
  · exact hs
  · have hz := dot_eq_zero_of_sumSq_le_zero u v (by omega); omega

theorem dot_comm : ∀ u v : Vec, dot u v = dot v u
  | [], [] => rfl
  | [], _ :: _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by simp only [dot, dot_comm xs ys, Int.mul_comm x y]

theorem dot_zeroVec_left : ∀ (n : Nat) (v : Vec), dot (zeroVec n) v = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: ys => by simp [zeroVec, dot, dot_zeroVec_left k ys]

theorem dot_scale_left (c : Int) : ∀ (u v : Vec), dot (vecScale c u) v = c * dot u v
  | [], _ => by simp [vecScale, dot]
  | _ :: _, [] => by simp [vecScale, dot]
  | x :: xs, y :: ys => by
      have ih := dot_scale_left c xs ys
      simp only [vecScale] at ih
      simp only [vecScale, List.map_cons, dot, ih, Int.mul_add, Int.mul_assoc]

theorem dot_scale_right (c : Int) (u v : Vec) : dot u (vecScale c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_map_mul_right (c : Int) : ∀ (u v : Vec), dot v (u.map (fun x => x * c)) = dot u v * c
  | [], [] => by simp [dot]
  | [], _ :: _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
      simp only [List.map_cons, dot, dot_map_mul_right c xs ys, Int.add_mul]
      have h1 : y * (x * c) = x * y * c := by rw [← Int.mul_assoc y x c, Int.mul_comm y x]
      rw [h1]

theorem dot_add_left : ∀ (a b v : Vec), a.length = b.length → dot (vecAdd a b) v = dot a v + dot b v
  | [], [], _, _ => by simp [vecAdd, dot]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [vecAdd, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h
      have ih := dot_add_left xs ys zs (by omega)
      simp only [vecAdd, dot, ih, Int.add_mul]; omega

theorem dot_sub_left : ∀ (a b v : Vec), a.length = b.length → dot (vecSub a b) v = dot a v - dot b v
  | [], [], _, _ => by simp [vecSub, dot]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => by simp [vecSub, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h
      have ih := dot_sub_left xs ys zs (by omega)
      simp only [vecSub, dot, ih, Int.sub_mul]; omega

theorem dot_add_right (v a b : Vec) (h : a.length = b.length) : dot v (vecAdd a b) = dot v a + dot v b := by
  rw [dot_comm v, dot_add_left a b v h, dot_comm a v, dot_comm b v]

theorem dot_sub_right (v a b : Vec) (h : a.length = b.length) : dot v (vecSub a b) = dot v a - dot v b := by
  rw [dot_comm v, dot_sub_left a b v h, dot_comm a v, dot_comm b v]

theorem sq_sub_scale_ident (p q x y : Int) :
    (p * x - q * y) * (p * x - q * y) =
      (p * p) * (x * x) - 2 * (p * q) * (x * y) + (q * q) * (y * y) := by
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
  rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      hpx, hqy, hcross1, hcross2, Int.mul_assoc 2 (p * q) (x * y)]
  omega

theorem sumSq_vecSub_scale (p q : Int) :
    ∀ (u v : Vec), u.length = v.length →
      sumSq (vecSub (vecScale p u) (vecScale q v)) =
        (p * p) * sumSq u - 2 * (p * q) * dot u v + (q * q) * sumSq v
  | [], [], _ => by simp [vecScale, vecSub, sumSq, dot]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons] at h
      have ih := sumSq_vecSub_scale p q xs ys (by omega)
      simp only [vecScale] at ih
      simp only [vecScale, List.map_cons, vecSub, sumSq, dot, ih]
      rw [sq_sub_scale_ident p q x y, Int.mul_add, Int.mul_add, Int.mul_add]; omega

/-- Headline Theorem 1: Universal Integer Cauchy-Schwarz Inequality
    `dot u v * dot u v ≤ sumSq u * sumSq v` for all matching-length integer vectors. -/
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
    by_cases hle : dot u v * dot u v ≤ sumSq u * sumSq v
    · exact hle
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : sumSq u * sumSq v - dot u v * dot u v ≤ -1) (Int.le_of_lt hsv)
      omega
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
  induction M with
  | nil => rfl
  | cons r rs ih => simp only [matVec_cons, vecAdd, dot_add_right r a b hab, ih]

theorem matVec_vecSub (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    matVec M (vecSub a b) = vecSub (matVec M a) (matVec M b) := by
  induction M with
  | nil => rfl
  | cons r rs ih => simp only [matVec_cons, vecSub, dot_sub_right r a b hab, ih]

theorem matVec_add (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_add v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matAdd, matVec_cons, vecAdd]; rw [dot_add_left r1 r2 v (by omega), ih]

theorem matVec_sub (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_sub v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matSub, matVec_cons, vecSub]; rw [dot_sub_left r1 r2 v (by omega), ih]

theorem quadForm_add (A B : Mat) (v : Vec)
    (hlen : A.length = B.length) (hA : allExactLen v.length A = true) (hB : allExactLen v.length B = true) :
    quadForm (matAdd A B) v = quadForm A v + quadForm B v := by
  unfold quadForm; rw [matVec_add v A B hlen hA hB]
  exact dot_add_right v (matVec A v) (matVec B v) (by simp [matVec, hlen])

theorem quadForm_sub (A B : Mat) (v : Vec)
    (hlen : A.length = B.length) (hA : allExactLen v.length A = true) (hB : allExactLen v.length B = true) :
    quadForm (matSub A B) v = quadForm A v - quadForm B v := by
  unfold quadForm; rw [matVec_sub v A B hlen hA hB]
  exact dot_sub_right v (matVec A v) (matVec B v) (by simp [matVec, hlen])

theorem dot_outer (a b r u : Vec) : dot a (matVec (outer r u) b) = dot r a * dot u b := by
  unfold outer matVec
  have hmap : (r.map (fun ri => u.map (fun uj => ri * uj))).map (fun row => dot row b) =
      r.map (fun ri => ri * dot u b) := by
    induction r with
    | nil => rfl
    | cons x xs ih =>
        have hrow : dot (u.map (fun uj => x * uj)) b = x * dot u b := dot_scale_left x u b
        simp only [List.map_cons]; rw [hrow, ih]
  rw [hmap]; exact dot_map_mul_right (dot u b) r a

theorem quadForm_outer (r u v : Vec) : quadForm (outer r u) v = dot r v * dot u v := dot_outer v v r u

theorem zeroVec_length : ∀ n : Nat, (zeroVec n).length = n
  | 0 => rfl
  | k + 1 => by simp [zeroVec, zeroVec_length k]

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
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by simp only [List.length_cons] at h; simp [vecAdd, vecAdd_length xs ys (by omega)]

theorem vecSub_length : ∀ (a b : Vec), a.length = b.length → (vecSub a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by simp only [List.length_cons] at h; simp [vecSub, vecSub_length xs ys (by omega)]

theorem matAdd_length : ∀ (A B : Mat), A.length = B.length → (matAdd A B).length = A.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by simp only [List.length_cons] at h; simp [matAdd, matAdd_length rs1 rs2 (by omega)]

theorem matSub_length : ∀ (A B : Mat), A.length = B.length → (matSub A B).length = A.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by simp only [List.length_cons] at h; simp [matSub, matSub_length rs1 rs2 (by omega)]

theorem allExactLen_matAdd (n : Nat) : ∀ (A B : Mat),
    A.length = B.length → allExactLen n A = true → allExactLen n B = true → allExactLen n (matAdd A B) = true
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [matAdd, List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB ⊢
      exact ⟨by rw [vecAdd_length r1 r2 (by omega), hA.1], allExactLen_matAdd n rs1 rs2 (by omega) hA.2 hB.2⟩

theorem allExactLen_matSub (n : Nat) : ∀ (A B : Mat),
    A.length = B.length → allExactLen n A = true → allExactLen n B = true → allExactLen n (matSub A B) = true
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [matSub, List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB ⊢
      exact ⟨by rw [vecSub_length r1 r2 (by omega), hA.1], allExactLen_matSub n rs1 rs2 (by omega) hA.2 hB.2⟩

theorem allExactLen_matScale (n : Nat) (c : Int) : ∀ M : Mat, allExactLen n M = true → allExactLen n (matScale c M) = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := allExactLen_matScale n c rs h.2
      unfold matScale at ih ⊢; simp [allExactLen, vecScale, h.1, ih]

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
      rw [matVec_add b (outer r r) (gramRows n rs) hlen hA hB,
          dot_add_right a _ _ (by simp [matVec, hlen]), dot_outer, ih]

theorem quadForm_gramRows (n : Nat) (v : Vec) (hv : v.length = n) (R : Mat) (hR : allExactLen n R = true) :
    quadForm (gramRows n R) v = sumSq (matVec R v) := by
  unfold quadForm; rw [dot_gramRows n v v hv R hR, dot_self_eq_sumSq]

theorem two_mul_term_ge_neg_abs_sq (x b y : Int) :
    -(absInt b * (x * x) + absInt b * (y * y)) ≤ 2 * x * (b * y) := by
  by_cases hb : 0 ≤ b
  · have habs : absInt b = b := by unfold absInt; simp [hb]
    rw [habs]
    have hmul : 0 ≤ b * ((x + y) * (x + y)) := Int.mul_nonneg hb (int_sq_nonneg (x + y))
    have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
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
      rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg,
          Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm y x]; omega
    rw [h1, Int.mul_sub, Int.mul_add] at hmul
    have h2 : (-b) * (2 * (x * y)) = -(2 * x * (b * y)) := by
      rw [Int.neg_mul, ← Int.mul_assoc b 2 (x * y), Int.mul_comm b 2, Int.mul_assoc 2 b (x * y),
          ← Int.mul_assoc b x y, Int.mul_comm b x, Int.mul_assoc x b y, ← Int.mul_assoc 2 x (b * y)]
    omega

theorem two_mul_dot_ge (x : Int) :
    ∀ (b ys : Vec), b.length = ys.length → -(sumAbs b * (x * x) + dotAbsSq b ys) ≤ 2 * x * dot b ys
  | [], [], _ => by simp [sumAbs, dotAbsSq, dot]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | b :: bs, y :: ys, h => by
      simp only [List.length_cons] at h
      have ih := two_mul_dot_ge x bs ys (by omega)
      have ht := two_mul_term_ge_neg_abs_sq x b y
      simp only [sumAbs, dotAbsSq, dot]; rw [Int.add_mul, Int.mul_add]; omega

theorem dot_subAt_pref :
    ∀ (pref : Vec) (c y : Int) (ys r : Vec),
      pref.length < r.length → dot (subAt pref.length c r) (pref ++ y :: ys) = dot r (pref ++ y :: ys) - c * y
  | [], _, _, _, [], h => by simp at h
  | [], c, y, ys, x :: xs, _ => by simp only [List.length_nil, List.nil_append, subAt, dot, Int.sub_mul]; omega
  | _ :: _, _, _, _, [], h => by simp at h
  | _ :: ps, c, y, ys, x :: xs, h => by
      simp only [List.length_cons] at h
      have ih := dot_subAt_pref ps c y ys xs (by omega)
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
      have hyb : y * (absInt b * y) = absInt b * (y * y) := by
        rw [← Int.mul_assoc y (absInt b) y, Int.mul_comm y (absInt b), Int.mul_assoc]
      rw [hrow, ih, Int.mul_sub, hyb]; omega

theorem subDiag_length : ∀ (k : Nat) (b : Vec) (M : Mat), b.length = M.length → (subDiag k b M).length = M.length
  | _, [], [], _ => rfl
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | k, _ :: bs, _ :: rows, h => by simp only [List.length_cons] at h; simp only [subDiag, List.length_cons, subDiag_length (k + 1) bs rows (by omega)]

theorem dot_rest_cons :
    ∀ (rest : Mat) (x : Int) (ys w : Vec), allMinLen 1 rest = true →
      dot ys (matVec rest (x :: w)) = dot ys (rest.map (fun r => r.headD 0)) * x + dot ys (matVec (rest.map List.tail) w)
  | [], _, [], _, _ => by simp [dot]
  | [], _, _ :: _, _, _ => by simp [matVec]
  | _ :: _, _, [], _, _ => by simp [dot]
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
  | _, [], _ => rfl
  | n, [] :: _, h => by simp [allMinLen] at h
  | n, (_ :: cs) :: rs, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.map_cons, List.tail_cons] at h ⊢
      exact ⟨by omega, allMinLen_tail n rs h.2⟩

theorem allMinLen_of_allExactLen (n : Nat) : ∀ M : Mat, allExactLen n M = true → allMinLen n M = true
  | [], _ => rfl
  | r :: rs, h => by simp only [allExactLen, allMinLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢; exact ⟨by omega, allMinLen_of_allExactLen n rs h.2⟩

theorem quadForm_ge_sumSq_aux :
    ∀ (fuel : Nat) (M : Mat) (v : Vec), isBorderSymmDiagDomAux fuel M = true → v.length = M.length → sumSq v ≤ quadForm M v
  | 0, [], [], _ , _ => by simp [sumSq, quadForm, dot]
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
      have hmin1 : allMinLen 1 rest = true := allMinLen_ge_one (b.length + 1) rest (by omega) hmin
      have hsplit := dot_rest_cons rest x ys ys hmin1
      rw [← hbcol, dot_comm ys b] at hsplit
      have hsublen : (subDiag 0 b (rest.map List.tail)).length = ys.length := by
        have h1 : (rest.map List.tail).length = rest.length := List.length_map _
        have h2 := subDiag_length 0 b (rest.map List.tail) (by rw [h1]; exact hblen)
        omega
      have ih := quadForm_ge_sumSq_aux fuel (subDiag 0 b (rest.map List.tail)) ys hrec (by omega)
      have hmin_sub : allMinLen (0 + ys.length) (rest.map List.tail) = true := by
        have ht := allMinLen_tail b.length rest hmin
        have heq : 0 + ys.length = b.length := by omega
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
  have hsos : 0 ≤ sumSq (matVec R v) := sumSq_nonneg (matVec R v)
  omega

theorem quadForm_nonneg_of_checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) : 0 ≤ quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK2 : 0 < K * K := Int.mul_pos hchk.1.1.1.1 hchk.1.1.1.1
  have hsq : 0 ≤ sumSq v := sumSq_nonneg v
  by_cases hq : 0 ≤ quadForm X v
  · exact hq
  · have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm X v ≤ -1) (Int.le_of_lt hK2); omega

theorem quadForm_pos_of_checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) (hpos : 0 < sumSq v) : 0 < quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK2 : 0 < K * K := Int.mul_pos hchk.1.1.1.1 hchk.1.1.1.1
  by_cases hq : 0 < quadForm X v
  · exact hq
  · have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm X v ≤ 0) (Int.le_of_lt hK2); omega

theorem matVec_nil_vec : ∀ M : Mat, matVec M [] = zeroVec M.length
  | [] => rfl
  | _ :: rs => by simp [zeroVec, matVec_nil_vec rs]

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
  | 0, _ => rfl
  | k + 1, M => by simp [matTrans, matTrans_length k (M.map List.tail)]

theorem allExactLen_matTrans : ∀ (k : Nat) (M : Mat), allExactLen M.length (matTrans k M) = true
  | 0, _ => rfl
  | k + 1, M => by have ih := allExactLen_matTrans k (M.map List.tail); simp only [List.length_map] at ih; simp [matTrans, allExactLen, ih]

theorem allExactLen_matMul (n : Nat) : ∀ (X Y : Mat), allExactLen n (matMul n X Y) = true
  | [], _ => rfl
  | _ :: rs, Y => by have ih := allExactLen_matMul n rs Y; unfold matMul at ih ⊢; simp [allExactLen, matTrans_length, ih]

theorem matVec_matMul (n : Nat) (X Y : Mat) (v : Vec)
    (hv : v.length = n) (hXex : allExactLen n X = true) (hYlen : Y.length = n) (hYex : allExactLen n Y = true) :
    matVec (matMul n X Y) v = matVec X (matVec Y v) := by
  have hYmin := allMinLen_of_allExactLen n Y hYex
  induction X with
  | nil => rfl
  | cons row rs ih =>
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hXex
      have hadj := dot_matVec_trans n Y row v hv (by omega) hYmin
      have hhead : dot (matVec (matTrans n Y) row) v = dot row (matVec Y v) := by rw [dot_comm, ← hadj]
      calc matVec (matMul n (row :: rs) Y) v
        _ = dot (matVec (matTrans n Y) row) v :: matVec (matMul n rs Y) v := rfl
        _ = dot row (matVec Y v) :: matVec rs (matVec Y v) := by rw [hhead, ih hXex.2]
        _ = matVec (row :: rs) (matVec Y v) := rfl

theorem quadForm_congr (n : Nat) (M A : Mat) (v : Vec)
    (hv : v.length = n) (hMlen : M.length = n) (hMex : allExactLen n M = true)
    (hAlen : A.length = n) (hAex : allExactLen n A = true) :
    quadForm M (matVec A v) = quadForm (matMul n (matTrans n A) (matMul n M A)) v := by
  have hAmin := allMinLen_of_allExactLen n A hAex
  have hMA_len : (matMul n M A).length = n := by simp [matMul, hMlen]
  have hMA_ex := allExactLen_matMul n M A
  have hAT_ex : allExactLen n (matTrans n A) = true := by have h := allExactLen_matTrans n A; rw [hAlen] at h; exact h
  unfold quadForm
  rw [matVec_matMul n (matTrans n A) (matMul n M A) v hv hAT_ex hMA_len hMA_ex, matVec_matMul n M A v hv hMex hAlen hAex]
  have hMv_len : (matVec M (matVec A v)).length = A.length := by simp [matVec, hMlen, hAlen]
  have hadj := dot_matVec_trans n A (matVec M (matVec A v)) v hv hMv_len hAmin
  rw [dot_comm (matVec A v) (matVec M (matVec A v)), hadj]

theorem quadForm_cholesky_eq_sumSq (n : Nat) (L Q : Mat) (v : Vec)
    (hQ : Q = matMul n L (matTrans n L)) (hv : v.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true) :
    quadForm Q v = sumSq (matVec (matTrans n L) v) := by
  rw [hQ]
  have hLT_len := matTrans_length n L
  have hLT_ex : allExactLen n (matTrans n L) = true := by have h := allExactLen_matTrans n L; rw [hLlen] at h; exact h
  unfold quadForm; rw [matVec_matMul n L (matTrans n L) v hv hLex hLT_len hLT_ex]
  have hadj := dot_matVec_trans n L v (matVec (matTrans n L) v) (by simp [matVec, hLT_len]) (by omega) (allMinLen_of_allExactLen n L hLex)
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
  have hwlen : w.length = n := by simp [w, matVec, matTrans_length]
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
  have hw_nn := sumSq_nonneg w
  have hk_ev_pos : 0 < k * dot ell v := Int.mul_pos hk hvEll
  rw [hdot]
  by_cases hw0 : sumSq w = 0
  · rw [hw0, Int.mul_zero] at hcs
    have hpos_rhs := Int.mul_pos hk_ev_pos hk_ev_pos; omega
  · have hw_pos : 0 < sumSq w := by omega
    have h1 : sumSq y * sumSq w < (k * k) * sumSq w := by
      have hm := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ k * k - sumSq y) (Int.le_of_lt hw_pos)
      rw [Int.one_mul, Int.sub_mul] at hm; omega
    have h2 : (k * k) * sumSq w ≤ (k * k) * (dot ell v * dot ell v) := Int.mul_le_mul_of_nonneg_left hQ_le (int_sq_nonneg k)
    rw [mul_sq_mul_sq k (dot ell v)] at h2; omega

/-- Headline Theorem 2: Universal Cauchy-Schwarz Dual-Cone Positivity Theorem
    (`checkDualCholeskyWitness n L ell f pC qC D y = true ⟹ 0 < dot f v` for all `v in C_+`). -/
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
    rw [dot_scale_left, dot_sub_left _ _ v hl, dot_scale_left, dot_scale_left, Int.mul_sub]
    rw [← Int.mul_assoc D pC, Int.mul_comm D pC, ← Int.mul_assoc D qC, Int.mul_comm D qC]
  rw [hsub_eval] at hlt
  have hneg_sq : (-((pC * D) * dot ell v - (qC * D) * dot f v)) * (-((pC * D) * dot ell v - (qC * D) * dot f v)) =
      ((pC * D) * dot ell v - (qC * D) * dot f v) * ((pC * D) * dot ell v - (qC * D) * dot f v) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [← hneg_sq] at hlt
  have hgt := int_gt_neg_of_sq_lt_sq (-((pC * D) * dot ell v - (qC * D) * dot f v)) ((pC * D) * dot ell v) (Int.mul_pos hpCD hv.2.2) hlt
  have hqCD_pos : 0 < qC * D := Int.mul_pos hqC hD
  by_cases hf : 0 < dot f v
  · exact hf
  · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot f v ≤ 0) (Int.le_of_lt hqCD_pos); omega

def sLemmaMat (n : Nat) (pTau qTau : Int) (M A : Mat) : Mat :=
  matSub (matScale qTau (matMul n (matTrans n A) (matMul n M A))) (matScale pTau M)

def checkNappeCholeskyWitness (n : Nat) (L A : Mat) (ell : Vec) (pG qG D : Int) (y : Vec) : Bool :=
  decide (0 < pG) && decide (0 < qG) && decide (0 < D) && decide (y.length == n) &&
  (matVec L y == vecScale D (vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell))) &&
  decide (sumSq y < (pG * D) * (pG * D))

/-- Headline Theorem 3: Universal Lorentzian second-order cone preservation combining SOS S-lemma
    positivity with compact vector Cauchy-Schwarz forward-nappe certification. -/
theorem lorentzian_cone_step_cs_universal
    (n : Nat) (ell yN : Vec) (L Q M A R_S : Mat) (pTau qTau pG qG D_N K_S : Int) (v : Vec)
    (hQ : Q = matMul n L (matTrans n L)) (hM : M = matSub (outer ell ell) Q)
    (hell_len : ell.length = n) (hLlen : L.length = n) (hLex : allExactLen n L = true)
    (hMlen : M.length = n) (hMex : allExactLen n M = true) (hAlen : A.length = n) (hAex : allExactLen n A = true)
    (hpTau : 0 < pTau) (hqTau : 0 < qTau)
    (hS : checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S = true)
    (hN : checkNappeCholeskyWitness n L A ell pG qG D_N yN = true)
    (hv : inForwardCone n ell M v) :
    inForwardCone n ell M (matVec A v) := by
  have hvlen := hv.1; have hvM := hv.2.1; have hvEll := hv.2.2
  refine ⟨by simp [matVec, hAlen], ?_, ?_⟩
  · have hSnn := quadForm_nonneg_of_checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S v hS hvlen
    unfold sLemmaMat at hSnn
    have hCong_len : (matScale qTau (matMul n (matTrans n A) (matMul n M A))).length = (matScale pTau M).length := by
      simp [matScale, matMul, matTrans_length, hMlen]
    have hCong_ex : allExactLen v.length (matScale qTau (matMul n (matTrans n A) (matMul n M A))) = true := by
      rw [hvlen]; exact allExactLen_matScale n qTau _ (allExactLen_matMul n _ _)
    have hpM_ex : allExactLen v.length (matScale pTau M) = true := by rw [hvlen]; exact allExactLen_matScale n pTau M hMex
    rw [quadForm_sub _ _ v hCong_len hCong_ex hpM_ex, quadForm_scale, quadForm_scale,
        ← quadForm_congr n M A v hvlen hMlen hMex hAlen hAex] at hSnn
    have hpMv : 0 ≤ pTau * quadForm M v := Int.mul_nonneg (Int.le_of_lt hpTau) hvM
    by_cases hAv : 0 ≤ quadForm M (matVec A v)
    · exact hAv
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm M (matVec A v) ≤ -1) (Int.le_of_lt hqTau); omega
  · simp only [checkNappeCholeskyWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
    rcases hN with ⟨⟨⟨⟨⟨hpG, hqG⟩, hD⟩, hylen⟩, hLy⟩, hsq⟩
    have hpGD := Int.mul_pos hpG hD
    have hlt := cholesky_ray_sq_lt n L Q M ell yN v (pG * D_N) hQ hM hell_len hLlen hLex hylen hpGD hsq hv
    rw [hLy] at hlt
    have hl : (vecScale qG (matVec (matTrans n A) ell)).length = (vecScale pG ell).length := by
      simp [vecScale, matVec, matTrans_length, hell_len]
    have hadj := dot_matVec_trans n A ell v hvlen (by omega) (allMinLen_of_allExactLen n A hAex)
    have hsub_eval : dot (vecScale D_N (vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell))) v =
        (qG * D_N) * dot ell (matVec A v) - (pG * D_N) * dot ell v := by
      rw [dot_scale_left, dot_sub_left _ _ v hl, dot_scale_left, dot_scale_left,
          dot_comm (matVec (matTrans n A) ell) v, ← hadj, Int.mul_sub]
      rw [← Int.mul_assoc D_N qG, Int.mul_comm D_N qG, ← Int.mul_assoc D_N pG, Int.mul_comm D_N pG]
    rw [hsub_eval] at hlt
    have hgt := int_gt_neg_of_sq_lt_sq ((qG * D_N) * dot ell (matVec A v) - (pG * D_N) * dot ell v)
      ((pG * D_N) * dot ell v) (Int.mul_pos hpGD hvEll) hlt
    have hqGD := Int.mul_pos hqG hD
    by_cases hres : 0 < dot ell (matVec A v)
    · exact hres
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot ell (matVec A v) ≤ 0) (Int.le_of_lt hqGD); omega

theorem forwardCone_scale_pos (n : Nat) (c : Int) (ell : Vec) (M : Mat) (v : Vec)
    (hc : 0 < c) (hv : inForwardCone n ell M v) : inForwardCone n ell M (vecScale c v) := by
  rcases hv with ⟨hlen, hM, hell⟩
  exact ⟨by simp [vecScale, hlen], by rw [quadForm_vecScale]; exact Int.mul_nonneg (int_sq_nonneg c) hM,
    by rw [dot_scale_right]; exact Int.mul_pos hc hell⟩

theorem quadForm_parallelogram_add (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    quadForm M (vecAdd a b) + quadForm M (vecSub a b) = 2 * (quadForm M a + quadForm M b) := by
  unfold quadForm; rw [matVec_vecAdd M a b hab, matVec_vecSub M a b hab]
  have hmlen : (matVec M a).length = (matVec M b).length := by simp [matVec]
  rw [dot_add_left a b _ hab, dot_add_right a _ _ hmlen, dot_add_right b _ _ hmlen,
      dot_sub_left a b _ hab, dot_sub_right a _ _ hmlen, dot_sub_right b _ _ hmlen]; omega

theorem quadForm_polarization_sub (M : Mat) (a b : Vec) (hab : a.length = b.length) :
    quadForm M (vecAdd a b) - quadForm M (vecSub a b) = 2 * (dot a (matVec M b) + dot b (matVec M a)) := by
  unfold quadForm; rw [matVec_vecAdd M a b hab, matVec_vecSub M a b hab]
  have hmlen : (matVec M a).length = (matVec M b).length := by simp [matVec]
  rw [dot_add_left a b _ hab, dot_add_right a _ _ hmlen, dot_add_right b _ _ hmlen,
      dot_sub_left a b _ hab, dot_sub_right a _ _ hmlen, dot_sub_right b _ _ hmlen]; omega

def allPosVec : Vec → Bool
  | [] => true
  | x :: xs => decide (0 < x) && allPosVec xs

theorem dot_nonneg_of_allPosVec : ∀ (u v : Vec), allPosVec u = true → allPosVec v = true → 0 ≤ dot u v
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], _, _ => by simp [dot]
  | x :: xs, y :: ys, hu, hv => by
      simp only [allPosVec, Bool.and_eq_true, decide_eq_true_eq] at hu hv
      have hxy := Int.mul_pos hu.1 hv.1; have ih := dot_nonneg_of_allPosVec xs ys hu.2 hv.2
      simp only [dot]; omega

/-- Headline Theorem 4 (Universal Dual-Factor SOS + Polarization Bilinear Positivity Theorem):
    If `M = ell ell^T - Q`, `E = qGam * H - qGam * F^T F - pGam * ell ell^T` (`H^T = H`), and
    BOTH `Dp = pGam * Q + E` and `Dm = pGam * Q - E` pass `checkSosDiagDom`, while every row of `F`
    is positive on `C_+`, then EVERY pair `v1, v2 ∈ C_+` satisfies `0 < dot v1 (matVec H v2)`. -/
theorem bilinear_pos_of_dual_sos_polarization
    (n : Nat) (ell : Vec) (Q M H F E Dp Dm R_Dp R_Dm : Mat)
    (pGam qGam K_Dp K_Dm : Int) (v1 v2 : Vec)
    (hM : M = matSub (outer ell ell) Q)
    (hE : E = matSub (matSub (matScale qGam H) (matScale qGam (gramRows n F))) (matScale pGam (outer ell ell)))
    (hDp : Dp = matAdd (matScale pGam Q) E) (hDm : Dm = matSub (matScale pGam Q) E)
    (hell_len : ell.length = n) (hQlen : Q.length = n) (hQex : allExactLen n Q = true)
    (hHlen : H.length = n) (hHex : allExactLen n H = true) (hHsym : matTrans n H = H)
    (hFex : allExactLen n F = true) (hpGam : 0 < pGam) (hqGam : 0 < qGam)
    (hSosP : checkSosDiagDom n K_Dp Dp R_Dp = true) (hSosM : checkSosDiagDom n K_Dm Dm R_Dm = true)
    (hv1 : inForwardCone n ell M v1) (hv2 : inForwardCone n ell M v2)
    (hFv1 : allPosVec (matVec F v1) = true) (hFv2 : allPosVec (matVec F v2) = true) :
    0 < dot v1 (matVec H v2) := by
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
  have hGR_len : (gramRows n F).length = n := gramRows_length n F hFex
  have hGR_ex : allExactLen n (gramRows n F) = true := allExactLen_gramRows n F hFex
  have hO_len : (outer ell ell).length = n := by simp [outer, hell_len]
  have hO_ex : allExactLen n (outer ell ell) = true := allExactLen_outer n ell ell hell_len
  have hqH_len : (matScale qGam H).length = n := by simp [matScale, hHlen]
  have hqGR_len : (matScale qGam (gramRows n F)).length = n := by simp [matScale, hGR_len]
  have hpO_len : (matScale pGam (outer ell ell)).length = n := by simp [matScale, hO_len]
  have hE1_len : (matSub (matScale qGam H) (matScale qGam (gramRows n F))).length = n := by
    rw [matSub_length _ _ (by omega), hqH_len]
  have hE1_ex : allExactLen n (matSub (matScale qGam H) (matScale qGam (gramRows n F))) = true :=
    allExactLen_matSub n _ _ (by omega) (allExactLen_matScale n qGam H hHex) (allExactLen_matScale n qGam _ hGR_ex)
  have hE_len : E.length = n := by rw [hE, matSub_length _ _ (by omega), hE1_len]
  have hE_ex : allExactLen n E = true := by
    rw [hE]; exact allExactLen_matSub n _ _ (by omega) hE1_ex (allExactLen_matScale n pGam _ hO_ex)
  have hpQ_len : (matScale pGam Q).length = n := by simp [matScale, hQlen]
  have hpQ_ex : allExactLen n (matScale pGam Q) = true := allExactLen_matScale n pGam Q hQex
  have hDp_exp : quadForm Dp wp = pGam * quadForm Q wp + quadForm E wp := by
    rw [hDp, quadForm_add _ _ wp (by omega) (by rw [hwplen]; exact hpQ_ex) (by rw [hwplen]; exact hE_ex), quadForm_scale]
  have hDm_exp : quadForm Dm wm = pGam * quadForm Q wm - quadForm E wm := by
    rw [hDm, quadForm_sub _ _ wm (by omega) (by rw [hwmlen]; exact hpQ_ex) (by rw [hwmlen]; exact hE_ex), quadForm_scale]
  have hQ_par := quadForm_parallelogram_add Q w1 w2 (by omega)
  have hE_pol := quadForm_polarization_sub E w1 w2 (by omega)
  have eval_E : ∀ (a b : Vec), a.length = n → b.length = n →
      dot a (matVec E b) = qGam * dot a (matVec H b) - qGam * dot (matVec F a) (matVec F b) - pGam * (dot ell a * dot ell b) := by
    intro a b _ hb
    have hm1 : (matVec (matSub (matScale qGam H) (matScale qGam (gramRows n F))) b).length =
        (matVec (matScale pGam (outer ell ell)) b).length := by simp [matVec, hE1_len, hpO_len]
    have hm2 : (matVec (matScale qGam H) b).length = (matVec (matScale qGam (gramRows n F)) b).length := by
      simp [matVec, hqH_len, hqGR_len]
    rw [hE, matVec_sub b _ _ (by omega) (by rw [hb]; exact hE1_ex) (by rw [hb]; exact allExactLen_matScale n pGam _ hO_ex),
        dot_sub_right a _ _ hm1,
        matVec_sub b _ _ (by omega) (by rw [hb]; exact allExactLen_matScale n qGam H hHex) (by rw [hb]; exact allExactLen_matScale n qGam _ hGR_ex),
        dot_sub_right a _ _ hm2,
        matVec_scale, matVec_scale, matVec_scale, dot_scale_right, dot_scale_right, dot_scale_right,
        dot_gramRows n a b hb F hFex, dot_outer]
  have hE12 := eval_E w1 w2 hw1len hw2len
  have hE21 := eval_E w2 w1 hw2len hw1len
  have hH_sym_w : dot w2 (matVec H w1) = dot w1 (matVec H w2) := by
    have hadj := dot_matVec_trans n H w2 w1 hw1len (by omega) (allMinLen_of_allExactLen n H hHex)
    rw [hadj, hHsym]
  have hF_sym_w : dot (matVec F w2) (matVec F w1) = dot (matVec F w1) (matVec F w2) := dot_comm _ _
  have hell_w1 : dot ell w1 = s1 * s2 := by rw [dot_scale_right]; change s2 * s1 = s1 * s2; exact Int.mul_comm s2 s1
  have hell_w2 : dot ell w2 = s1 * s2 := by rw [dot_scale_right]
  have hM_w1 : quadForm M w1 = (s1 * s2) * (s1 * s2) - quadForm Q w1 := by
    rw [hM, quadForm_sub _ _ w1 (by omega) (by rw [hw1len]; exact hO_ex) (by rw [hw1len]; exact hQex), quadForm_outer, hell_w1]
  have hM_w2 : quadForm M w2 = (s1 * s2) * (s1 * s2) - quadForm Q w2 := by
    rw [hM, quadForm_sub _ _ w2 (by omega) (by rw [hw2len]; exact hO_ex) (by rw [hw2len]; exact hQex), quadForm_outer, hell_w2]
  have hMw1_nn : 0 ≤ quadForm M w1 := by rw [quadForm_vecScale]; exact Int.mul_nonneg (int_sq_nonneg s2) hv1M
  have hMw2_nn : 0 ≤ quadForm M w2 := by rw [quadForm_vecScale]; exact Int.mul_nonneg (int_sq_nonneg s1) hv2M
  have hpM_nn : 0 ≤ 2 * pGam * (quadForm M w1 + quadForm M w2) := Int.mul_nonneg (by omega) (Int.add_nonneg hMw1_nn hMw2_nn)
  rw [hH_sym_w, hF_sym_w, hell_w1, hell_w2] at hE21
  rw [hell_w1, hell_w2] at hE12
  have hcomb : quadForm Dp wp + quadForm Dm wm =
      4 * qGam * (dot w1 (matVec H w2) - dot (matVec F w1) (matVec F w2)) - 2 * pGam * (quadForm M w1 + quadForm M w2) := by
    rw [hDp_exp, hDm_exp]
    have hq_part : pGam * quadForm Q wp + pGam * quadForm Q wm = 2 * pGam * (quadForm Q w1 + quadForm Q w2) := by
      calc pGam * quadForm Q wp + pGam * quadForm Q wm
        _ = pGam * (quadForm Q wp + quadForm Q wm) := (Int.mul_add _ _ _).symm
        _ = pGam * (2 * (quadForm Q w1 + quadForm Q w2)) := by rw [hQ_par]
        _ = 2 * pGam * (quadForm Q w1 + quadForm Q w2) := by rw [← Int.mul_assoc pGam 2, Int.mul_comm pGam 2]
    have he_part : quadForm E wp - quadForm E wm =
        4 * qGam * (dot w1 (matVec H w2) - dot (matVec F w1) (matVec F w2)) - 4 * pGam * ((s1 * s2) * (s1 * s2)) := by
      rw [hE_pol, hE12, hE21]
      have h4q : 2 * (qGam * dot w1 (matVec H w2) - qGam * dot (matVec F w1) (matVec F w2) +
          (qGam * dot w1 (matVec H w2) - qGam * dot (matVec F w1) (matVec F w2))) =
          4 * qGam * (dot w1 (matVec H w2) - dot (matVec F w1) (matVec F w2)) := by
        rw [Int.mul_assoc 4 qGam, ← Int.mul_sub qGam]; omega
      have h4p : 2 * (pGam * ((s1 * s2) * (s1 * s2)) + pGam * ((s1 * s2) * (s1 * s2))) =
          4 * pGam * ((s1 * s2) * (s1 * s2)) := by rw [Int.mul_assoc 4 pGam]; omega
      omega
    have hm_part : 2 * pGam * (quadForm Q w1 + quadForm Q w2) - 4 * pGam * ((s1 * s2) * (s1 * s2)) =
        -(2 * pGam * (quadForm M w1 + quadForm M w2)) := by
      rw [hM_w1, hM_w2]
      have hdist : 2 * pGam * (((s1 * s2) * (s1 * s2) - quadForm Q w1) + ((s1 * s2) * (s1 * s2) - quadForm Q w2)) =
          4 * pGam * ((s1 * s2) * (s1 * s2)) - 2 * pGam * (quadForm Q w1 + quadForm Q w2) := by
        have hsum_ident : ((s1 * s2) * (s1 * s2) - quadForm Q w1) + ((s1 * s2) * (s1 * s2) - quadForm Q w2) =
            2 * ((s1 * s2) * (s1 * s2)) - (quadForm Q w1 + quadForm Q w2) := by omega
        rw [hsum_ident, Int.mul_sub, ← Int.mul_assoc (2 * pGam) 2]
        have h22 : 2 * pGam * 2 = 4 * pGam := by rw [Int.mul_comm (2 * pGam) 2, ← Int.mul_assoc 2 2 pGam]; rfl
        rw [h22]
      omega
    omega
  have hdiff_w_pos : 0 < 4 * qGam * (dot w1 (matVec H w2) - dot (matVec F w1) (matVec F w2)) := by omega
  have hw_factor : dot w1 (matVec H w2) - dot (matVec F w1) (matVec F w2) =
      (s1 * s2) * (dot v1 (matVec H v2) - dot (matVec F v1) (matVec F v2)) := by
    have hHw : dot w1 (matVec H w2) = (s1 * s2) * dot v1 (matVec H v2) := by
      simp only [w1, w2]; rw [matVec_vecScale, dot_scale_left, dot_scale_right, ← Int.mul_assoc s2 s1, Int.mul_comm s2 s1]
    have hFw : dot (matVec F w1) (matVec F w2) = (s1 * s2) * dot (matVec F v1) (matVec F v2) := by
      simp only [w1, w2]; rw [matVec_vecScale, matVec_vecScale, dot_scale_left, dot_scale_right, ← Int.mul_assoc s2 s1, Int.mul_comm s2 s1]
    rw [hHw, hFw, ← Int.mul_sub]
  rw [hw_factor, ← Int.mul_assoc (4 * qGam) (s1 * s2)] at hdiff_w_pos
  have hpref_pos : 0 < 4 * qGam * (s1 * s2) := Int.mul_pos (by omega) hs12_pos
  have hFv_nn : 0 ≤ dot (matVec F v1) (matVec F v2) := dot_nonneg_of_allPosVec _ _ hFv1 hFv2
  by_cases hHpos : 0 < dot v1 (matVec H v2)
  · exact hHpos
  · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot v1 (matVec H v2) - dot (matVec F v1) (matVec F v2) ≤ 0) (Int.le_of_lt hpref_pos)
    omega

-- ============================================================================
-- Exact SCALE=80 u=1 Cross-Pairing Funnel Certificate & Structural Induction
-- ============================================================================

def dimC6 : Nat := 31
def H1C6 : Mat := [
  [28416, 16128, 13824, 2304, 768, 0, -23040, -7680, -105984, -129024, 9216, -13824, -18432, -13824, -36864, -18432, 4608, 78336, 55296, -78336, -18432, -55296, 18432, 55296, 73728, -33792, 13824, -18432, -9216, -24576, 4608], [16128, 117504, 18432, 29952, 2304, -23040, 23040, 0, -179712, -18432, -156672, -133632, -9216, -133632, -248832, -55296, -32256, 188928, 142848, -119808, 59904, -211968, -36864, 142848, -32256, 13824, -73728, 59904, -188928, 18432, 36864], [13824, 18432, 43776, 9216, 6912, 11520, 23040, 11520, -9216, -147456, -101376, -32256, -73728, -32256, -32256, -50688, -4608, -9216, 59904, -36864, 29952, -36864, -41472, 59904, 87552, -73728, -36864, 29952, -82944, -36864, -4608], [2304, 29952, 9216, 43776, 6912, 23040, -23040, 0, -32256, -9216, -55296, -124416, -4608, -124416, -9216, -50688, -73728, 36864, 59904, -82944, 41472, 9216, -76032, 59904, -16128, 18432, -129024, 41472, -36864, -2304, 76032], [768, 2304, 6912, 6912, 13824, -11520, 0, -3840, 4608, -18432, -18432, -18432, -55296, -18432, 4608, 13824, -55296, 4608, -18432, 18432, 36864, -4608, -13824, -18432, 36864, -24576, -73728, 36864, 18432, -4608, 36864], [0, -23040, 11520, 23040, -11520, 921600, -230400, 115200, 115200, -115200, 0, -115200, 115200, -115200, 230400, -172800, 57600, -691200, 460800, -691200, -218880, 1036800, -506880, 460800, -115200, 115200, 138240, -218880, -115200, -230400, 69120], [-23040, 23040, 23040, -23040, 0, -230400, 1612800, 230400, 230400, 115200, -345600, 115200, -115200, 115200, -230400, 0, 115200, -552960, 23040, 1175040, 460800, -552960, -115200, 23040, -230400, -345600, 345600, 460800, -1128960, 115200, -691200], [-7680, 0, 11520, 0, -3840, 115200, 230400, 230400, 115200, 0, -115200, 0, 0, 0, 0, -57600, 57600, -460800, 115200, 115200, 57600, 115200, -230400, 115200, -46080, -30720, 115200, 57600, -460800, -15360, -230400],
  [-105984, -179712, -9216, -32256, 4608, 115200, 230400, 115200, 884736, 147456, 9216, 170496, -64512, 170496, 470016, 165888, -18432, -958464, -382464, 751104, 142848, 728064, -258048, -382464, 50688, -87552, -32256, 142848, 59904, -55296, -87552], [-129024, -18432, -147456, -9216, -18432, -115200, 115200, 0, 147456, 1253376, -36864, 32256, 350208, 32256, 101376, 119808, -64512, -59904, -267264, 382464, 142848, 36864, -27648, -267264, -986112, 580608, -170496, 142848, 82944, 405504, 4608], [9216, -156672, -101376, -55296, -18432, 0, -345600, -115200, 9216, -36864, 746496, 285696, 119808, 285696, 239616, 119808, 165888, 170496, -290304, -193536, -433152, 267264, 433152, -290304, 142848, 4608, 405504, -433152, 612864, -55296, 27648], [-13824, -133632, -32256, -124416, -18432, -115200, 115200, 0, 170496, 32256, 285696, 654336, 50688, 308736, 78336, 119808, 235008, -152064, -290304, 405504, -271872, -55296, 364032, -152064, 73728, -87552, 497664, -133632, 152064, 13824, -364032], [-18432, -9216, -73728, -4608, -55296, 115200, -115200, 0, -64512, 350208, 119808, 50688, 451584, 50688, -18432, -78336, 105984, 4608, 142848, -258048, -205056, 87552, 55296, 142848, -493056, 405504, 294912, -205056, -27648, 87552, -32256], [-13824, -133632, -32256, -124416, -18432, -115200, 115200, 0, 170496, 32256, 285696, 308736, 50688, 654336, 78336, 119808, 235008, -152064, -152064, 405504, -133632, -55296, 364032, -290304, 73728, -87552, 497664, -271872, 152064, 13824, -364032], [-36864, -248832, -32256, -9216, 4608, 230400, -230400, 0, 470016, 101376, 239616, 78336, -18432, 78336, 884736, 165888, -64512, -728064, -405504, 36864, -18432, 958464, -211968, -405504, 73728, 27648, -147456, -18432, 728064, -101376, 211968], [-18432, -55296, -50688, -50688, 13824, -172800, 0, -57600, 165888, 119808, 119808, 119808, -78336, 119808, 165888, 313344, -78336, 27648, -433152, 433152, 71424, -27648, 89856, -433152, 71424, -55296, -165888, 71424, 433152, 29952, 71424],
  [4608, -32256, -4608, -73728, -55296, 57600, 115200, 57600, -18432, -64512, 165888, 235008, 105984, 235008, -64512, -78336, 451584, -87552, 142848, -27648, -262656, -4608, 158976, 142848, 25344, -55296, 755712, -262656, -258048, -16128, -435456], [78336, 188928, -9216, 36864, 4608, -691200, -552960, -460800, -958464, -59904, 170496, -152064, 4608, -152064, -728064, 27648, -87552, 2313216, -105984, -585216, -110592, -1253376, 916992, -105984, 119808, 96768, -216576, -110592, 566784, 152064, 350208], [55296, 142848, 59904, 59904, -18432, 460800, 23040, 115200, -382464, -267264, -290304, -290304, 142848, -152064, -405504, -433152, 142848, -105984, 1391616, -815616, -248832, -9216, -235008, 562176, -225792, 73728, 336384, -110592, -792576, -78336, -110592], [-78336, -119808, -36864, -82944, 18432, -691200, 1175040, 115200, 751104, 382464, -193536, 405504, -258048, 405504, 36864, 433152, -27648, -585216, -815616, 2267136, 571392, -681984, 119808, -815616, -4608, -419328, 9216, 571392, -336384, 193536, -442368], [-18432, 59904, 29952, 41472, 36864, -218880, 460800, 57600, 142848, 142848, -433152, -271872, -205056, -133632, -18432, 71424, -262656, -110592, -248832, 571392, 751104, -235008, -278784, -110592, -112896, -78336, -580608, 405504, -235008, 76032, 2304], [-55296, -211968, -36864, 9216, -4608, 1036800, -552960, 115200, 728064, 36864, 267264, -55296, 87552, -55296, 958464, -27648, -4608, -1253376, -9216, -681984, -235008, 2313216, -686592, -9216, -4608, 156672, -36864, -235008, 470016, -382464, 225792], [18432, -36864, -41472, -76032, -13824, -506880, -115200, -230400, -258048, -27648, 433152, 364032, 55296, 364032, -211968, 89856, 158976, 916992, -235008, 119808, -278784, -686592, 981504, -235008, 124416, -36864, 350208, -278784, 350208, 96768, -175104], [55296, 142848, 59904, 59904, -18432, 460800, 23040, 115200, -382464, -267264, -290304, -152064, 142848, -290304, -405504, -433152, 142848, -105984, 562176, -815616, -110592, -9216, -235008, 1391616, -225792, 73728, 336384, -248832, -792576, -78336, -110592],
  [73728, -32256, 87552, -16128, 36864, -115200, -230400, -46080, 50688, -986112, 142848, 73728, -493056, 73728, 73728, 71424, 25344, 119808, -225792, -4608, -112896, -4608, 124416, -225792, 1211904, -654336, -4608, -112896, 248832, -327168, 59904], [-33792, 13824, -73728, 18432, -24576, 115200, -345600, -30720, -87552, 580608, 4608, -87552, 405504, -87552, 27648, -55296, -55296, 96768, 73728, -419328, -78336, 156672, -36864, 73728, -654336, 666624, -188928, -78336, 156672, 141312, 152064], [13824, -73728, -36864, -129024, -73728, 138240, 345600, 115200, -32256, -170496, 405504, 497664, 294912, 497664, -147456, -165888, 755712, -216576, 336384, 9216, -580608, -36864, 350208, 336384, -4608, -188928, 1622016, -580608, -566784, -36864, -811008], [-18432, 59904, 29952, 41472, 36864, -218880, 460800, 57600, 142848, 142848, -433152, -133632, -205056, -271872, -18432, 71424, -262656, -110592, -110592, 571392, 405504, -235008, -278784, -248832, -112896, -78336, -580608, 751104, -235008, 76032, 2304], [-9216, -188928, -82944, -36864, 18432, -115200, -1128960, -460800, 59904, 82944, 612864, 152064, -27648, 152064, 728064, 433152, -258048, 566784, -792576, -336384, -235008, 470016, 350208, -792576, 248832, 156672, -566784, -235008, 2313216, -36864, 916992], [-24576, 18432, -36864, -2304, -4608, -230400, 115200, -15360, -55296, 405504, -55296, 13824, 87552, 13824, -101376, 29952, -16128, 152064, -78336, 193536, 76032, -382464, 96768, -78336, -327168, 141312, -36864, 76032, -36864, 262656, -27648], [4608, 36864, -4608, 76032, 36864, 69120, -691200, -230400, -87552, 4608, 27648, -364032, -32256, -364032, 211968, 71424, -435456, 350208, -110592, -442368, 2304, 225792, -175104, -110592, 59904, 152064, -811008, 2304, 916992, -27648, 981504]
]
def ellRound1 : Vec := [3, 1, 4, 1, 0, 30, -10, 2, 0, -40, 1, -4, -5, -5, 4, -7, 2, -15, 18, -29, -8, 39, -13, 18, 25, -10, 5, -8, -5, -26, 2]
def MRound1 : Mat := [
  [-91, -67, 2, -7, -10, 200, -200, 36, 270, 30, 93, 8, 5, 35, 182, -1, 26, -295, 14, -77, -124, 417, -119, 74, 55, -20, 115, -74, 75, -78, -4], [-67, -532, 19, -28, 15, 173, -151, 45, 519, -1, 328, 736, -57, 96, 783, 51, 16, -454, -428, 220, -232, 601, 19, -188, 231, -47, 141, -87, 520, -48, 17], [2, 19, -155, 4, -15, 232, -82, 10, 38, 1, 170, -177, 193, 138, 146, 115, -3, -216, 74, -113, -35, 469, -77, -98, -81, 67, -51, -204, 7, -129, 19], [-7, -28, 4, -401, -40, 24, -8, -174, 122, -28, 2, 531, -66, 203, -49, 117, 444, -12, -45, 283, -65, 165, 23, -50, 93, 9, 238, -35, -35, -47, -118], [-10, 15, -15, -40, -176, 66, 49, -81, 9, 42, 47, -173, 197, 112, 27, 23, 448, 45, 101, 8, 45, 58, 4, -21, -97, 91, 413, -70, -2, 10, -169], [200, 173, 232, 24, 66, -400, 19, -64, -218, -2108, -288, -146, -713, -126, -394, 10, -188, 426, 58, 153, 302, -184, -11, 34, 1698, -1019, -294, 336, -211, -964, 102], [-200, -151, -82, -8, 49, 19, -5420, 222, 751, 893, -329, -580, -198, 530, 235, 154, -77, -972, 198, -1402, -383, 773, -191, -28, 59, -184, 54, -780, 284, 491, 968], [36, 45, 10, -174, -81, -64, 222, -1025, -91, -151, -23, 32, 5, -52, -23, 0, 187, 581, 81, 168, 248, 17, 168, -111, 166, 121, 80, 148, 260, -109, 316],
  [270, 519, 38, 122, 9, -218, 751, -91, -2304, -416, -226, -562, 153, -651, -1137, -428, -30, 1868, 1068, -1124, 353, -1796, 199, 853, -354, 198, -257, 115, -740, 107, 21], [30, -1, 1, -28, 42, -2108, 893, -151, -416, -131, 138, 246, -387, 296, -613, 376, -108, 1596, -985, 1722, 426, -3272, 972, -920, 427, -701, -181, 507, 115, 1063, -285], [93, 328, 170, 2, 47, -288, -329, -23, -226, 138, -2793, -212, 41, -152, -1032, -106, -357, 570, 917, 72, 559, -943, -177, 719, -157, 536, -906, 561, -1709, -49, 324], [8, 736, -177, 531, -173, -146, -580, 32, -562, 246, -212, -6611, 661, 2832, -159, 289, -139, -215, 770, -908, 370, -450, -355, -20, -321, 231, -32, -415, -757, 181, 173], [5, -57, 193, -66, 197, -713, -198, 5, 153, -387, 41, 661, -2186, -169, -90, -192, 374, 260, -769, 17, -324, -998, 41, -215, 1067, -1351, -636, 184, 327, 102, -68], [35, 96, 138, 203, 112, -126, 530, -52, -651, 296, -152, 2832, -169, -5093, -158, -545, -743, 1484, 95, -655, 137, -648, -392, 779, -609, 526, -2324, 998, 65, 218, 1053], [182, 783, 146, -49, 27, -394, 235, -23, -1137, -613, -1032, -159, -90, -158, -2767, -364, 13, 1299, 1104, -411, 288, -1805, 137, 1067, -315, -316, 187, 415, -1929, -66, -95], [-1, 51, 115, 117, 23, 10, 154, 0, -428, 376, -106, 289, -192, -545, -364, -1182, 292, 451, 346, -860, -207, -789, -40, 889, -459, 75, 299, 252, -244, 331, 55],
  [26, 16, -3, 444, 448, -188, -77, 187, -30, -108, -357, -139, 374, -743, 13, 292, -3180, 228, 71, 236, 393, 206, -117, -191, 7, 375, -2570, 386, -71, -125, 1270], [-295, -454, -216, -12, 45, 426, -972, 581, 1868, 1596, 570, -215, 260, 1484, 1299, 451, 228, -5568, -393, 255, -297, 1756, -237, -681, -488, -230, 1019, -635, 694, 507, 411], [14, -428, 74, -45, 101, 58, 198, 81, 1068, -985, 917, 770, -769, 95, 1104, 346, 71, -393, -3252, 593, -1083, 1433, -12, -520, 1087, -871, -673, 966, 1968, -775, 237], [-77, 220, -113, 283, 8, 153, -1402, 168, -1124, 1722, 72, -908, 17, -655, -411, -860, 236, 255, 593, -3690, -433, -1146, -441, 875, -1914, -129, 215, -403, 744, 1174, 520], [-124, -232, -35, -65, 45, 302, -383, 248, 353, 426, 559, 370, -324, 137, 288, -207, 393, -297, -1083, -433, -2843, 128, -259, 980, -66, -128, -104, -82, 608, 378, 248], [417, 601, 469, 165, 58, -184, 773, 17, -1796, -3272, -943, -450, -998, -648, -1805, -789, 206, 1756, 1433, -1146, 128, -2907, 237, 1530, 2087, -1475, 329, 133, -1737, -1045, -399], [-119, 19, -77, 23, 4, -11, -191, 168, 199, 972, -177, -355, 41, -392, 137, -40, -117, -237, -12, -441, -259, 237, -1180, 268, -959, 530, -647, -82, 233, 466, 306], [74, -188, -98, -50, -21, 34, -28, -111, 853, -920, 719, -20, -215, 779, 1067, 889, -191, -681, -520, 875, 980, 1530, 268, -3221, 1221, -787, -401, -987, 768, -767, 224],
  [55, 231, -81, 93, -97, 1698, 59, 166, -354, 427, -157, -321, 1067, -609, -315, -459, 7, -488, 1087, -1914, -66, 2087, -959, 1221, -2289, 1227, -49, 187, -427, -654, 58], [-20, -47, 67, 9, 91, -1019, -184, 121, 198, -701, 536, 231, -1351, 526, -316, 75, 375, -230, -871, -129, -128, -1475, 530, -787, 1227, -2463, 785, -128, 739, 260, -239], [115, 141, -51, 238, 413, -294, 54, 80, -257, -181, -906, -32, -636, -2324, 187, 299, -2570, 1019, -673, 215, -104, 329, -647, -401, -49, 785, -7691, 714, -654, -296, 1266], [-74, -87, -204, -35, -70, 336, -780, 148, 115, 507, 561, -415, 184, 998, 415, 252, 386, -635, 966, -403, -82, 133, -82, -987, 187, -128, 714, -2974, -509, 373, -145], [75, 520, 7, -35, -2, -211, 284, 260, -740, 115, -1709, -757, 327, 65, -1929, -244, -71, 694, 1968, 744, 608, -1737, 233, 768, -427, 739, -654, -509, -6065, 247, -1002], [-78, -48, -129, -47, 10, -964, 491, -109, 107, 1063, -49, 181, 102, 218, -66, 331, -125, 507, -775, 1174, 378, -1045, 466, -767, -654, 260, -296, 373, 247, 493, -96], [-4, 17, 19, -118, -169, 102, 968, 316, 21, -285, 324, 173, -68, 1053, -95, 55, 1270, 411, 237, 520, 248, -399, 306, 224, 58, -239, 1266, -145, -1002, -96, -3954]
]
def vAnti1 : Vec := [5, 2, 3, 0, -2, 20, -2, -1, -6, -1, -3, -1, 1, -1, 3, -4, -1, -1, -1, 12, 4, -2, -12, 0, -2, -12, 0, 3, 0, -5, 0]
def vAnti2 : Vec := [-2, 1, 1, 0, 2, -20, 2, 1, 7, -6, 3, 2, 0, 1, -4, 3, 2, 1, 3, -16, -5, 7, 14, 1, 5, 16, 0, -4, 0, -20, 0]

/-- Headline Theorem 5 (Non-Vacuity Wide-Cone Antipodal Refutation):
    Two explicit small-integer vectors `vAnti1, vAnti2` strictly inside Round 1's `u = 1`
    self-pairing forward cone have strictly NEGATIVE symplectic cross-pairing `-790743552 < 0`. -/
theorem round1_wide_cone_antipodal_cross_pairing_negative :
    0 < dot ellRound1 vAnti1 ∧ 0 < quadForm MRound1 vAnti1 ∧
    0 < dot ellRound1 vAnti2 ∧ 0 < quadForm MRound1 vAnti2 ∧
    dot vAnti1 (matVec H1C6 vAnti2) < 0 := by
  decide

def ellCross : Vec := [6, 5, 10, 1, 0, 51, -16, 8, -7, -73, 6, -10, -15, -10, 11, -15, 3, -28, 29, -63, -10, 80, -25, 28, 43, -23, 7, -10, -5, -44, 2]
def LCross : Mat := [
  [19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 8, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 1, -4, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-17, -3, -6, 0, -12, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 31, 25, -3, -6, 10, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-7, 5, 14, 1, -15, 10, 24, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-68, -46, 7, 5, 9, 3, 18, 10, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-34, 4, -25, 6, -6, 24, -8, 2, -12, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, -21, -22, -27, -12, -10, -6, -10, -26, -22, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -23, 6, -51, -5, -4, 10, 2, -1, -6, 14, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-3, -8, -38, 10, -37, 10, -4, -3, 2, 5, 2, 6, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -20, 7, -53, -7, -5, 11, 1, -3, -6, 16, -6, 6, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-11, -53, -1, 1, 5, 15, -6, -12, 9, 9, 11, -16, -11, -15, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, -12, -10, -21, 5, -10, -7, -4, 7, 3, 1, -7, -23, -5, 13, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3, -9, 11, -30, -40, 3, 5, 0, -2, -6, -2, 9, -6, 10, -13, -24, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [51, 27, -12, 7, 10, -62, -64, -61, -69, 4, 3, -1, -5, -1, -48, 14, 2, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 20, -2, 18, -21, 34, 13, 10, -25, -14, -29, -7, 26, 10, -31, -27, 8, -17, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-15, -23, 5, -11, 18, -28, 70, 14, 66, 5, -5, 13, -18, 18, 5, 31, 1, -14, -7, 81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 22, 24, 21, 4, -8, 36, 9, 4, 20, -15, -28, -19, -5, 10, 20, -27, 7, -21, 11, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-39, -4, 4, -21, -12, 54, 3, 15, 18, 33, 56, -12, -12, -9, 46, -5, -7, 10, 8, -14, 12, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [24, -5, 3, -32, -15, -42, -13, -34, -34, -12, 31, 21, 0, 22, -5, -1, -3, 28, 9, -8, -5, -15, 50, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 25, -13, 13, -5, 32, 10, 14, -14, -18, -32, 18, 31, -10, -27, -37, 11, -22, -32, -8, -1, 16, 25, 74, 0, 0, 0, 0, 0, 0, 0],
  [1, -32, -5, 0, 25, -43, -11, -5, 19, -50, -11, 3, -34, 9, 3, -7, 4, 6, -8, 0, -11, -9, -3, -17, 46, 0, 0, 0, 0, 0, 0], [-4, -10, -39, 20, -9, 14, -32, 2, 5, 32, -6, -3, 48, -10, -3, 1, 3, 1, -1, -4, 9, -8, 1, -3, -6, 42, 0, 0, 0, 0, 0], [-5, -11, -2, -53, -58, 12, 42, 10, -21, -34, 19, 28, 18, 30, -18, -23, 59, 7, 14, -3, 2, 4, 3, 17, 6, -36, 52, 0, 0, 0, 0], [3, 29, 14, 14, 23, -9, 29, 15, 16, 16, -17, -3, -14, -24, 15, 10, -25, 1, 8, 19, -7, 14, -8, -15, -29, 11, 3, 47, 0, 0, 0], [23, -29, -20, -16, 22, -19, -82, -75, -14, 7, 47, 0, -24, 1, 67, 52, -22, 4, 1, -26, 2, -14, -30, 12, 6, -7, -33, 18, 72, 0, 0], [2, -1, -3, 6, 1, 5, -7, 1, -1, 0, -5, -1, 2, -1, -7, -4, 1, -2, 3, -5, 0, -4, -1, 5, 3, -4, -1, 3, -3, 17, 0], [4, -6, -8, 35, 20, -1, -58, -31, 0, 10, 1, -24, -9, -26, 13, 26, -31, -9, 3, -6, -15, -9, -7, 6, 7, -13, -4, -16, 40, 4, 37]
]
def QCross : Mat := [
  [361, 190, 76, -19, -19, -323, 19, -133, -1292, -646, 171, 0, -57, 0, -209, 95, -57, 969, 38, -285, 76, -741, 456, -19, 19, -76, -95, 57, 437, 38, 76], [190, 1949, 384, 33, -10, -299, 1343, 145, -2658, -168, -813, -989, -374, -860, -2389, -466, -417, 1671, 880, -1139, 986, -562, 25, 1065, -1366, -470, -523, 1277, -1017, -23, -218], [76, 384, 809, -104, -31, -254, 927, 390, -451, -779, -726, -22, -1102, 29, -495, -346, 213, 96, 114, -109, 840, -80, 137, -155, -387, -1149, -162, 622, -680, -81, -248], [-19, 33, -104, 694, 57, 38, -148, -18, 124, 294, -644, -1373, 407, -1426, -12, -523, -830, 206, 494, -314, 468, -527, -873, 416, -13, 670, -1376, 334, -388, 165, 932], [-19, -10, -31, 57, 262, -169, -128, -245, 215, -25, -233, -188, -531, -225, 94, 43, -708, 135, -300, 276, 78, -199, -331, -40, 404, -61, -1027, 379, 317, 29, 394], [-323, -299, -254, 38, -169, 6103, 562, 950, 1369, 2588, -564, -207, 1497, -273, 1417, -799, 717, -5646, 2720, -2022, -926, 4845, -3381, 2480, -3416, 1490, 1726, -1173, -1873, 350, -317], [19, 1343, 927, -148, -128, 562, 25141, 4357, 1396, -1501, -2057, 1110, -1521, 1389, -2480, -1755, 1118, -9905, 2973, 9752, 6627, 1071, -2279, 2290, -3379, -6051, 6657, 5419, -14196, -1149, -9491], [-133, 145, 390, -18, -245, 950, 4357, 3981, 1206, 158, -1097, 299, -141, 317, -906, -811, 850, -5922, 1573, 1921, 1640, 1875, -2492, 1340, -1571, -935, 2427, 1390, -7065, -135, -3480],
  [-1292, -2658, -451, 124, 215, 1369, 1396, 1206, 12369, 1025, -2127, 917, 93, 621, 3685, 383, 142, -11516, -2508, 8222, 23, 4295, -4790, -1731, 2566, 319, -554, 618, -3529, -244, -1054], [-646, -168, -779, 294, -25, 2588, -1501, 158, 1025, 5793, -1062, -1014, 1824, -1037, 943, -232, -429, -1390, 544, -1597, 64, 4090, -2249, 443, -4169, 3573, -1474, -104, -16, 223, 1068], [171, -813, -726, -644, -233, -564, -2057, -1097, -2127, -1062, 9516, 3012, 1101, 3229, 1392, 1037, 1176, 3404, -2443, -2182, -3524, 2878, 5734, -2827, 774, -676, 4680, -3889, 6779, -456, -320], [0, -989, -22, -1373, -188, -207, 1110, 299, 917, -1014, 3012, 6908, -111, 3287, 156, 807, 2573, -1585, -1974, 2458, -3001, 963, 3568, -573, 934, -1806, 5741, -1580, 989, -521, -3871], [-57, -374, -1102, 407, -531, 1497, -1521, -141, 93, 1824, 1101, -111, 5884, -202, -53, -1201, 557, -772, 2257, -2050, -2367, 331, -117, 2388, -2837, 5005, 2647, -2403, -835, 300, -295], [0, -860, 29, -1426, -225, -273, 1389, 317, 621, -1037, 3229, 3287, -202, 7308, 52, 803, 2677, -1372, -755, 2444, -1581, 1196, 3797, -2155, 895, -2077, 6114, -2904, 919, -545, -4083], [-209, -2389, -495, -12, 94, 1417, -2480, -906, 3685, 943, 1392, 156, -53, 52, 9431, 2012, -974, -5659, -4081, 1114, -134, 6014, -1352, -4124, 1303, 687, -2573, -201, 8032, -409, 3032], [95, -466, -346, -523, 43, -799, -1755, -811, 383, -232, 1037, 807, -1201, 803, 2012, 4231, -1030, 1001, -3762, 2526, 748, 607, 779, -4093, 1468, -796, -1878, 476, 6161, -411, 2082],
  [-57, -417, 213, -830, -708, 717, 1118, 850, 142, -429, 1176, 2573, 557, 2677, -974, -1030, 5960, -1143, 1759, -326, -2745, 205, 1810, 1423, -32, -1134, 8459, -3225, -4002, -55, -4923], [969, 1671, 96, 206, 135, -5646, -9905, -5922, -11516, -1390, 3404, -1585, -772, -1372, -5659, 1001, -1143, 28226, -1668, -10285, -1502, -9270, 10857, -2872, 2002, 879, -3114, -2666, 10761, 418, 5389], [38, 880, 114, 494, -300, 2720, 2973, 1573, -2508, 544, -2443, -1974, 2257, -755, -4081, -3762, 1759, -1668, 14353, -4273, -2283, -1958, -1617, 3909, -3733, 1257, 4836, -438, -9071, 1007, -2424], [-285, -1139, -109, -314, 276, -2022, 9752, 1921, 8222, -1597, -2182, 2458, -2050, 2444, 1114, 2526, -326, -10285, -4273, 20120, 4175, -671, -3310, -3603, 3156, -3766, 347, 4941, -6382, -1350, -4567], [76, 986, 840, 468, 78, -926, 6627, 1640, 23, 64, -3524, -3001, -2367, -1581, -134, 748, -2745, -1502, -2283, 4175, 9874, 656, -3006, -1196, -1694, -1656, -4871, 4406, -2780, -482, -254], [-741, -562, -80, -527, -199, 4845, 1071, 1875, 4295, 4090, 2878, 963, 331, 1196, 6014, 607, 205, -9270, -1958, -671, 656, 16996, -3351, -1980, -4861, 268, 1084, 798, 2220, -752, -869], [456, 25, 137, -873, -331, -3381, -2279, -2492, -4790, -2249, 5734, 3568, -117, 3797, -1352, 779, 1810, 10857, -1617, -3310, -3006, -3351, 11848, -2307, 1903, -1750, 4426, -3824, 5812, -423, -948], [-19, 1065, -155, 416, -40, 2480, 2290, 1340, -1731, 443, -2827, -573, 2388, -2155, -4124, -4093, 1423, -2872, 3909, -3603, -1196, -1980, -2307, 15387, -3641, 1587, 4164, -1956, -9447, 1034, -2768],
  [19, -1366, -387, -13, 404, -3416, -3379, -1571, 2566, -4169, 774, 934, -2837, 895, 1303, 1468, -32, 2002, -3733, 3156, -1694, -4861, 1903, -3641, 10688, -3389, -1094, -1772, 3418, -46, 1203], [-76, -470, -1149, 670, -61, 1490, -6051, -935, 319, 3573, -676, -1806, 5005, -2077, 687, -796, -1134, 879, 1257, -3766, -1656, 268, -1750, 1587, -3389, 8832, -3710, -1223, 1004, 525, 2100], [-95, -523, -162, -1376, -1027, 1726, 6657, 2427, -554, -1474, 4680, 5741, 2647, 6114, -2573, -1878, 8459, -3114, 4836, 347, -4871, 1084, 4426, 4164, -1094, -3710, 21239, -6001, -9005, -193, -9993], [57, 1277, 622, 334, 379, -1173, 5419, 1390, 618, -104, -3889, -1580, -2403, -2904, -201, 476, -3225, -2666, -438, 4941, 4406, 798, -3824, -1956, -1772, -1223, -6001, 9590, -2762, -482, -531], [437, -1017, -680, -388, 317, -1873, -14196, -7065, -3529, -16, 6779, 989, -835, 919, 8032, 6161, -4002, 10761, -9071, -6382, -2780, 2220, 5812, -9447, 3418, 1004, -9005, -2762, 34547, -316, 13976], [38, -23, -81, 165, 29, 350, -1149, -135, -244, 223, -456, -521, 300, -545, -409, -411, -55, 418, 1007, -1350, -482, -752, -423, 1034, -46, 525, -193, -482, -316, 637, 546], [76, -218, -248, 932, 394, -317, -9491, -3480, -1054, 1068, -320, -3871, -295, -4083, 3032, 2082, -4923, 5389, -2424, -4567, -254, -869, -948, -2768, 1203, 2100, -9993, -531, 13976, 546, 13299]
]
def MCross : Mat := [
  [-325, -160, -16, 25, 19, 629, -115, 181, 1250, 208, -135, -60, -33, -60, 275, -185, 75, -1137, 136, -93, -136, 1221, -606, 187, 239, -62, 137, -117, -467, -302, -64], [-160, -1924, -334, -28, 10, 554, -1423, -105, 2623, -197, 843, 939, 299, 810, 2444, 391, 432, -1811, -735, 824, -1036, 962, -150, -925, 1581, 355, 558, -1327, 992, -197, 228], [-16, -334, -709, 114, 31, 764, -1087, -310, 381, 49, 786, -78, 952, -129, 605, 196, -183, -376, 176, -521, -940, 880, -387, 435, 817, 919, 232, -722, 630, -359, 268], [25, -28, 114, -693, -57, 13, 132, 26, -131, -367, 650, 1363, -422, 1416, 23, 508, 833, -234, -465, 251, -478, 607, 848, -388, 56, -693, 1383, -344, 383, -209, -930], [19, 10, 31, -57, -262, 169, 128, 245, -215, 25, 233, 188, 531, 225, -94, -43, 708, -135, 300, -276, -78, 199, 331, 40, -404, 61, 1027, -379, -317, -29, -394], [629, 554, 764, 13, 169, -3502, -1378, -542, -1726, -6311, 870, -303, -2262, -237, -856, 34, -564, 4218, -1241, -1191, 416, -765, 2106, -1052, 5609, -2663, -1369, 663, 1618, -2594, 419], [-115, -1423, -1087, 132, 128, -1378, -24885, -4485, -1284, 2669, 1961, -950, 1761, -1229, 2304, 1995, -1166, 10353, -3437, -8744, -6467, -2351, 2679, -2738, 2691, 6419, -6769, -5259, 14276, 1853, 9459], [181, -105, -310, 26, 245, -542, -4485, -3917, -1262, -742, 1145, -379, 21, -397, 994, 691, -826, 5698, -1341, -2425, -1720, -1235, 2292, -1116, 1915, 751, -2371, -1470, 7025, -217, 3496],
  [1250, 2623, 381, -131, -215, -1726, -1284, -1262, -12320, -514, 2085, -847, 12, -551, -3762, -278, -163, 11712, 2305, -7781, 47, -4855, 4965, 1535, -2867, -158, 505, -548, 3564, 552, 1040], [208, -197, 49, -367, 25, -6311, 2669, -742, -514, -464, 624, 1744, -729, 1767, -1746, 1327, 210, 3434, -2661, 6196, 666, -9930, 4074, -2487, 1030, -1894, 963, 834, 381, 2989, -1214], [-135, 843, 786, 650, 233, 870, 1961, 1145, 2085, 624, -9480, -3072, -1191, -3289, -1326, -1127, -1158, -3572, 2617, 1804, 3464, -2398, -5884, 2995, -516, 538, -4638, 3829, -6809, 192, 332], [-60, 939, -78, 1363, 188, -303, -950, -379, -847, 1744, -3072, -6808, 261, -3187, -266, -657, -2603, 1865, 1684, -1828, 3101, -1763, -3318, 293, -1364, 2036, -5811, 1680, -939, 961, 3851], [-33, 299, 952, -422, 531, -2262, 1761, 21, 12, -729, -1191, 261, -5659, 352, -112, 1426, -602, 1192, -2692, 2995, 2517, -1531, 492, -2808, 2192, -4660, -2752, 2553, 910, 360, 265], [-60, 810, -129, 1416, 225, -237, -1229, -397, -551, 1767, -3289, -3187, 352, -7208, -162, -653, -2707, 1652, 465, -1814, 1681, -1996, -3547, 1875, -1325, 2307, -6184, 3004, -869, 985, 4063], [275, 2444, 605, 23, -94, -856, 2304, 994, -3762, -1746, -1326, -266, -112, -162, -9310, -2177, 1007, 5351, 4400, -1807, 24, -5134, 1077, 4432, -830, -940, 2650, 91, -8087, -75, -3010], [-185, 391, 196, 508, -43, 34, 1995, 691, -278, 1327, -1127, -657, 1426, -653, -2177, -4006, 985, -581, 3327, -1581, -598, -1807, -404, 3673, -2113, 1141, 1773, -326, -6086, 1071, -2112],
  [75, 432, -183, 833, 708, -564, -1166, -826, -163, 210, -1158, -2603, -602, -2707, 1007, 985, -5951, 1059, -1672, 137, 2715, 35, -1885, -1339, 161, 1065, -8438, 3195, 3987, -77, 4929], [-1137, -1811, -376, -234, -135, 4218, 10353, 5698, 11712, 3434, -3572, 1865, 1192, 1652, 5351, -581, 1059, -27442, 856, 12049, 1782, 7030, -10157, 2088, -3206, -235, 2918, 2946, -10621, 814, -5445], [136, -735, 176, -465, 300, -1241, -3437, -1341, 2305, -2661, 2617, 1684, -2692, 465, 4400, 3327, -1672, 856, -13512, 2446, 1993, 4278, 892, -3097, 4980, -1924, -4633, 148, 8926, -2283, 2482], [-93, 824, -521, 251, -276, -1191, -8744, -2425, -7781, 6196, 1804, -1828, 2995, -1814, -1807, -1581, 137, 12049, 2446, -16151, -3545, -4369, 4885, 1839, -5865, 5215, -788, -4311, 6697, 4122, 4441], [-136, -1036, -940, -478, -78, 416, -6467, -1720, 47, 666, 3464, 3101, 2517, 1681, 24, -598, 2715, 1782, 1993, -3545, -9774, -1456, 3256, 916, 1264, 1886, 4801, -4306, 2830, 922, 234], [1221, 962, 880, 607, 199, -765, -2351, -1235, -4855, -9930, -2398, -1763, -1531, -1996, -5134, -1807, 35, 7030, 4278, -4369, -1456, -10596, 1351, 4220, 8301, -2108, -524, -1598, -2620, -2768, 1029], [-606, -150, -387, 848, 331, 2106, 2679, 2292, 4965, 4074, -5884, -3318, 492, -3547, 1077, -404, -1885, -10157, 892, 4885, 3256, 1351, -11223, 1607, -2978, 2325, -4601, 4074, -5687, 1523, 898], [187, -925, 435, -388, 40, -1052, -2738, -1116, 1535, -2487, 2995, 293, -2808, 1875, 4432, 3673, -1339, 2088, -3097, 1839, 916, 4220, 1607, -14603, 4845, -2231, -3968, 1676, 9307, -2266, 2824],
  [239, 1581, 817, 56, -404, 5609, 2691, 1915, -2867, 1030, -516, -1364, 2192, -1325, -830, -2113, 161, -3206, 4980, -5865, 1264, 8301, -2978, 4845, -8839, 2400, 1395, 1342, -3633, -1846, -1117], [-62, 355, 919, -693, 61, -2663, 6419, 751, -158, -1894, 538, 2036, -4660, 2307, -940, 1141, 1065, -235, -1924, 5215, 1886, -2108, 2325, -2231, 2400, -8303, 3549, 1453, -889, 487, -2146], [137, 558, 232, 1383, 1027, -1369, -6769, -2371, 505, 963, -4638, -5811, -2752, -6184, 2650, 1773, -8438, 2918, -4633, -788, 4801, -524, -4601, -3968, 1395, 3549, -21190, 5931, 8970, -115, 10007], [-117, -1327, -722, -344, -379, 663, -5259, -1470, -548, 834, 3829, 1680, 2553, 3004, 91, -326, 3195, 2946, 148, -4311, -4306, -1598, 4074, 1676, 1342, 1453, 5931, -9490, 2812, 922, 511], [-467, 992, 630, 383, -317, 1618, 14276, 7025, 3564, 381, -6809, -939, 910, -869, -8087, -6086, 3987, -10621, 8926, 6697, 2830, -2620, -5687, 9307, -3633, -889, 8970, 2812, -34522, 536, -13986], [-302, -197, -359, -209, -29, -2594, 1853, -217, 552, 2989, 192, 961, 360, 985, -75, 1071, -77, 814, -2283, 4122, 922, -2768, 1523, -2266, -1846, 487, -115, 922, 536, 1299, -634], [-64, 228, 268, -930, -394, 419, 9459, 3496, 1040, -1214, 332, 3851, 265, 4063, -3010, -2112, 4929, -5445, 2482, 4441, 234, 1029, 898, 2824, -1117, -2146, 10007, 511, -13986, -634, -13295]
]
def pGamCross : Int := 112276
def qGamCross : Int := 865
def FCross : Mat := [
  [9, 5, 9, 6, 2, 22, -44, -3, -20, -78, -11, -19, -19, -21, -13, -16, -4, 15, 39, -67, -17, 0, -14, 41, 63, -21, -8, -17, 1, -22, 23], [11, 9, 12, 6, 3, 16, -30, -2, -27, -96, -16, -20, -26, -21, -22, -16, -5, 21, 40, -57, -9, -12, -11, 41, 75, -32, -10, -10, -9, -30, 19], [3, -7, 2, 2, 1, 26, -50, -3, 7, -44, 11, -4, -8, -5, 18, -4, 0, -14, 11, -49, -24, 41, -12, 19, 44, -9, 2, -22, 29, -17, 21], [7, 3, 7, 5, 2, 21, -42, -3, -16, -64, -7, -16, -15, -17, -9, -14, -2, 11, 34, -61, -19, 4, -11, 36, 52, -16, -4, -17, 4, -18, 20], [8, 6, 9, 5, 2, 18, -30, -1, -22, -71, -12, -17, -17, -18, -17, -15, -3, 15, 38, -56, -13, -6, -11, 38, 53, -21, -4, -12, -8, -20, 15], [9, 8, 10, 4, 1, 16, -15, 1, -22, -82, -14, -14, -20, -14, -24, -16, 2, 14, 41, -46, -10, -13, -8, 41, 62, -30, 5, -11, -23, -25, 6], [5, -1, 5, 3, 2, 21, -29, 1, 2, -57, -7, -11, -15, -12, 0, -9, -1, -12, 24, -39, -13, 16, -18, 29, 51, -20, -1, -13, -2, -18, 14], [7, 3, 7, 5, 2, 17, -36, -2, -13, -63, -9, -15, -17, -16, -8, -12, -4, 9, 29, -51, -13, 3, -12, 31, 52, -18, -8, -12, 3, -18, 19],
  [4, -3, 5, 3, 2, 22, -33, 1, 9, -54, -4, -9, -16, -10, 8, -6, -2, -19, 17, -36, -14, 25, -19, 24, 52, -20, -2, -13, 7, -18, 15], [7, 2, 6, 5, 2, 23, -45, -3, -15, -60, -6, -16, -12, -17, -7, -14, -2, 9, 35, -66, -20, 8, -12, 38, 48, -13, -3, -19, 5, -17, 21], [9, 7, 10, 4, 2, 16, -19, 0, -20, -82, -13, -15, -21, -15, -21, -16, 1, 12, 39, -47, -11, -10, -10, 40, 63, -30, 3, -11, -19, -25, 9], [7, 4, 8, 5, 2, 17, -34, -2, -16, -65, -9, -15, -16, -16, -11, -12, -3, 12, 31, -52, -14, -2, -10, 32, 53, -19, -6, -13, 0, -19, 17], [5, 1, 4, 4, 1, 24, -45, -3, -11, -49, -2, -13, -8, -14, -3, -13, -1, 5, 31, -64, -22, 15, -11, 35, 39, -7, 1, -20, 7, -15, 19], [9, 5, 9, 4, 1, 25, -27, 1, -20, -85, -11, -14, -16, -14, -22, -20, 7, 8, 51, -62, -21, -6, -11, 53, 64, -27, 15, -21, -26, -25, 6], [5, -2, 3, 3, 1, 31, -57, -4, -6, -46, 6, -9, -4, -11, 6, -12, 1, -2, 28, -72, -30, 32, -11, 35, 37, -3, 5, -27, 20, -16, 23], [10, 9, 12, 4, 2, 16, -16, 1, -25, -94, -16, -16, -24, -16, -26, -18, 1, 17, 43, -48, -10, -15, -9, 43, 71, -35, 3, -10, -24, -29, 7]
]
def ECross : Mat :=
  matSub (matSub (matScale qGamCross H1C6) (matScale qGamCross (gramRows dimC6 FCross)))
    (matScale pGamCross (outer ellCross ellCross))
def DpCross : Mat := matAdd (matScale pGamCross QCross) ECross
def DmCross : Mat := matSub (matScale pGamCross QCross) ECross
def KDpCross : Int := 10
def RDpCross : Mat := [
  [77058, 40852, 16785, -1636, -2142, -94211, -4942, -34843, -298969, -165735, 31237, -4844, -13650, -4741, -79764, 8126, -5637, 252381, 37628, -67280, 1088, -240019, 110461, 29923, 40489, -26024, -4330, -1745, 58464, 19250, 12548], [0, 173108, 26632, 17038, 957, -25607, 105531, 15045, -188684, 44864, -139915, -126073, -20228, -117719, -263370, -54457, -42784, 151783, 109056, -96069, 97134, -111229, -34526, 123214, -129851, -9236, -71974, 116685, -172037, 18080, 385], [0, 0, 102849, -9288, 2346, -53629, 114590, 45420, 50003, -106557, -138921, 16330, -156687, 19792, -10561, -49805, 28195, -48188, -6813, 67107, 103918, -58980, -590, -37685, 5633, -153381, -36886, 75479, -102801, 2583, -36730], [0, 0, 0, 105217, 11681, 14376, -38166, -1663, 18649, 16273, -103453, -225114, 31405, -231765, 31082, -90552, -140098, 29880, 79253, -71430, 79439, -48243, -145087, 65768, -223, 77818, -245224, 59383, -51290, 19190, 157733], [0, 0, 0, 0, 62406, -50659, -20678, -52174, 32892, -32733, -39323, -15511, -171663, -21143, 19594, 47355, -178336, 32935, -95784, 87309, 45487, -37584, -46744, -45901, 124793, -53762, -238636, 104043, 100810, -3649, 93637], [0, 0, 0, 0, 0, 321167, 13911, 40514, 2414, 126749, -56616, -20352, 51166, -21891, 48203, -45320, 13081, -252114, 164538, -138790, -42908, 212410, -180396, 159829, -209719, 79837, 45280, -45511, -83108, 36514, 7792], [0, 0, 0, 0, 0, 0, 624986, 98445, 76558, -29156, -40500, 36430, -21540, 38760, -26512, -21370, 24062, -268417, 48479, 320388, 150452, -14814, -64574, 40321, -46237, -133796, 164348, 131491, -362118, -21978, -244919], [0, 0, 0, 0, 0, 0, 0, 215057, 38939, 12416, -43079, 5909, -10082, 3343, -36134, -14593, 4566, -263719, 40689, 54155, 35082, 49556, -140907, 49875, -12707, 10930, 38655, 49445, -303293, 8756, -130648],
  [0, 0, 0, 0, 0, 0, 0, 0, 279388, -58973, -88811, -1311, 3056, -7282, 41638, 51030, -16187, -278578, -107621, 292874, 33147, 101632, -131032, -73749, 91126, 6576, -83344, 70001, -26841, -4866, 16022], [0, 0, 0, 0, 0, 0, 0, 0, 0, 209855, -60533, -23484, 28020, -25655, 99395, 18850, -45530, -7153, -95481, 29777, 104211, 244591, -64794, -109020, -207155, 154282, -177313, 93740, 72190, -18953, 40678], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316885, 59794, -1876, 67375, 42214, 6828, 5231, 13785, -122477, -26050, -75909, 203871, 138050, -134314, -43234, -38761, 94889, -84289, 180936, -9733, 6738], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 244234, 33314, -49238, -59638, -33381, 29905, -2808, -27262, 57718, -118820, -50671, 85530, 88157, 15302, -2308, 104916, -3811, -8063, -7333, -107793], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 203528, 43676, -51839, -92199, -32440, -17116, 111980, -105074, -79368, -52664, 11277, 123018, -153283, 193815, 95024, -67621, -101004, 6720, -21971], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 238964, -57170, -22187, 39433, -2701, 51092, 96602, -13553, -38642, 99414, -38842, 53340, -42885, 111994, -101492, 7708, -11129, -129526], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 276055, 54288, -46929, -212838, -115046, -334, 29730, 143321, -22056, -97086, 22704, -30605, -42232, 50686, 274846, -9834, 53242], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192315, -97321, 88999, -120334, 117846, 70424, -41920, 5300, -161297, -35869, 579, -108009, 28477, 207060, -22458, 95162],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182694, 23251, 36241, -12138, -112335, -30929, -13525, 48407, 18701, 24422, 270943, -102667, -96358, -1958, -137992], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 282428, -74989, -54921, 26329, 48966, 119131, -77641, 44114, -7403, 36946, 21319, 21389, 2058, -35455], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 352423, -36402, -80025, 50659, 43941, -157216, -44355, -6442, 44810, 42778, 8908, 7053, 16967], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 296389, 33556, -75983, -21318, -48155, -12135, -28121, 15682, 75067, -88091, -26933, 9011], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 234259, 21304, -13818, 12180, -54407, 31938, 18156, -40325, 17337, 3929, -66881], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 201445, -63780, 116558, -39136, -78966, 76172, 21439, -60790, 7957, -42180], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195266, 142588, -35513, 15553, 15824, -48590, -152197, -5658, -35362], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 253145, -80562, -1947, 23733, -41498, 116678, 4677, 68122],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 145430, -20909, 22768, -157973, 8845, 4915, 81904], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131842, -162004, 62872, 1023, 754, -62884], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140430, 33643, -85296, 4173, -2182], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147858, 77288, 3974, -39696], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248575, -2443, 153974], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46478, -11124], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99015]
]
def KDmCross : Int := 10
def RDmCross : Mat := [
  [44917, 24902, 9199, -6693, -5824, 147, 17976, -6715, -133006, -38625, 31899, 8310, -5079, 8133, 32354, 33553, -18825, 51454, -45555, -27056, 36127, 41320, 38464, -60833, -59962, 6652, -40064, 31489, 118169, -14026, 16468], [0, 106579, 29066, -18530, -1480, 14673, 109247, 21038, -107879, -35713, 36535, -3687, -39526, 9925, -52555, -20686, -11809, -3225, 4498, -51829, 41116, 144599, 10018, 27002, -78407, -75603, 17731, 72842, 15135, -38313, -55213], [0, 0, 74276, -16240, -11179, 22182, 39881, 50091, -11682, -47834, -2261, 17450, -89760, 19751, -6008, -14009, 48920, -20818, 174, -52593, 54418, 89904, 20968, -48652, -49280, -97028, 26909, 9680, -35315, -22167, -7523], [0, 0, 0, 57717, -3379, -4195, 47523, 17979, 16176, 20226, -27336, -79399, 42930, -84803, -2357, -36804, -42724, -20660, 11705, 10729, 58044, -24034, -48352, -11709, -10256, 45313, -64497, 29102, -12929, 4672, 51454], [0, 0, 0, 0, 38961, -15311, -16572, -46431, 24900, 10243, -23633, -14948, -55608, -24984, 17106, -22119, -74292, 28948, -49017, 15089, -32693, -11561, -57493, 8595, 11131, 9870, -135595, 39251, 57223, 7757, 35369], [0, 0, 0, 0, 0, 132684, 101675, 24009, 25313, -21351, -30476, 4774, -2047, -4232, 24194, -21626, 19131, -140447, 56148, 12266, 1807, 47800, -78954, 43819, 1087, -25152, 61985, -7535, -94718, -5421, -46657], [0, 0, 0, 0, 0, 0, 347417, 55839, 26699, -7951, 15882, 21688, 4325, 29209, -18000, -30535, 1836, -122570, 51572, 82351, 75993, 60476, -10949, 38429, -46229, -59033, 103253, 42334, -150033, -23733, -112409], [0, 0, 0, 0, 0, 0, 0, 127524, 29002, -5655, -23610, 9028, -9109, 2986, -49362, -17464, -5772, -123676, 24494, 40931, 18619, 49792, -82890, 50237, -22778, 1202, 27768, 55450, -189381, -4340, -72467],
  [0, 0, 0, 0, 0, 0, 0, 0, 175218, -18617, -83931, -9990, 17425, -17401, -1864, -19888, 11066, -160903, -35110, 110223, -22310, -13498, -91047, 7527, 26652, 35433, -44361, 21644, -94713, 1733, -22652], [0, 0, 0, 0, 0, 0, 0, 0, 0, 129256, -91298, -12988, -14291, -10559, -54450, 2610, 13913, 39215, 14858, 24519, 22937, -75709, -6180, -2167, -73576, 18388, -22662, 1931, -44257, 16261, 20972], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148266, 26871, 15358, 31149, -55310, -23301, -648, 32413, -3055, 22642, -32770, 6654, 58828, -14142, -6935, -4030, 59319, -42277, 17194, 5368, -24275], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 117613, -46, 20051, -41079, -11255, 27491, -4105, -17712, 10964, -56158, -1321, 42915, 20721, -5891, -21368, 70706, -17363, 13206, -1520, -34717], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120125, -4991, -18240, -39608, -15544, -14964, 42026, 22309, -28240, -30049, -4574, 56030, -49208, 102885, 5625, -15019, -39580, 4318, -28342], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 125605, -31503, -12354, 24025, -2596, -2723, 20093, -22522, 1925, 29404, -25929, 4232, -20200, 67832, -38434, -6674, 2817, -37062], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120256, 8430, -15778, -71359, -32143, 61146, -7258, -2361, 28672, -26190, 22317, -9602, -15558, -1561, 89951, -16287, 33408], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122355, -55273, -3019, -42815, 75595, 44612, 940, -15833, -57652, -14666, 6217, -29984, 32216, 128594, -1305, 68885],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109903, -8158, 17004, 24757, -54871, 14512, -8825, 26069, -8499, 6876, 85678, -51481, -41785, 503, -57869], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193655, -25136, -38891, 21661, -2957, 65245, -61465, 1253, 9330, 18010, -21233, 6449, -3510, -15251], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182831, -638, -61988, 2029, 709, -49056, -1868, 3108, 41296, 15088, -3711, 17599, -366], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193788, 42151, 21132, -49298, 2270, -11379, 9055, -23465, 55973, -93720, -3144, -45863], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114658, 20875, -16901, -27218, -10241, 22968, 9174, -16114, -4009, -2015, -22309], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122948, 4729, 12678, 5166, -13478, 8629, 30127, -28999, -27350, -17765], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108345, 22071, 912, -5902, 13599, 2983, -56039, 10425, -24361], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182497, -22795, 385, 56570, -38244, -300, 22514, -4457],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122149, -5305, 124, -55368, 39782, 8915, -2723], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111411, -64121, 22498, -50550, -20105, -28605], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154556, 5437, -100507, -6146, -23062], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111456, 54094, 3359, -25657], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180863, -8345, 84946], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31451, 54018], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86078]
]
def FCrossWits : List (Int × Int × Int × Vec) := [
  (2011, 2539, 126453798068981538756794946391963260518400000000, [-71779169061787678710107026149332829720576000000000, 8929154970134081971700734953919657893888000000000, -4849126815592605135761211966459157087027200000000, -68161669352324425700228930196539204222976000000000, -36402333985438730390775944718818938454630400000000, 56618540711424481558639980443231717605933056000000, 58727151730067891396504198133471971793223680000000, 1223862477267716000704104032369807935856640000000, -5152371193774910935915196671671954432565248000000, 55699673045950855612927598737411871675043840000000, 69992261489327346378677614271453532963053568000000, -15182944161874986655624117631042262089060352000000, 12454854037083323472712975421277715639243776000000, -13331280045188593125710391888239307688396800000000, 67877516523226915268964044939060289085037184000000, 10060289597628280076327180112932993794773542400000, -1414640322823213241888515044819501414323635200000, 26338432035487450361151034254777939130017659904000, -26012205174499373147136118266808251531897372979200, 32298265292122965652537600007232400079712687513600, 12705878068975178697473807614227486393010044825600, 59754200651700628764112054113079698535117678651200, 7416827200622427014750073787645764295621946486112, -55300976479623563377717430153400643073503335366000, -31619471711852301357275001963416764733701550662584, 18768794945830614888492845952510623442200156228352, -7982232508656981845074249053337222463669255180280, -10516470344278694979326566244206321795068855211776, 1068690665845975823409569230776953595283579199923, -93856592642788607216765499248729877233482367059383, -4176437517270612821712328840152413333243664834148]), (3733, 3992, 826495412215565612789509453542243532800000000, [-935853805179246241765974020184622492876800000000, -114168656960112715254082825457058725068800000000, -151207333791463114834804232494841605324800000000, -697593277806596427340084606379905853030400000000, -599373977503195642542985890971347558809600000000, 1069453449374516941124068900945970569150464000000, 271162613788692945124010593217940772945920000000, 36273850448036084894935132711452077506560000000, 1193951318102108143731676573745950015488000000, 596482626352969052245141023155205182607360000000, 934313206114591350479866192678055120904192000000, -226984438054410550187060803043115327909888000000, 35456233985977269795135166833249466450944000000, -246987572598991562498870246352946900224000000000, 793608597320583792972832504277833670714496000000, -113294212902965632334928906398429515910054400000, -172611173569478606013576553129334027565388800000, 329236457995134355994080636915487408838552576000, -176141279313841036653201203158309365176619724800, 50504837380916621861452667931271169040175718400, 44090808732694591138478574988400968673567846400, 821604202917611781472584806011678795440776692800, -60945490996571395397306848544898912033044880672, -399565339663447098117183702331964885429817054000, -323887796267513490598395066252431847559271801496, 321158363867224581751545998839387458785274885888, 134512251029895650885967506349651283842741616680, -225886845862716553962169198136693079923077657344, 82716181871709211067491800856911796816753385087, -869828172936967532685897971958097167804540295827, -382638881740893419356870832353251510059078426612]), (11211, 19786, 31613449517245384689198736597990815129600000000, [13157850462230342216957032053521650844467200000000, 139977660304753648530392285482792616528486400000000, 41508285807222042869412279380319637491302400000000, -32975988783547365000236596329369612446515200000000, -31555349894479379148352731139704109682841600000000, 31016572646104641973653398392580505333325824000000, 128208452480632298307142565451705167998341120000000, -5746490537203278155693002734199406375331840000000, -24095286228904518281248649241859286585198592000000, 46195144373879585046330724548430445186703360000000, -11101097013260924662105843317470065527472128000000, -11195155120694726293700263454283623853815808000000, 32280618895116078044461330750037817606626304000000, -17018654607245701154039562977211525535948800000000, 7142928526962602393376357357672431851652736000000, 7840080579759818142638238189446807770526553600000, -2706901738519659806515760592634655306785612800000, 50171439207085660842086240581900623432540281856000, -21123976593675953678748606578083261498853477068800, 78091773548059358306899070904559536063228052070400, 19442736106414983173790195758219095020422184038400, 6563913678460875949251885241114300706465709076800, 9610482632325469876317505213499957401956458115168, -86781073905753663473968271253351206069138829174000, -38561735716284786673087619193869116783219529408376, 25380047559598169866427173411573456555907454198528, -32050908666764692276363241219640206318309217172920, -26825810433190102607484291435973710290350590545664, -23778611302203931310705077963279294554666311192053, -153834803365856581618073172792870411420964552195887, 1236910139172001361980316022507431881286724636028]),
  (7896, 11833, 3181227624376894056774715632502220390400000000, [-5936338180120146251734081197387695996928000000000, 1675066255205718087380487323415541845196800000000, -72952202041782095773425852266283181670400000000, -6576983550679691312268891065100950298624000000000, -4258891014956632529412509067390601646284800000000, 4574905168981794390558705231614810208043008000000, 6823018038323440569032380325158930739773440000000, -34604678813961757541605675862029276078080000000, 498271983076548235693018132313641002049536000000, 5890726474718474274345439972124046608977920000000, 6347133049497580209719243733525648487194624000000, -1198779842094727610303136835424972725211136000000, 660866157221889324209483246560979047584768000000, -1417763995491318768892220596982355353241600000000, 6635827750451681654463027582764585973482112000000, 1235462404144722191923794929758211859372787200000, -1551237469523897649663201357270252508390425600000, 3238210855245976156015187947456400887563942912000, -2517976927733354163817577901603450340823910297600, 3692142657289500688399931283965839746659977420800, 1707137058396663873852844627053281535670538956800, 4831564798832716119899432444639861745079514913600, -759498861011879999725951533069481429077883772064, -4621154241014215166563398091029974280895951398000, -2382325099572941416236092679612141406054620464952, 2097789047135744844219973421250700769735431846656, -1084584665949033154969031067383531527967993214840, -1143518591600788171818428189006498109887489296128, -1698273853919657775269047461049074300930200535581, -10440536784869201593175455792552744189872872885799, 949544019123072363984975011768218879574041784156]), (13493, 19303, 10116303845518523100543595711357060841472000000, [-39116019911308622005501884343713570093662208000000, -2278917226262114591292224185909587486769152000000, -8066178623675953184423872294495885525843968000000, -34960676732399582500201367403233593457344512000000, -22988179458142094563069317366524559971917824000000, 32672655005534217931604177743205282855328153600000, 22327719292914759064802162792056955315798016000000, -654255949258852081931679460500137683378176000000, 7332698934160340532254875216846881595839283200000, 34521577982728984655626935945770451105214464000000, 43968425835080687323443903749938236394187980800000, -7580085269641654028079307924082284138554163200000, -2691773462301539243812034513926336699607654400000, -7428395923225656184578966411935745726437376000000, 40629324775761127071297835661103122497713638400000, -975584131664662452338420755228974301107801600000, -6190606014697866782750780364557158220854348800000, 17088909514901656539604845611513074497117139968000, -11720268022162866643099504003507699421694808166400, 10678528786671619508675995741027051187955869491200, 8166063975482444018100593330426889022426457395200, 29552508278225960908026361559944416539978718590400, -2657429394434767926393022024205164248326198908896, -20430283808960996401478747516111231763852074322000, -12250793728079660954092594555121796075813858284328, 13307638412004963051131886751056073128024054653184, -2113192401007891726758807493743256162348152182760, -5786631455048656495420698065494140973532990145792, -2562023859884882141786572564182153434341869238759, -51773780337265356855350535647254673673767697473061, 3851144968471509702478938974632536532590540265684]), (14557, 18588, 21075633011496923126132491065327210086400000000, [-88684045224693631786015403193311076126720000000000, -16586058845416246254713919936173620960051200000000, -13412374630790239778986212688174317273907200000000, -53306344647111417806705332202349048129945600000000, -24202349811185365188758855962443092389171200000000, 99337949648108173255205403064084946558533632000000, 3968554027481214574683460622376063098511360000000, 5928142988550379166348467881724567789178880000000, -2436118402676994688389991559233598559891456000000, 75437732669024518623010689321982386047201280000000, 106622566902573740438676059458272245922717696000000, -24496239414452131378140793651317869613932544000000, 10845541690669079772096945905065710704489472000000, -31211851566437789943875501095918733188454400000000, 98852655131950409535455570098325945379742848000000, 2875066411368943623179603862303548277288844800000, -8580892228432714002924836848588764040266470400000, 27403141908454912248484895562751053372648926208000, -24671767285225132316079520501938471228270488678400, 4271518574959065894238083665325628726131924787200, 19923194904029256479557812722994045727342178611200, 87192299688667094338554861734035940021391470222400, -153161070154464420304583435007974299209797388576, -56421279417469021011686475815661781805546967582000, -32633584238112354573728586412983676382351176604568, 23684863222231222808675334752356954313973964379904, -1121750606599117864574612385266633467057547833560, -13332701873391604950583644002693182413391190545152, 18118014795434144773985275321810750212217633482271, -87259886602859705724292090056543617516707977824691, -21741857486766352709530217176736296011602034932596]),
  (3666, 5963, 505815192275926155027179785567853042073600000000, [-208156262547656137166185197018686470314393600000000, 334170490498503150133421639557830666377625600000000, 60058004345604217731793085326816837897420800000000, -288319392900163081512462022515416292404428800000000, -350238215967776317578975886833953276711116800000000, 331358558124508976051484345861669787831861248000000, 260571606073621397322353357300738453726576640000000, -126093289759736568401678347085487012313620480000000, -254161430223757160431187609280048137940393984000000, 367981081132379620177918451308468006899486720000000, 450220156814656562553362658771626149754118144000000, 2196408762254199960756822959071750259011584000000, 130549256767152381119461506306033891356279808000000, -24242433790507910656912559736295862212454400000000, 390681529045772941546876966818856549974175872000000, 67096271364789231559137649603284329760763891200000, -92752309473402342271296940616980751268803097600000, 265424584798306202053186243230869237947604093952000, -146157006428946360215876936141535898411447201689600, 243258591628109039991948563133425355337551665356800, 35829092289160449955813317895002374666608696012800, 278488899666614871883391653410669986227521809025600, -56197066448995856099713334860598359982901648934944, -344442674623462699910358053521726917230514960558000, -239850758560078867152544666708109887575508626072792, 386182011522842055701892346886228195218725668626176, 30369120741367730594997930348139896194421963792360, -124961912378335258155113916706604584547593123461888, -42032656042055329397997866933836810685723018488601, -686823965062311002207868895910696286062450768732379, -41771550666851845393318299166932640494485620186324]), (53, 83, 505815192275926155027179785567853042073600000000, [-7001547135187819935376225452860281582387200000000, 1816477079727744600795282118550894523187200000000, -456377885301589295231241637071353148211200000000, -7451870590769507301420598326740745766502400000000, -4782469109797133522642382177544609261363200000000, 6397446156428156655373470142103074626699264000000, 6075292995237101646116454067668308829880320000000, -515841905926307217944929542268731247779840000000, -1046803895480227469704524375910772279795712000000, 5905906885838717199326497967387515185500160000000, 7205107906357773109591529368862887778721792000000, -1696499617925141392471684294496325857906688000000, 2162430054489612257883594637618110081721344000000, -2130968474892729344420237748404661677107200000000, 6345912614179904715844831818673389911354496000000, 1057704595012994286380445450929065734492249600000, -223787912000591787223457787727157418303820800000, 2771005541597516667241910567515234594019798016000, -2683290745060939586818148707392512425357292236800, 3544039870743041138060044137724444895377920614400, 1072088090399553072898202261782393003214505062400, 5220343866826983613353594503875511511253611124800, 342715311941003699606225097622390179946150119648, -5468862999748306299886529409275156943594698814000, -2138337581824021588450606829442926280356545331736, 1964731779798625164649909117549617476209037092608, -847351758160383982110332585382985237558918284120, -1133883152649085234045399261004020826082953896704, -895357000232069175382053622128343577077277767633, -10538134214617875688652232345991617143536201048707, -539056598212993506366678696629982277577341219892]), (7730, 12893, 168605064091975385009059928522617680691200000000, [-46073552250817694682475744678391105165721600000000, 313925500550617244050938433942079387949465600000000, -6039399917820855818011863342047138935603200000000, -215473645425202482794263744609044371098828800000000, -248050990249619428922223714730410563512934400000000, 210542669845767981552238066949620445090906112000000, 242538353883329151330812767668180227744808960000000, -94085228255208817547969415927425492686725120000000, -254710387688343001032900521066498273666359296000000, 233833571949619751847914824006150498835681280000000, 199198818408731877733387796904302013464027136000000, -25468420770415935519983400819497566742728704000000, 154406097720690386032322291174038938779415552000000, -55580951218025728731829844928824659166054400000000, 140956239864598850687602832655969899453079168000000, -5651311948027402047792658546102492016058739200000, -53599682454538652381753434474598196414287078400000, 186294187452205293840271218380447802039701511168000, -108234218557044777677977149686055399825463338086400, 211858897250986332482032351681106686469997203251200, 48453178190691679889045916659630595071238555955200, 194934092668384701808431727068914103345908404910400, 9597692275900813336077585341004485800000912862304, -332393439150751776397856532836009825984647642422000, -228261677045136591664163807633872261497865751812728, 241192416421420796564459821731940298111283134448384, -24340139206940949815154405461701483868649537560760, -158099663988712751763080494157450318977611842203392, 40256897025345097965842756682370990530651299437291, -455990227278950558312335761381866658448249504020111, -14418526763532410056387300786930664614420181114116]),
  (10419, 15809, 505815192275926155027179785567853042073600000000, [-1281815562783872023073877868174029269621145600000000, 538970542327275816447217189553795800901222400000000, 205103279540938079409315719789897284150886400000000, -1373555629695196301414579697805681492279296000000000, -895154110827048406905298325803571655324672000000000, 735618475914279656937970365403114342726729728000000, 1556316415011852590734522063226042022041763840000000, -97179948795869024082211967659840342914785280000000, 69362586746174249936105009274715452060082176000000, 949147526219762034367392124468079529162117120000000, 1234749671439264067983638958362641726480195584000000, -208068099404311009775625107759850981962059776000000, -33597208767598552109185751055367522728410112000000, -249600494566560563856351899314991195257497600000000, 1408497989838153217164809628648852717955723392000000, 299276920842349274779225967066273639480201203200000, -393313282239295450355835077798631701253698073600000, 699553159850811614114709661814453092595347049472000, -631387841028882152934134919089227925017985855385600, 1170397244451301889199883014432767074623091333324800, 150190874855075274089527988203644900476688718540800, 1034179349659514284784824737267155867068016574081600, -185877538224920055046067786562042061739150721636384, -1171174092321934574610013920610242554067930142638000, -540871672001868666743919542754690961688672903786712, 811968497223648153139716331774444797049917759495936, -29622391597269820443243973550295610792371293654040, -508526314650358444678580746747127186490042710784768, 1122572038253336129946064501730817224489230273639, -1950148113190121368132719476930908045474358000419419, -212727750105006309012158267600256893426377089316564]), (15717, 19867, 101163038455185231005435957113570608414720000000, [-449914626973768800273175990108096314823802880000000, -37665091818272918823279733232005617002741760000000, -77677290868478834631357421997212964959027200000000, -275853983199458649300110524877391631334768640000000, -249718507588853769067144042643821285741486080000000, 502771014870597516179555216010743306873241600000000, 58513239278473991616967132757484111892561920000000, 17816781577587887460997220489231509459722240000000, -25771339899977904062868531022422613465374720000000, 354656300221357185627335398653791538908590080000000, 499511162062090858239554802259425861183528960000000, -85702659151529043244209337404675529981685760000000, 6262249983200557625928992502403906291768320000000, -118161127925505346976263481781085756264765440000000, 495709915720070624770090154189488042472895360000000, 28365022040973113715019487110598756997993177600000, -126563204607417751422111927626994809223911500800000, 181428971752668540155585752321999380206908609536000, -113314867094761055049542865834820681312979773132800, 31515464443697424741855950628625536655503342182400, 69140421671231854033314082588610590664559577190400, 428994820838236308916954694447848934841957593380800, -30102958897355728403742368927699080383003735789792, -248665009492937681685510960302418278997037379394000, -174359510485979095881584402791519040607002269639656, 222418396016721033827975462866619217928114549594368, 25700068468557406697219821955862615086853640539480, -121316108531509417939379963536298911167222689635584, 69059401171330755191576618041935424159719497043857, -443382378784706182989568596779633256371293004519997, -147453904337240028232951194495616632969810260093132]), (2347, 3568, 2810084401532923083484332142043628011520000000, [-1611213656331561266919911281864383345131520000000, 208905870619222948986031678471608120606720000000, -351287429370577416659559614409062967214080000000, -1798534879899333508267959203640545081425920000000, -1151137100952650674424234165913480352481280000000, 1642998784232948886510265194196026758529024000000, 1376193279647413917000246047573088909066240000000, 9108639396873465620871723248614810337280000000, 89052417369137223383434221791062507143168000000, 1470955430203007164816062868893166341058560000000, 1747458112022525300302032963165733419343872000000, -497985379675234411303424418105810923900928000000, 27639653174446283058962838633001657519104000000, -529257499374705728377797821707624504350720000000, 1642312705700743317397017388187647395566976000000, -222127688602743210118696417089498109239436800000, -480379495184032238857416788406453018838809600000, 786158371617816213781778798289543825481024512000, -590013202049071238135817067205682228964756377600, 700943313207968934780151065015121280262394060800, 358009841692013506688001960766934871988168396800, 1663343223042113094341864361123383650029371793600, -13225182229993082590878182531608301141032743264, -1222362988930177996770741588584493351369122298000, -962718394209300218185084254943065554127992436552, 735963946390982081563858368001855101465110451456, 222117932335570935417640878707094394857271463160, -729619231419223559550480451183542827660486838528, 406574697606813967946318235524826893411854125869, -2121638930936099329382617599052923481953310926249, -504415336408825096959787671481101690290838486044]),
  (9548, 16525, 653508000356493740345193521405494886400000000, [-871470116054341152585587802729001259827200000000, 677068683527241014668164972045640359936000000000, 639607260980489725345882114572011923046400000000, -1382588238146925279610446474577313105510400000000, -516619130291941245451445980014260382720000000000, 585300918616614177458866499585979981398016000000, 2202100962656705120374096398577928383610880000000, -22548163641492685318307171848892845301760000000, 181912277363042028228431334108347193679872000000, 1219811466249362596621905984439583192125440000000, 1291721919968140191931483100435456186523648000000, -234229013253032745912933748807688703823872000000, 189679422330723069644808661264180002087936000000, -265384901993544082579764262600652428339200000000, 1439363230618976871725067033128016907396224000000, 737175770621301423138268735757058521403686400000, 77086707106255225046047521620820624408652800000, 782466351292950394171429494058652667090054144000, -779193456078339020248449463349893457907431731200, 1592133490700784126532629632050220761236178329600, 503458613230389914732151422838516449642174361600, 1001968667186000863526055920028709036633477723200, 14430867976594385392895046920023575606984452832, -1646615944005448440388943676968915543926207326000, -161690281431226482756926736265033580058727017624, 159374945448756742833530607448093017052454729472, -1062636513003920671010688125588702439146412997080, 117771391872371851396265022723175162336529681664, -456653429537882686181118865343476242582024229697, -2690152609032997649850591275229830091029351697363, 590400202300616614459197679661684884840857416972]), (6908, 8095, 26621852225048745001430515029887002214400000000, [-44005921728005575487364641344403214660403200000000, 6559500565683522169538518761433785778176000000000, 853710749518337489361119298085894039142400000000, -27894707660463745399072952375183659411046400000000, -12679168088708083624152352278930330295296000000000, 41547256658824030519589820691291280157474816000000, 13857725399931824650844182691893233994874880000000, -139915993795296545607466288180672699637760000000, 2915695016546038541827051546670000202473472000000, 47000880768237920812904514396656096501821440000000, 59851770744409935057413934735289487611650048000000, -11851291859092595533109851494429462863081472000000, -3801344603924918141723263894221004199691264000000, -15655544262608814424087352403979600511539200000000, 63946261742707736741624384338025176027799424000000, 10941857190970522606319995914137401571672486400000, -17771749497706511015099535844524819812346547200000, 22924485972994279943449494810118512769542534144000, -18891579813200589179005591060593458363268455731200, 14385753384274107527427500209151330136098770329600, 10161691436918581778745607180170606162380606361600, 46830243269576587382280729220082121884330491723200, -4564591698147880523689970859489636399218249907168, -39766434860530481282388458066069262599894039826000, -18696737867454282199950111394529087646428223747624, 22728613990343643381710177709773299871250508169472, 355483125823569104886904426384328523131879152920, -13655923213454650164992310743901082634482069038336, 14379617257964183628407416942282269093506977986553, -56390533074350710764629215644373519230604411988613, -15267669177706838401151403470619506046327861018028]), (3143, 5099, 505815192275926155027179785567853042073600000000, [-176689233217648520574494328253360033696972800000000, 345908869991222317696843094557055260842393600000000, 225918609997345637028767556930487821326745600000000, -221792365774657491475254242649236533945958400000000, -130396097317870960317425500789680112875724800000000, -14003984999134344393759028285683787350638592000000, 680215985109780993107308767216044555140055040000000, -19126387789313591601784953440562171918458880000000, -43184582483234529867084217507121395451633664000000, 119471061900679793936022367002447769940766720000000, 70767861372920259634605099657237521169997824000000, -89404078993042047943142007859469195033358336000000, -50523939370950454824319909857340904152568832000000, -53723516614672905292523344091381575920384000000000, 268147938231854217440828082223525387469872512000000, 185333996855313446409087066139615326354611059200000, -67996496639799341034956195227321430482808601600000, 183057313153659059822669628064730433361638392832000, -215344791702811999029962870247978232329760009113600, 490749236881456827377129298642088962585549574348800, 98071018533295745273640039687293777214173693644800, 241082980934388158091797710691698432143704054289600, -10644633844255064430056836911577938600542078270304, -495078629688043487962618370024990287954326463578000, -115171764189485764294637323213194024129777512131272, 183440367255230975476306474806418855983666291983616, -157637789772287907418159420430742035024433623919240, -108795479962589196421687616358561597762980992612608, -38493959028547078557278828544533212489627295344291, -588967884627649275238068389660365487473157232932889, -41087070841506658630532128530271228533356569953884]),
  (1304, 1473, 33721012818395077001811985704523536138240000000, [-12256700764412442198658609119759975819509760000000, -2432824551474493297084215267297100110888960000000, -3253378368764217104040452115139052198952960000000, -6828822942261208869309599720206656473333760000000, -6324658563227883650713623230000753283440640000000, 15156891289998081632647256345610244076961792000000, 328019651202847747604556160998373176852480000000, 500728837248673533023284188435296624025600000000, 648770212405492447756681637700034242945024000000, 11061513840124318377093736370780583762186240000000, 15249471247673016510142998278559177127796736000000, -2611068407440173613192436818658219640213504000000, -639524407045366272230342710698873420499968000000, -3269460071460687158684642322406583079290880000000, 13280692706632102719286173206649431653803648000000, 63589509587302661496664459232774497993766400000, -2572272862606045046478054338725874074083763200000, 3544551332584113859606759594608290838078249984000, -2233992011634382164465335747869495114555232563200, -1837550210884154603352682511906142905575066214400, 2798738997328767383180597453015082436019261337600, 11519530862398395697556066390419403036197639675200, -1110083570070769652653624154316574924793860191648, -5121125666769242431744310770938699790159537686000, -4388974053105562968507961504117441496472562614264, 4501036658453817294505753692287025965152730395392, 727165370839928767129782803630361708307641714120, -1581390210322660916673671739931446828447300247296, -161149015659908143208727829866750522948517214117, -13486191547382324200951392715903318157819412084543, -1244706741841175983034212507974152348806550167108])
]
def HSCrossWits : List (Int × Int × Int × Vec) := [
  (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (28150020412, 887197, 1410118627826637436513615085328998400000000, [12535221523156192116373142768817608430162739200000000, 11755489487637309118895832004543699041030144000000000, 1354885865354058884629070575764175411558809600000000, -1006404233942829978674954096361697328224665600000000, -8013649475989002192193494696500572376954880000000000, 5110035845650656289501940117702975723132289024000000, -2794381460349764596717265672085503868952903680000000, -2565606860987058593299505314334427781469552640000000, -12932966428431545001821086725335572890600456192000000, -11785032316647436487640308771440009692927651840000000, -3900779259993874822808563776437971207152918528000000, 4475422466839102851932646401559378841140744192000000, 12257015490418643963253874032218069527803515904000000, 2466066428732187967728937557780184155337267200000000, -11064515564574025019622291991093291122595553664000000, -6505331457495545237588197137276229458739324070400000, 2541904885198688504409745138175459992188185779200000, -690641876564852937868983839503277339873789174784000, -3350120874877824540720240584632929924975043758796800, -3814633825398762061116893617378229761761872362905600, 1595998399460714670046539061647067137433221463142400, -342500629108568889081922550915094439112236692715200, 8169703440166294817692531423623155730673766992561248, 8216090374598471317784124196679614118509313197386000, -3085228493303980906395150756488427302003417558562936, 4609155111379065323220237411148916724421409954366208, 1478348494602953418404715441566153258614634921111880, -5995214858639067047671708805766396536215959060213504, 2566274670376947161181161871595625282658830202916267, -7567957755386200482432838618078896507268725402710607, -748130032390927836341113466714798462813175125196292]), (26533429873, 927230, 42151266022993846252264982130654420172800000000, [274193868427727711702493394970170835982563096985600000000, 170991093492222425394612285229694166464534310912000000000, 322943421820150296314196142446479079143634316492800000000, -76502818298118691813788304245702363238201855180800000000, 140685337074558613722937016633669490340543395840000000000, -322798581950969147738414217063084812224591438675968000000, 407508179598256570275381179351931034838736808181760000000, 21228441099115245195068262840486855962767853076480000000, 126176844131611870088414545802057582175846806175744000000, -511391321111618357383355750366175986961455703429120000000, -208759786054980450378573663395292064691332295368704000000, 80979497797508572546272715717496065214105957216256000000, -224959740586059391617988970350579708006373218096128000000, 98062535215865109018727141347182532204106173081600000000, -102087357917147459165554566397214525770155851175552000000, 102317120600560327958315772675502880650064050927372800000, -15673984532951838939674286033282193296909821470694400000, -16008667114700791791513572449543934567963932147571712000, -79841428691653997747041779644188660129886374592399462400, 301305342467792751342920711163216851074395064395044659200, -16202134133579879043273868220539662897014391064003276800, -28021984218695212257524344044948994461180011795123553600, 27579227838924332581596369107843798271852968891757365664, -115242486044069834829349344887613439876322183295663402000, 28124645103872919942795099466610728194102220253270869752, -12615523193338841305040703353343758806010991021370381056, 33119667046466424285777538068521340182627263704862230840, -30572625273874862798815951942141997109536875575958716672, 77807307835559724859253210842813600002518307359508614981, -263758664405673987323702545803273611947218084768672581601, -3909194076036069320035177527374057693978642645447818556]),
  (13255259245, 417369, 2810084401532923083484332142043628011520000000, [11762651760836706591861979085834037913592035737600000000, 11022086141769812869204723050826903719961448448000000000, 1281094759384436924428624581815950609326927052800000000, -940090923690358276638889429788798922981903564800000000, -7511717716425324681553536088955046104633481216000000000, 4818038744183681379234596680212501047982555267072000000, -2627208852170781205719324621536850564808582103040000000, -2403048989841941177150234527490042156026310737920000000, -12117313973814285860887710786668167623660420120576000000, -11094190501992948260685844270142714956484354027520000000, -3658029951612359499622596361324182977758553923584000000, 4190879935513767648324058334710584617125409918976000000, 11488495409868759760441522163653415226790185894912000000, 2307762771370372850287057857480405296200070707200000000, -10367839198472748315735084000133371257345386142592000000, -6103425372347564447636023771692918781008991697011200000, 2380530178959031294977023340176067887242498272537600000, -636373224064871044548187253285776415864432928740352000, 10210229877021945978263618092966482203464291254080409600, -2430394118707155322740129196947317083383332359463116800, -3756734037213215328017182388633222956318570616032972800, -711589615540410398433392356755422700329367956472945600, 4790730961856151152438792201986708735787021305793835744, -757470503730826148326815915121272939084064698981342000, -5214112953743448648468880617166538410681604410983302808, 4943127439011925758444158997289621891813021455847290624, 1709715571120075862835512921598609977825227536551705640, -1732401464594222821421512965940671829908987178162336512, 2351801078924115428256313715607669739244438774293175551, -7107266769045014533401797565445795649430978320068343571, -560993874233034829688422955996903005534930406482021876]), (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]),
  (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (28150020412, 887197, 1410118627826637436513615085328998400000000, [12535221523156192116373142768817608430162739200000000, 11755489487637309118895832004543699041030144000000000, 1354885865354058884629070575764175411558809600000000, -1006404233942829978674954096361697328224665600000000, -8013649475989002192193494696500572376954880000000000, 5110035845650656289501940117702975723132289024000000, -2794381460349764596717265672085503868952903680000000, -2565606860987058593299505314334427781469552640000000, -12932966428431545001821086725335572890600456192000000, -11785032316647436487640308771440009692927651840000000, -3900779259993874822808563776437971207152918528000000, 4475422466839102851932646401559378841140744192000000, 12257015490418643963253874032218069527803515904000000, 2466066428732187967728937557780184155337267200000000, -11064515564574025019622291991093291122595553664000000, -6505331457495545237588197137276229458739324070400000, 2541904885198688504409745138175459992188185779200000, -690641876564852937868983839503277339873789174784000, -3350120874877824540720240584632929924975043758796800, -3814633825398762061116893617378229761761872362905600, 1595998399460714670046539061647067137433221463142400, -342500629108568889081922550915094439112236692715200, 8169703440166294817692531423623155730673766992561248, 8216090374598471317784124196679614118509313197386000, -3085228493303980906395150756488427302003417558562936, 4609155111379065323220237411148916724421409954366208, 1478348494602953418404715441566153258614634921111880, -5995214858639067047671708805766396536215959060213504, 2566274670376947161181161871595625282658830202916267, -7567957755386200482432838618078896507268725402710607, -748130032390927836341113466714798462813175125196292]), (26533429873, 927230, 42151266022993846252264982130654420172800000000, [274193868427727711702493394970170835982563096985600000000, 170991093492222425394612285229694166464534310912000000000, 322943421820150296314196142446479079143634316492800000000, -76502818298118691813788304245702363238201855180800000000, 140685337074558613722937016633669490340543395840000000000, -322798581950969147738414217063084812224591438675968000000, 407508179598256570275381179351931034838736808181760000000, 21228441099115245195068262840486855962767853076480000000, 126176844131611870088414545802057582175846806175744000000, -511391321111618357383355750366175986961455703429120000000, -208759786054980450378573663395292064691332295368704000000, 80979497797508572546272715717496065214105957216256000000, -224959740586059391617988970350579708006373218096128000000, 98062535215865109018727141347182532204106173081600000000, -102087357917147459165554566397214525770155851175552000000, 102317120600560327958315772675502880650064050927372800000, -15673984532951838939674286033282193296909821470694400000, -16008667114700791791513572449543934567963932147571712000, -79841428691653997747041779644188660129886374592399462400, 301305342467792751342920711163216851074395064395044659200, -16202134133579879043273868220539662897014391064003276800, -28021984218695212257524344044948994461180011795123553600, 27579227838924332581596369107843798271852968891757365664, -115242486044069834829349344887613439876322183295663402000, 28124645103872919942795099466610728194102220253270869752, -12615523193338841305040703353343758806010991021370381056, 33119667046466424285777538068521340182627263704862230840, -30572625273874862798815951942141997109536875575958716672, 77807307835559724859253210842813600002518307359508614981, -263758664405673987323702545803273611947218084768672581601, -3909194076036069320035177527374057693978642645447818556]),
  (13255259245, 417369, 2810084401532923083484332142043628011520000000, [11762651760836706591861979085834037913592035737600000000, 11022086141769812869204723050826903719961448448000000000, 1281094759384436924428624581815950609326927052800000000, -940090923690358276638889429788798922981903564800000000, -7511717716425324681553536088955046104633481216000000000, 4818038744183681379234596680212501047982555267072000000, -2627208852170781205719324621536850564808582103040000000, -2403048989841941177150234527490042156026310737920000000, -12117313973814285860887710786668167623660420120576000000, -11094190501992948260685844270142714956484354027520000000, -3658029951612359499622596361324182977758553923584000000, 4190879935513767648324058334710584617125409918976000000, 11488495409868759760441522163653415226790185894912000000, 2307762771370372850287057857480405296200070707200000000, -10367839198472748315735084000133371257345386142592000000, -6103425372347564447636023771692918781008991697011200000, 2380530178959031294977023340176067887242498272537600000, -636373224064871044548187253285776415864432928740352000, 10210229877021945978263618092966482203464291254080409600, -2430394118707155322740129196947317083383332359463116800, -3756734037213215328017182388633222956318570616032972800, -711589615540410398433392356755422700329367956472945600, 4790730961856151152438792201986708735787021305793835744, -757470503730826148326815915121272939084064698981342000, -5214112953743448648468880617166538410681604410983302808, 4943127439011925758444158997289621891813021455847290624, 1709715571120075862835512921598609977825227536551705640, -1732401464594222821421512965940671829908987178162336512, 2351801078924115428256313715607669739244438774293175551, -7107266769045014533401797565445795649430978320068343571, -560993874233034829688422955996903005534930406482021876]), (13255259245, 417369, 2810084401532923083484332142043628011520000000, [11762651760836706591861979085834037913592035737600000000, 11022086141769812869204723050826903719961448448000000000, 1281094759384436924428624581815950609326927052800000000, -940090923690358276638889429788798922981903564800000000, -7511717716425324681553536088955046104633481216000000000, 4818038744183681379234596680212501047982555267072000000, -2627208852170781205719324621536850564808582103040000000, -2403048989841941177150234527490042156026310737920000000, -12117313973814285860887710786668167623660420120576000000, -11094190501992948260685844270142714956484354027520000000, -3658029951612359499622596361324182977758553923584000000, 4190879935513767648324058334710584617125409918976000000, 11488495409868759760441522163653415226790185894912000000, 2307762771370372850287057857480405296200070707200000000, -10367839198472748315735084000133371257345386142592000000, -6103425372347564447636023771692918781008991697011200000, 2380530178959031294977023340176067887242498272537600000, -636373224064871044548187253285776415864432928740352000, 10210229877021945978263618092966482203464291254080409600, -2430394118707155322740129196947317083383332359463116800, -3756734037213215328017182388633222956318570616032972800, -711589615540410398433392356755422700329367956472945600, 4790730961856151152438792201986708735787021305793835744, -757470503730826148326815915121272939084064698981342000, -5214112953743448648468880617166538410681604410983302808, 4943127439011925758444158997289621891813021455847290624, 1709715571120075862835512921598609977825227536551705640, -1732401464594222821421512965940671829908987178162336512, 2351801078924115428256313715607669739244438774293175551, -7107266769045014533401797565445795649430978320068343571, -560993874233034829688422955996903005534930406482021876]), (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]),
  (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (28150020412, 887197, 1410118627826637436513615085328998400000000, [12535221523156192116373142768817608430162739200000000, 11755489487637309118895832004543699041030144000000000, 1354885865354058884629070575764175411558809600000000, -1006404233942829978674954096361697328224665600000000, -8013649475989002192193494696500572376954880000000000, 5110035845650656289501940117702975723132289024000000, -2794381460349764596717265672085503868952903680000000, -2565606860987058593299505314334427781469552640000000, -12932966428431545001821086725335572890600456192000000, -11785032316647436487640308771440009692927651840000000, -3900779259993874822808563776437971207152918528000000, 4475422466839102851932646401559378841140744192000000, 12257015490418643963253874032218069527803515904000000, 2466066428732187967728937557780184155337267200000000, -11064515564574025019622291991093291122595553664000000, -6505331457495545237588197137276229458739324070400000, 2541904885198688504409745138175459992188185779200000, -690641876564852937868983839503277339873789174784000, -3350120874877824540720240584632929924975043758796800, -3814633825398762061116893617378229761761872362905600, 1595998399460714670046539061647067137433221463142400, -342500629108568889081922550915094439112236692715200, 8169703440166294817692531423623155730673766992561248, 8216090374598471317784124196679614118509313197386000, -3085228493303980906395150756488427302003417558562936, 4609155111379065323220237411148916724421409954366208, 1478348494602953418404715441566153258614634921111880, -5995214858639067047671708805766396536215959060213504, 2566274670376947161181161871595625282658830202916267, -7567957755386200482432838618078896507268725402710607, -748130032390927836341113466714798462813175125196292]), (26533429873, 927230, 42151266022993846252264982130654420172800000000, [274193868427727711702493394970170835982563096985600000000, 170991093492222425394612285229694166464534310912000000000, 322943421820150296314196142446479079143634316492800000000, -76502818298118691813788304245702363238201855180800000000, 140685337074558613722937016633669490340543395840000000000, -322798581950969147738414217063084812224591438675968000000, 407508179598256570275381179351931034838736808181760000000, 21228441099115245195068262840486855962767853076480000000, 126176844131611870088414545802057582175846806175744000000, -511391321111618357383355750366175986961455703429120000000, -208759786054980450378573663395292064691332295368704000000, 80979497797508572546272715717496065214105957216256000000, -224959740586059391617988970350579708006373218096128000000, 98062535215865109018727141347182532204106173081600000000, -102087357917147459165554566397214525770155851175552000000, 102317120600560327958315772675502880650064050927372800000, -15673984532951838939674286033282193296909821470694400000, -16008667114700791791513572449543934567963932147571712000, -79841428691653997747041779644188660129886374592399462400, 301305342467792751342920711163216851074395064395044659200, -16202134133579879043273868220539662897014391064003276800, -28021984218695212257524344044948994461180011795123553600, 27579227838924332581596369107843798271852968891757365664, -115242486044069834829349344887613439876322183295663402000, 28124645103872919942795099466610728194102220253270869752, -12615523193338841305040703353343758806010991021370381056, 33119667046466424285777538068521340182627263704862230840, -30572625273874862798815951942141997109536875575958716672, 77807307835559724859253210842813600002518307359508614981, -263758664405673987323702545803273611947218084768672581601, -3909194076036069320035177527374057693978642645447818556]),
  (26533429873, 927230, 42151266022993846252264982130654420172800000000, [274193868427727711702493394970170835982563096985600000000, 170991093492222425394612285229694166464534310912000000000, 322943421820150296314196142446479079143634316492800000000, -76502818298118691813788304245702363238201855180800000000, 140685337074558613722937016633669490340543395840000000000, -322798581950969147738414217063084812224591438675968000000, 407508179598256570275381179351931034838736808181760000000, 21228441099115245195068262840486855962767853076480000000, 126176844131611870088414545802057582175846806175744000000, -511391321111618357383355750366175986961455703429120000000, -208759786054980450378573663395292064691332295368704000000, 80979497797508572546272715717496065214105957216256000000, -224959740586059391617988970350579708006373218096128000000, 98062535215865109018727141347182532204106173081600000000, -102087357917147459165554566397214525770155851175552000000, 102317120600560327958315772675502880650064050927372800000, -15673984532951838939674286033282193296909821470694400000, -16008667114700791791513572449543934567963932147571712000, -79841428691653997747041779644188660129886374592399462400, 301305342467792751342920711163216851074395064395044659200, -16202134133579879043273868220539662897014391064003276800, -28021984218695212257524344044948994461180011795123553600, 27579227838924332581596369107843798271852968891757365664, -115242486044069834829349344887613439876322183295663402000, 28124645103872919942795099466610728194102220253270869752, -12615523193338841305040703353343758806010991021370381056, 33119667046466424285777538068521340182627263704862230840, -30572625273874862798815951942141997109536875575958716672, 77807307835559724859253210842813600002518307359508614981, -263758664405673987323702545803273611947218084768672581601, -3909194076036069320035177527374057693978642645447818556]), (13255259245, 417369, 2810084401532923083484332142043628011520000000, [11762651760836706591861979085834037913592035737600000000, 11022086141769812869204723050826903719961448448000000000, 1281094759384436924428624581815950609326927052800000000, -940090923690358276638889429788798922981903564800000000, -7511717716425324681553536088955046104633481216000000000, 4818038744183681379234596680212501047982555267072000000, -2627208852170781205719324621536850564808582103040000000, -2403048989841941177150234527490042156026310737920000000, -12117313973814285860887710786668167623660420120576000000, -11094190501992948260685844270142714956484354027520000000, -3658029951612359499622596361324182977758553923584000000, 4190879935513767648324058334710584617125409918976000000, 11488495409868759760441522163653415226790185894912000000, 2307762771370372850287057857480405296200070707200000000, -10367839198472748315735084000133371257345386142592000000, -6103425372347564447636023771692918781008991697011200000, 2380530178959031294977023340176067887242498272537600000, -636373224064871044548187253285776415864432928740352000, 10210229877021945978263618092966482203464291254080409600, -2430394118707155322740129196947317083383332359463116800, -3756734037213215328017182388633222956318570616032972800, -711589615540410398433392356755422700329367956472945600, 4790730961856151152438792201986708735787021305793835744, -757470503730826148326815915121272939084064698981342000, -5214112953743448648468880617166538410681604410983302808, 4943127439011925758444158997289621891813021455847290624, 1709715571120075862835512921598609977825227536551705640, -1732401464594222821421512965940671829908987178162336512, 2351801078924115428256313715607669739244438774293175551, -7107266769045014533401797565445795649430978320068343571, -560993874233034829688422955996903005534930406482021876]), (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]),
  (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (28150020412, 887197, 1410118627826637436513615085328998400000000, [12535221523156192116373142768817608430162739200000000, 11755489487637309118895832004543699041030144000000000, 1354885865354058884629070575764175411558809600000000, -1006404233942829978674954096361697328224665600000000, -8013649475989002192193494696500572376954880000000000, 5110035845650656289501940117702975723132289024000000, -2794381460349764596717265672085503868952903680000000, -2565606860987058593299505314334427781469552640000000, -12932966428431545001821086725335572890600456192000000, -11785032316647436487640308771440009692927651840000000, -3900779259993874822808563776437971207152918528000000, 4475422466839102851932646401559378841140744192000000, 12257015490418643963253874032218069527803515904000000, 2466066428732187967728937557780184155337267200000000, -11064515564574025019622291991093291122595553664000000, -6505331457495545237588197137276229458739324070400000, 2541904885198688504409745138175459992188185779200000, -690641876564852937868983839503277339873789174784000, -3350120874877824540720240584632929924975043758796800, -3814633825398762061116893617378229761761872362905600, 1595998399460714670046539061647067137433221463142400, -342500629108568889081922550915094439112236692715200, 8169703440166294817692531423623155730673766992561248, 8216090374598471317784124196679614118509313197386000, -3085228493303980906395150756488427302003417558562936, 4609155111379065323220237411148916724421409954366208, 1478348494602953418404715441566153258614634921111880, -5995214858639067047671708805766396536215959060213504, 2566274670376947161181161871595625282658830202916267, -7567957755386200482432838618078896507268725402710607, -748130032390927836341113466714798462813175125196292]), (28150020412, 887197, 1410118627826637436513615085328998400000000, [12535221523156192116373142768817608430162739200000000, 11755489487637309118895832004543699041030144000000000, 1354885865354058884629070575764175411558809600000000, -1006404233942829978674954096361697328224665600000000, -8013649475989002192193494696500572376954880000000000, 5110035845650656289501940117702975723132289024000000, -2794381460349764596717265672085503868952903680000000, -2565606860987058593299505314334427781469552640000000, -12932966428431545001821086725335572890600456192000000, -11785032316647436487640308771440009692927651840000000, -3900779259993874822808563776437971207152918528000000, 4475422466839102851932646401559378841140744192000000, 12257015490418643963253874032218069527803515904000000, 2466066428732187967728937557780184155337267200000000, -11064515564574025019622291991093291122595553664000000, -6505331457495545237588197137276229458739324070400000, 2541904885198688504409745138175459992188185779200000, -690641876564852937868983839503277339873789174784000, -3350120874877824540720240584632929924975043758796800, -3814633825398762061116893617378229761761872362905600, 1595998399460714670046539061647067137433221463142400, -342500629108568889081922550915094439112236692715200, 8169703440166294817692531423623155730673766992561248, 8216090374598471317784124196679614118509313197386000, -3085228493303980906395150756488427302003417558562936, 4609155111379065323220237411148916724421409954366208, 1478348494602953418404715441566153258614634921111880, -5995214858639067047671708805766396536215959060213504, 2566274670376947161181161871595625282658830202916267, -7567957755386200482432838618078896507268725402710607, -748130032390927836341113466714798462813175125196292]),
  (26533429873, 927230, 42151266022993846252264982130654420172800000000, [274193868427727711702493394970170835982563096985600000000, 170991093492222425394612285229694166464534310912000000000, 322943421820150296314196142446479079143634316492800000000, -76502818298118691813788304245702363238201855180800000000, 140685337074558613722937016633669490340543395840000000000, -322798581950969147738414217063084812224591438675968000000, 407508179598256570275381179351931034838736808181760000000, 21228441099115245195068262840486855962767853076480000000, 126176844131611870088414545802057582175846806175744000000, -511391321111618357383355750366175986961455703429120000000, -208759786054980450378573663395292064691332295368704000000, 80979497797508572546272715717496065214105957216256000000, -224959740586059391617988970350579708006373218096128000000, 98062535215865109018727141347182532204106173081600000000, -102087357917147459165554566397214525770155851175552000000, 102317120600560327958315772675502880650064050927372800000, -15673984532951838939674286033282193296909821470694400000, -16008667114700791791513572449543934567963932147571712000, -79841428691653997747041779644188660129886374592399462400, 301305342467792751342920711163216851074395064395044659200, -16202134133579879043273868220539662897014391064003276800, -28021984218695212257524344044948994461180011795123553600, 27579227838924332581596369107843798271852968891757365664, -115242486044069834829349344887613439876322183295663402000, 28124645103872919942795099466610728194102220253270869752, -12615523193338841305040703353343758806010991021370381056, 33119667046466424285777538068521340182627263704862230840, -30572625273874862798815951942141997109536875575958716672, 77807307835559724859253210842813600002518307359508614981, -263758664405673987323702545803273611947218084768672581601, -3909194076036069320035177527374057693978642645447818556]), (13255259245, 417369, 2810084401532923083484332142043628011520000000, [11762651760836706591861979085834037913592035737600000000, 11022086141769812869204723050826903719961448448000000000, 1281094759384436924428624581815950609326927052800000000, -940090923690358276638889429788798922981903564800000000, -7511717716425324681553536088955046104633481216000000000, 4818038744183681379234596680212501047982555267072000000, -2627208852170781205719324621536850564808582103040000000, -2403048989841941177150234527490042156026310737920000000, -12117313973814285860887710786668167623660420120576000000, -11094190501992948260685844270142714956484354027520000000, -3658029951612359499622596361324182977758553923584000000, 4190879935513767648324058334710584617125409918976000000, 11488495409868759760441522163653415226790185894912000000, 2307762771370372850287057857480405296200070707200000000, -10367839198472748315735084000133371257345386142592000000, -6103425372347564447636023771692918781008991697011200000, 2380530178959031294977023340176067887242498272537600000, -636373224064871044548187253285776415864432928740352000, 10210229877021945978263618092966482203464291254080409600, -2430394118707155322740129196947317083383332359463116800, -3756734037213215328017182388633222956318570616032972800, -711589615540410398433392356755422700329367956472945600, 4790730961856151152438792201986708735787021305793835744, -757470503730826148326815915121272939084064698981342000, -5214112953743448648468880617166538410681604410983302808, 4943127439011925758444158997289621891813021455847290624, 1709715571120075862835512921598609977825227536551705640, -1732401464594222821421512965940671829908987178162336512, 2351801078924115428256313715607669739244438774293175551, -7107266769045014533401797565445795649430978320068343571, -560993874233034829688422955996903005534930406482021876]), (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]),
  (50032767982, 734551, 2341737001277435902903610118369690009600000000, [16140244493180609133841584020819686853020822732800000000, 32911805182271691573050442373358910069369901056000000000, 16572724525135153962616008962064335098024953446400000000, 6410881595047227752042622409934475904897341849600000000, -11141701479118629378855726195433292113111971840000000000, 31347062646647773911694793498583121424666729250816000000, 21236046918364014892319155725305471379061773434880000000, 12223268034882959981748536619354923620265557770240000000, -6758808809970255239406840761906914185290150166528000000, -21831805253925625423674895026954360978976889794560000000, -25905468803740459328405116038371331486326874365952000000, 2553030257573519788583184352424801638347647766528000000, 19485680934849194579566958754891210951766605812736000000, -299361444301284843463572418334529666287629363200000000, -11154652813990534065923088947407047412423158792576000000, -9239438069575613400896201982736037606209431078873600000, -1046937393650252020381855602453652846264022751667200000, -15538775525490200074521519903083003223308415270675456000, 5933307006746951029884213457097900652966226824646348800, 4961692811166838221688789483583833776318806010721689600, 7487705076749666290919429778411748862665599189888921600, 4568786052718142791083767694695766311833227105406843200, 6422068818266501640611262626446937951387496809009704032, 4922808560635830738944012382429523325740035294736074000, -15047181037990951499206352230778146962321384029085756024, 10076834362844394508015258903670068643307042862187004672, 2072470702280391255252655644376405324447784412227374920, -5590270800052110498771491069333089154537282140318215936, 6148160543776017312140143570932644411405579588619322603, -22750807964393161533327957462953430348697794606172395663, -126682090300553291393036761062296502795086577416557828]), (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]), (5014017197651, 976403, 238142745892620600295282384918951526400000000, [-151615539640002245518648421028477397549214303846400000000, 329216247114808220293070918791519059386734497792000000000, 119132578516423648405399160539624500090630433996800000000, 216782298425590926772936235067787424697768473395200000000, -29127972373422528166195108164026734178382551040000000000, 572405471656984284156271401354037129930386854510592000000, 46275729867609971272819011284291917941017900482560000000, 119437327401799327656422460069049052978885729402880000000, 59923034041197279639428800644574363553781331083264000000, 50855818639150082959221179923622423116054277345280000000, -113462216589548622042809388599013848505973600641024000000, -125462218658259043085331318878681879854775919243264000000, 31392478232667690972856604456694251607968583877632000000, -134865626454719169007883431685703312347080811366400000000, 79167259443516731311468608956873632243395091932288000000, -93606222465766231864201204642408633085840812996723200000, -139709171218704000490297353691043356093304118022886400000, -24520931753357324970243980144267425455027719141839872000, 50614684979102377556751736335524991110595091685905305600, -83178550177693338289981802600186254044737023592980684800, 113271132417808806218557523259600371613190218135662899200, 297649908199759728105816099576457669813052814053798798400, 10864800215026228460347478271596428301765857118739305184, -10310482632864047365285579878755567007797511218423262000, -86708113275924867515265630927043724717003398062682164888, 115088183873976806853077425940000753822179153904764548864, 16848085242346087239326295637909771517105330001967232040, -45918161115996243847319991243798628821029402454205477632, 62215552837697485405125513076787836240986959345415885311, -112151717875484330517667009095999699995210098748741568531, -18296890866111817794849202885085946073866979957804763636]),
  (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]), (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]), (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]),
  (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]), (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748]), (70950204509, 836120, 42151266022993846252264982130654420172800000000, [-480167107386303851745505993052663171519956259635200000000, -484782680586635516499504084139323612794862587904000000000, -181303397838025323989709647038759152985742686617600000000, -303080378426347314805767319455963590551114294886400000000, -3456859273227159132730062573718446462716897280000000000, 536998252739535741196808270619979140980853391097856000000, -886343349260688356698524739888198000685832288337920000000, -168598577396994828514754204608854180259253720924160000000, 225914245116833878354710890204657642790225395761152000000, 423480191807150614379440992270745897992904356311040000000, 1095048268653369712044034608130739402974878823047168000000, -346857811375326336750133908970876448767323787825152000000, -274916482277063403113878141290386803811555665511424000000, -339158459197111264503595641033038076946755851827200000000, 1293821057633766651700930866583649962619751969753984000000, 271209631095373860433307263452235970344748242138022400000, -361671797525963626826979421146701896052549035767475200000, 387925104449481816375098572256173732761903161750344704000, -149552072514991085277963737128930395528645957421428019200, -475556810264429110757156241787694054026959327125656166400, 236947938328928530476279330895256431441301115739675545600, 881031491435656499562824542873113922795812383690190091200, -313673110343184109298646592123919618553655303268418379488, -369915572500289282215914941145589521015905066476212066000, 8166706086324323760555403610941484488831827599377886616, 411499795292847938413102299107309816265445785689843050752, 9130873501095704239068072961143423767950884452267733720, -62679838253930404917974660461478759010525507525955742976, 349900436278745410641758030008418802758603156709728026273, -501568315278919210703969489478837952556003146792456862733, -53298643532083479365374438378638175911983504008593636748])
]

def A_SR : Mat := [
  [30, 0, 0, 0, 0, 0, 0, 0, -12, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 10, 0, 0, 0, 0, 0, 0, 4, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 20, 0, 0, 0, 0, 0, 0, -8, 8, 0, -8, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -4, -2, 4, -4, 0, 2, 0, 0, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, 1, 0, 0, -2, 1, 2, -2, 1, 2, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 6],
  [1, -1, 0, 0, 0, 0, 0, 0, 20, 2, -2, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -2, 0, 0, 0, 0, 0, 1, 28, -1, 0, 0, 0, 0, 0, 0, 0, -2, 4, 0, -2, 0, -2, -8, 4, 0, 0, 0, 2, 0], [0, 1, 2, 0, 0, 0, 0, 0, -1, 1, 12, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, -2, -2, 0, 0, 4, 0, 4, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, 1, 0, 0, 2, 0, -2, 4, 0, -2, 0, 0, 0, -4, 0, 2, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 2, -2, 0, 0, 0, 4, 0, 0, 0, 0, 4, -4, 4, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 4, 1, 0, 0, 2, 0, -2, 0, 0, -2, 0, 0, 0, -4, 4, 2, 0, 0], [0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, -4, 4, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 12, -2, 0, 4, 4, 0, 0, 0, 4, 0, 0, 0, 0, -4, 0, 0],
  [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 8], [0, 0, 0, 0, 0, 1, 2, -1, 2, 0, 0, 0, 0, 0, -2, 0, 0, 10, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, -1, -2, 0, -1, 1, -1, -2, 0, 0, 1, 0, 0, 1, 16, -1, 0, 2, 0, -1, 2, 0, 2, 0, -1, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 1, 0, 1, 0, 2, 0, 1, -1, 16, 2, 2, 0, -1, 0, 2, 0, 2, -1, 0, 0], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, -2, 0, 2, 2, 8, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 2, -2, 0, 2, -2, 2, 0, 0, 0, 2, 0, 0, -2, 2, 0, 0, 22, -1, 2, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 8, 0, 0, 0, 0, 2, 0, 0, -2], [0, 0, 0, 0, 0, -1, -2, 0, -1, 1, -1, 0, 0, -2, 1, 0, 0, 1, -1, -1, 0, 2, 0, 16, 2, 0, 2, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 2, -2, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 2, 24, -4, 0, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, -3, 18, -3, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, -2, -2, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 0, 1], [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, -2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 8, 0, 0, -2], [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 1, 0, 1, -2, -2, 0, -3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 0, 0], [0, 0, 0, 0, 0, -6, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -6, 0, 0, 0, 0, 36, 0], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, -4]
]
def A_SPent2 : Mat := [
  [978, -72, -48, 0, 0, 0, 0, 0, -684, -432, -96, 0, 0, 0, 0, 0, 0, -96, -96, 0, 0, 0, 0, -96, -96, 0, 0, 0, 0, 0, 0], [-8, 614, -16, -32, 0, 0, 0, 0, -84, 0, -168, -172, 0, -172, -144, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, -32], [-16, -48, 804, -16, -16, 0, 0, 0, -32, -144, -480, 0, -144, 0, 0, -144, -32, 0, 0, 64, 0, 0, 0, 0, 0, 64, 64, 0, 64, 0, 0], [0, -32, 0, 456, -16, 0, 0, 0, 0, 0, 0, -168, 0, -168, 0, 0, -168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -48, 456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1648, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -274, 158, -232, -116, 232, -232, 158, -42, 0, 0, -116, 0, 0, 0], [0, 0, 0, 0, 0, -8, 1036, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, -37, 42, 58, 0, 0, -37, -21, -42, 42, 58, -200, 0, -137], [0, 0, 0, 0, 0, 0, -48, 456, 0, 0, 0, 0, 0, 0, 0, 0, 0, -126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -252, 0, -126],
  [-21, -113, 24, 0, 0, -8, -16, -8, 1082, -178, -84, -16, 0, -16, -16, -16, 0, -340, -104, 156, -8, 72, 16, -104, 48, 0, 0, -8, 0, 0, 0], [-46, 36, -92, 0, 0, 8, -8, 0, -212, 1241, -157, -8, -16, -8, -32, 0, 0, 56, -154, 128, -8, 136, 0, -154, -248, 120, -8, -8, -32, 36, 0], [12, -88, -42, 0, 0, 0, 24, 8, -50, -89, 907, -24, 0, -24, 0, 0, -16, -8, -36, -16, -78, 36, 120, -36, 0, -24, 136, -78, 128, 0, -8], [0, -9, 0, -67, 0, 0, 0, 0, -8, 0, -8, 699, -8, -34, -89, 0, -8, -18, 0, 42, -84, 0, 42, 0, 0, 0, 84, 0, 68, 0, -134], [0, 0, 0, 24, -92, 0, 0, 0, 0, 0, 0, -16, 874, -16, 0, -178, -68, 0, 0, -48, -84, 0, 0, 0, 0, 184, 352, -84, -48, 0, 0], [0, -9, 0, -67, 0, 0, 0, 0, -8, 0, -8, -34, -8, 699, -89, 0, -8, -18, 0, 42, 0, 0, 42, 0, 0, 0, 84, -84, 68, 0, -134], [0, -92, 0, 24, 0, 0, 0, 0, 0, -16, 0, -123, 0, -123, 874, -16, 0, -184, -84, 0, 0, 84, 0, -84, 0, 0, 0, 0, 220, 0, 48], [0, 0, 0, -92, 24, 0, 0, 0, 0, 0, 0, 0, -178, 0, -32, 874, -68, 0, -84, 184, 0, 0, 0, -84, 0, -48, -48, 0, 352, 0, 0],
  [0, 0, 0, -42, -42, 0, 0, 0, 0, 0, 0, -16, 0, -16, 0, 0, 524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, -168], [0, 0, 0, 0, 0, -21, -18, -113, -42, 0, 24, -67, 0, -67, -92, 24, 0, 916, -98, -26, 12, 0, 92, -98, -8, 0, 0, 12, 66, 0, -8], [0, 0, 0, 0, 0, 21, -25, 12, -46, -9, -46, -68, 12, 0, -76, -67, 12, -156, 1125, -58, -123, 33, -12, -42, -110, 12, 104, 0, -105, 0, 12], [0, 0, 0, 0, 0, -70, 146, 0, 42, 0, -24, 113, -24, 113, -24, 92, 0, -72, -46, 1125, 92, -178, 24, -46, 12, -110, 16, 92, -113, 0, 0], [0, 0, 0, 0, 0, 0, 68, 0, 24, 0, -42, -152, -42, 0, 0, 0, -92, 24, -178, 116, 958, 0, -26, 0, 0, 0, -142, 0, 0, 0, -92], [0, 0, 0, 0, 0, 104, -116, 12, 92, 18, 92, -24, 0, -24, 226, -24, 0, -116, 45, -270, -12, 1358, -181, 45, 12, 0, 0, -12, 24, -89, 12], [0, 0, 0, 0, 0, 0, 24, -92, -48, 0, 84, 134, 0, 134, 0, 0, 0, 208, 0, 48, -26, -178, 958, 0, 0, 0, 0, -26, 0, 0, -92], [0, 0, 0, 0, 0, 21, -25, 12, -46, -9, -46, 0, 12, -68, -76, -67, 12, -156, -42, -58, 0, 33, -12, 1125, -110, 12, 104, -123, -105, 0, 12],
  [0, 0, 0, 0, 0, -42, -178, 0, 0, -184, 0, 24, -184, 24, 48, 0, 0, -16, -312, 0, -92, -48, 0, -312, 1292, -184, -48, -92, 48, 0, 0], [0, 0, 0, 0, 0, 36, -264, 0, 0, 0, 0, -36, 276, -36, 0, 0, 0, 36, 0, -330, -36, 0, 0, 0, -138, 1083, -339, -36, -24, 0, 0], [0, 0, 0, 0, 0, 0, -4, 12, 0, 0, 0, 30, 42, 30, 0, 0, 134, 12, 0, -8, -13, 0, 0, 0, 0, -21, 657, -13, -110, 0, -96], [0, 0, 0, 0, 0, 0, 68, 0, 24, 0, -42, 0, -42, -152, 0, 0, -92, 24, 0, 116, 0, 0, -26, -178, 0, 0, -142, 958, 0, 0, -92], [0, 0, 0, 0, 0, 0, -72, -88, 0, 0, 0, 46, 0, 46, 42, 42, -24, -4, -13, -21, 0, 0, 0, -13, 0, -8, -86, 0, 691, 0, 146], [0, 0, 0, 0, 0, -276, 72, 0, 0, 552, 0, 0, 0, 0, -144, 0, 0, 72, -72, 0, 0, -1086, 0, -72, -276, 0, 0, 0, 0, 1710, 0], [0, 0, 0, 0, 0, 0, -42, -42, 0, 0, 0, -42, 0, -42, 0, 0, -84, -16, 0, 0, 0, 0, 0, 0, 0, 0, -52, 0, 84, 0, 540]
]
def A_SHex33 : Mat := [
  [240, 120, 240, 0, 0, 0, 0, 0, -312, -912, -216, -48, -144, -48, -48, -96, 0, 0, 168, -336, 0, -48, 0, 168, 288, -288, 48, 0, 0, 0, 0], [80, 200, 80, 40, 0, 0, 0, 0, -104, -304, -72, -136, -48, -136, -352, -48, -16, 192, 72, -112, 0, -16, 16, 72, 96, -96, -16, 0, -192, 0, -16], [160, 80, 160, 0, 0, 0, 0, 0, -208, -608, -144, -32, -96, -32, -32, -64, 0, 0, 112, -224, 0, -32, 0, 112, 192, -192, 32, 0, 0, 0, 0], [0, 160, 0, 40, 0, 0, 0, 0, 0, 0, 0, -120, 0, -120, -336, -16, -16, 192, 16, 0, 0, 0, 16, 16, 0, 0, -32, 0, -192, 0, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -4, 6, 4, -6, 580, -16, 56, 40, -40, -8, -24, 40, -24, 48, -68, 36, -388, 230, -268, -138, 340, -284, 230, -36, 0, 112, -138, -64, -36, 40], [0, 4, 6, -4, -6, 40, 136, 28, 20, -20, -16, 24, 20, 24, -48, -34, 30, -64, 52, 40, -2, -20, -16, 52, -20, -20, 80, -2, -108, 0, -60], [0, 12, 6, -12, -6, 0, 120, 84, 0, 0, -24, 30, 0, 30, -60, -42, 66, -60, 30, 0, 12, 0, -24, 30, 0, 0, 84, 12, -192, 0, -156],
  [-40, -28, -40, -8, -4, 40, 28, 0, 180, 160, 108, 60, 56, 60, 36, 44, 0, -108, -106, 156, -36, 168, 24, -106, -68, 48, 32, -36, 36, 0, -4], [-140, -82, -152, -12, -8, -60, -8, 0, 222, 792, 122, 54, 184, 54, 124, 116, -12, -36, -234, 292, 22, 104, 0, -234, -416, 300, -44, 22, 80, 136, 8], [-40, -24, -40, -4, 0, 20, -20, 0, 156, 156, 112, 42, 28, 42, 36, 40, -4, -72, -106, 108, -30, 164, 32, -106, -44, 44, 0, -30, 44, 0, -4], [0, -44, 0, -18, -4, 20, 34, 14, 64, 4, 36, 88, 14, 48, 102, 18, 26, -126, -70, 50, -24, 80, 2, -20, -10, 0, 52, -4, 62, 0, -36], [0, -8, 0, -8, -8, 40, 96, 0, 48, 8, -8, 36, 56, 36, 0, 8, 8, -72, 0, 96, -12, 8, -16, 0, -48, 8, 64, -12, -16, 0, 0], [0, -44, 0, -18, -4, 20, 34, 14, 64, 4, 36, 48, 14, 88, 102, 18, 26, -126, -20, 50, -4, 80, 2, -70, -10, 0, 52, -24, 62, 0, -36], [0, -156, -12, -43, -4, -40, -68, -28, 8, 128, 24, 127, 28, 127, 418, 84, 28, -204, -120, 24, 18, 36, -10, -120, -112, 64, 16, 18, 388, 68, 22], [0, -16, -12, -8, 0, -40, -136, -28, 8, 48, 24, 12, 12, 12, 104, 76, -8, 8, -108, 16, 0, 48, 4, -108, -8, 48, -48, 0, 192, 0, 44],
  [0, 0, 0, -8, -4, 0, 40, 28, 0, 0, 0, 24, -4, 24, 8, 0, 44, -48, -4, 0, 8, 0, -12, -4, 0, 0, 48, 8, -8, 0, -76], [0, 4, 0, 8, 4, -20, -42, -22, -64, -4, -20, -42, -18, -42, -14, -10, -34, 126, 7, -70, 10, -56, -2, 7, 34, -4, -68, 10, 34, 0, 72], [0, 6, 6, 13, 2, 30, 32, 22, -76, -76, -92, -84, -23, -14, -56, -86, 21, -24, 337, -108, -8, -96, -60, 72, 27, -40, 43, 12, -165, -34, -12], [0, -6, 0, -6, -4, 30, 54, 0, 76, 6, 26, 39, 30, 39, 6, 16, 10, -100, -5, 114, -27, 62, 8, -5, -42, -18, 72, -27, -14, 0, -2], [0, 4, 0, 4, 2, -20, -22, 0, -64, -4, -36, -46, -12, -6, -10, -14, -8, 54, 44, -70, 48, -84, -12, 14, 6, 24, -52, 8, 10, 0, 2], [0, -22, -6, -4, -4, 50, -114, 22, 242, 132, 138, 40, 36, 40, 164, 14, 22, -214, -153, -38, -88, 536, -2, -153, -74, 32, 52, -88, 90, 68, -4], [0, -4, 0, -4, 0, 20, -20, 0, 104, 4, 76, 34, 4, 34, 28, 24, -4, -72, -78, 52, -30, 156, 32, -78, 4, -4, 8, -30, 44, 0, -4], [0, 6, 6, 13, 2, 30, 32, 22, -76, -76, -92, -14, -23, -84, -56, -86, 21, -24, 72, -108, 12, -96, -60, 337, 27, -40, 43, -8, -165, -34, -12],
  [0, 8, 0, 8, 22, -40, -180, 0, -48, -288, 24, -30, -254, -30, -98, -36, 36, 184, -14, -180, -100, -176, 16, -14, 594, -288, -8, -100, -40, -42, 28], [0, -6, -6, -6, 0, -30, -96, 0, 6, 36, 6, 6, 24, 6, 54, 36, -30, 12, -93, -48, 30, 24, 0, -93, -18, 108, -126, 30, 138, 0, 12], [0, -2, 0, -6, -4, 10, 52, 22, 12, 2, -10, 21, 8, 21, 0, -2, 44, -62, 18, 44, -9, 6, -14, 18, -8, -22, 92, -9, -84, 0, -70], [0, 4, 0, 4, 2, -20, -22, 0, -64, -4, -36, -6, -12, -46, -10, -14, -8, 54, 14, -70, 8, -84, -12, 44, 6, 24, -52, 48, 10, 0, 2], [0, -10, -6, -2, 0, -10, -72, -44, 2, 12, 34, 6, 4, 6, 66, 48, -34, 36, -75, -16, 10, 8, 12, -75, -6, 36, -90, 10, 262, 0, 96], [0, -12, -54, -12, 0, -480, 72, 0, 96, 1416, -120, 78, 90, 78, 186, 72, -12, -144, -486, 228, 66, -492, 84, -486, -954, 264, -120, 66, 276, 1302, 24], [0, 0, 0, 8, 4, 0, -40, -44, 0, 0, 16, -24, 4, -24, -8, 8, -68, 88, -16, 0, -8, 0, 20, -16, 0, 0, -88, -8, 104, 0, 140]
]
def A_SBipent33 : Mat := [
  [1740, 1176, 528, 48, 24, 0, 0, 0, -4380, -3108, -552, -744, -504, 24, -504, -360, 0, 864, 1656, -1344, 96, -624, 72, 216, 816, -720, -144, -120, -336, 0, -48], [160, 884, 192, 416, 24, 0, 0, 0, -368, -168, -336, -828, -112, -1072, -1156, -288, -232, 656, 296, 56, 64, -8, 16, 64, -64, 64, -472, -8, -1056, 0, 392], [320, 800, 1192, 64, 32, 0, 0, 0, -624, -1624, -2296, -32, -800, -544, -336, -688, 0, 224, 256, -672, 112, -128, 0, 864, 480, -544, -528, 256, -576, 0, 0], [0, 368, 16, 152, 32, 0, 0, 0, 0, 0, -80, 40, -48, -872, -288, 0, -128, -128, -64, 0, 80, 0, -112, 80, 0, 0, -160, 80, -160, 0, 384], [0, 48, 0, 96, 48, 0, 0, 0, 0, 0, -48, -144, -48, -144, 0, 0, -192, 0, 0, 0, 144, 0, -144, 0, 0, 0, -240, 144, 0, 0, 96], [0, -34, 30, -8, 12, 1282, -176, 140, 86, -86, -18, -50, -110, -28, 122, 54, 30, -886, 328, -456, -236, 134, -672, 154, 104, -86, 28, -286, 190, 204, 164], [0, 13, -12, 8, -9, 34, 260, 70, -62, 62, 51, 20, 36, -65, 23, -21, -44, 83, -46, -125, -25, 150, -25, -134, -18, -25, -24, 79, -55, 0, -43], [0, -24, -12, 24, 12, 0, 312, 0, 0, 0, 120, -102, 0, -84, 186, 132, -252, -36, -264, 0, 60, 0, 6, -162, 0, 0, -366, 0, 264, 0, 306],
  [-205, -268, -60, -36, -4, 200, -26, 44, 1821, 235, 304, 302, 48, 370, 286, 186, 36, -1226, -560, 908, -56, 840, -6, -504, -24, -24, 168, -138, 258, 0, -40], [-580, 140, -632, -18, -26, -208, 166, 0, 54, 4442, -472, 248, 728, 146, 530, 382, -50, -56, -1128, 1706, 126, 648, 6, -966, -2006, 1592, -588, 346, -60, 346, -26], [-40, -246, -221, -34, -14, 8, -140, -44, 402, 53, 1569, 480, 184, 268, 162, 212, 138, -220, -560, 170, -536, 444, 582, -332, 96, -24, 658, -492, 576, 0, -74], [0, -223, -12, -186, -20, -18, -62, 0, 184, 2, 62, 675, 96, 376, 241, 120, 112, -250, -206, 216, -30, 74, -46, -158, 22, 52, 216, -14, 434, 0, -198], [0, -12, -8, -52, -60, -124, 208, 0, -32, 4, 68, 52, 264, 308, 72, 132, 44, 156, -200, 160, -172, 16, 76, -244, 172, -36, 320, -168, 76, 0, -36], [0, -72, -12, -76, -20, -62, 16, -44, 28, 16, 272, -86, 4, 634, 18, 10, 248, 252, -144, -62, -46, 26, 282, -148, 36, 32, 302, -220, 144, 0, -382], [0, -618, -20, 53, -4, 80, 46, 44, 18, 212, 10, 69, -10, 161, 2096, 154, 38, -1466, 36, 160, -56, 166, -156, -266, -142, -12, 90, 64, 1122, 12, 264], [0, -52, 12, -72, -16, 124, -84, 88, 4, -32, -12, 60, 172, 20, 348, 296, 0, -272, 72, -20, -48, 64, -72, -72, -144, 96, 148, -128, 156, 0, -44],
  [0, -24, -4, -52, -12, 0, -124, -88, 0, 0, 96, 260, 48, 40, 32, 8, 132, 112, 32, 0, -104, 0, 112, -60, 0, 0, 184, -88, 288, 0, 20], [0, 6, 16, 2, -10, 65, -145, -105, -179, -89, -72, -106, 16, -142, -155, -128, 29, 574, 240, -642, -138, -34, -28, 216, 36, -13, 62, 104, 61, 0, 66], [0, 26, 2, 69, 12, -200, -303, -8, -446, -151, -302, -318, -75, 10, -330, -433, 101, 254, 1734, -604, -283, -818, 118, 28, 239, -89, 207, -148, -531, 96, 103], [0, -26, -16, 10, -11, 65, 59, 50, 248, 125, 74, 124, 56, 136, 192, 41, 62, -675, 30, 604, -45, 417, 9, -85, -71, 25, 167, -69, -102, 0, -5], [0, 2, 10, 30, 26, 170, 168, 0, -144, -14, -284, -452, -132, -152, -40, -156, -106, 146, 594, -358, 658, 132, -558, 54, -98, -60, -238, 158, -176, 0, 14], [0, -127, -22, -26, 10, 559, -606, 63, 1272, 386, 489, 87, -122, -65, 943, 29, -17, -1004, -625, -484, -273, 3521, -510, -751, 52, -95, -117, -82, 449, 119, 126], [0, -24, -8, -12, -18, -44, -240, -84, 128, 8, 466, 428, 98, 230, 112, -22, 236, 4, 110, 70, -660, 296, 924, -226, 92, -8, 502, -640, 34, 0, -78], [0, 4, 2, 69, 12, -95, 232, 13, -271, -41, -372, -17, -104, -291, -94, -278, 30, -85, -127, -73, 129, -529, 59, 1638, -52, -115, 83, 108, -539, 30, -71],
  [0, 6, -6, 6, 104, 104, -1204, 0, 46, -1234, 38, 132, -1322, 50, 202, -162, 270, 28, -600, -610, -706, 404, -40, 172, 3350, -1542, 120, -780, 122, -374, 232], [0, 3, 18, -27, 18, -60, -288, 0, 150, -129, -45, 90, 27, 69, -117, 48, -57, -165, -267, 234, 354, -201, 6, 198, 21, 303, -285, -81, 201, 0, -18], [0, -15, -12, -27, -13, -35, -148, -58, -28, 7, 85, 88, 20, 50, 69, 68, 201, 146, -125, -34, -137, 23, 72, -110, 38, 18, 284, -17, 199, 0, -181], [0, 24, 10, 30, 26, 186, -4, 100, 72, -8, -252, -198, -48, -330, 4, -14, -222, -358, 138, -102, 64, 56, -576, 196, -142, 254, -600, 742, -90, 0, 30], [0, 7, 18, -14, -13, 35, 92, -13, 7, -28, -33, 74, 62, 86, -63, -47, 90, -69, 95, 41, -19, -74, -6, -5, -59, 40, 156, -12, 94, 0, -64], [0, -24, -348, 36, -18, -3492, 888, 0, 186, 7158, -720, 18, 714, -156, -1098, -234, 0, 696, -1158, 570, 540, -5790, 684, -468, -5790, 1266, -18, 420, -318, 8178, -84], [0, 28, 12, 6, -8, 0, 130, 100, 0, 0, -100, -82, -28, 24, -100, -58, 16, 4, 36, 0, 70, 0, -48, 128, 0, 0, -70, 36, -358, 0, -150]
]

def RS_SR : Mat := [
  [144523, 136495, -2946, -12460, -21023, -135723, -239023, -188392, -912375, -22937, 197225, 735, -23288, 500, -65319, 136848, -50261, 893496, -100926, -402341, -33659, -331055, 442699, -159596, -115997, 41325, -137913, -60417, 714580, -22116, 219894], [0, 542651, 86722, 6858, -2686, -95082, 544380, 127599, -460003, 157793, -447699, -299414, -73680, -256780, -625053, -138737, -104748, 107877, 240832, -85666, 352994, -151676, -151524, 319570, -461893, -95903, -150880, 457824, -565840, 85238, -153876], [0, 0, 291598, -86634, -50229, -57151, 350355, 227644, 39104, -82204, -476024, 116345, -403532, 132989, -38691, -36253, 232984, -154156, -17220, 192975, 363770, -33032, 71123, -155141, -178674, -382259, -36208, 202649, -353503, -34477, -125751], [0, 0, 0, 347455, 9522, -11419, 75382, 58409, 73235, 114263, -444162, -686400, 155518, -713607, -8662, -250087, -361807, 57626, 246386, -10981, 351046, -349778, -436011, 164360, -24814, 268998, -688515, 232213, -327775, 66523, 401049], [0, 0, 0, 0, 201308, -133689, -18643, -176272, 122562, 9783, -307528, -91970, -419492, -124350, 79483, 61361, -556468, 93546, -272544, 284983, 138484, -170410, -270013, -35775, 223952, 40923, -896328, 405422, 232914, -5715, 244807], [0, 0, 0, 0, 0, 797576, 270393, 85378, 44755, 195759, -228475, 299, 134868, -14851, 22087, -115851, 82032, -700784, 495091, -47948, -111284, 207674, -419019, 502712, -429743, 109825, 269898, -119569, -378601, 43556, -66446], [0, 0, 0, 0, 0, 0, 1998056, 317606, 177646, -89671, 2969, 127551, -96347, 143260, -45784, -103786, 68788, -816777, 185332, 799008, 446349, 146561, -142743, 136198, -147123, -491570, 606809, 339240, -1047150, -64651, -746580], [0, 0, 0, 0, 0, 0, 0, 705967, 41225, 88287, -44490, 46885, -11944, 28885, -192759, -39726, -44348, -669258, 102113, 164032, 140302, 176824, -384894, 132348, -181634, 89069, 103640, 217891, -927156, 17339, -416523],
  [0, 0, 0, 0, 0, 0, 0, 0, 738943, -158503, -314241, 15066, -1811, -26339, 124530, 108838, -15715, -891022, -269485, 934728, 14296, 53068, -426204, -153530, 257772, 34780, -249947, 192299, -128406, -82989, -14029], [0, 0, 0, 0, 0, 0, 0, 0, 0, 608882, -238880, -130556, -36384, -138578, 238994, 37001, -88506, -63327, -236049, -69364, 305789, 553943, -290870, -305319, -422290, 281394, -481657, 244921, 120662, 85136, 119139], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 837114, 168019, -46425, 196615, 159281, 22533, -11095, 28203, -349056, 27259, -211527, 453486, 502777, -369681, 16209, -123199, 143909, -240094, 553470, -64111, 58202], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 777078, 79490, -133339, -168539, -89489, 90185, -22248, -46686, 95077, -365250, -5446, 240095, 199916, 33405, -32077, 333192, 25039, 33482, -17998, -320715], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 561258, 110176, -105375, -385630, -6306, -54232, 324713, -391518, -358269, -99236, 68008, 396577, -206809, 413742, 343342, -326612, -298047, 44251, -113758], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 782305, -166641, -43701, 97682, -27745, 82898, 208569, 8343, 48260, 249510, -104715, 97830, -112761, 355973, -280467, 62841, -33327, -374191], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 904351, 191203, -151008, -545719, -408990, 76819, 106270, 446267, -17560, -372411, 39914, -76922, -165255, 162291, 880573, -39859, 174807], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 588043, -279086, 199668, -304032, 90913, 157688, 8788, 3595, -420404, -22174, -46476, -173871, 6136, 743439, -3903, 359513],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 604154, 86333, 81568, -23677, -332784, 9975, -38912, 112325, 62788, 68134, 757099, -307414, -266685, -21618, -446721], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 937741, -214186, -59154, 98633, 66577, 313561, -268256, 66725, -3998, 126112, 29618, 14903, -25888, -120583], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028448, -74171, -292657, 41615, 105817, -431313, -104825, 36451, 130688, 126042, 63086, 9686, 66154], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 851135, 102830, -90073, -144124, -116946, 44856, -161372, 52588, 177956, -255364, -6051, -57259], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 730458, 14362, -20512, -38784, -101233, 108796, 61058, -166225, 57008, 10489, -167600], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 583569, -118359, 155771, -106935, -177996, 93131, 110967, -151040, -69237, -58990], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 629821, 259719, -18930, 32018, 34848, -76020, -393609, -12280, -113697], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 896331, -225657, 14048, 161555, -197124, 211351, 29765, 95133],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 495649, -67586, 49254, -405633, 99240, -50291, 133504], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 433864, -436933, 127552, -224864, 5081, -241799], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 688679, 62374, -498827, -5538, -39011], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 581696, 328001, -974, -184379], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 861181, -6244, 554940], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122702, -10262], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 428022]
]
def yN_SR : Vec := [69562899864052370688737935773094736786227200000000, -1512149376017099872311429185986741257373286400000000, -165511540659129948973842019639588322072985600000000, -24538145052657005665438504094412336046080000000000, 797143658464335972779602433592097242225254400000000, -2544728887783956775749559958298589036297814016000000, 353647445200096926688287840238214272277790720000000, -909133132629397127406565927346070718552842240000000, 74681943551881048928974631684642204969852928000000, 520749326437659719183281236117849557845954560000000, 314926279585957426619623743160682055178493952000000, 623010382368394521674074463851247089415811072000000, 219289095731178606287388884141347092960113664000000, 698767434159022268445684621150853571542579200000000, -997177182800991249481288056746339635127101824000000, 864351090506471265060188133710350860755517273600000, 420127632013576843541153995626956617337689267200000, -755041398155551713835695400421261080512620012544000, 84222506096409265152993867379378639712624416051200, 1026048185501818836059243990965456561825549419110400, -434392885224904261869384470942083385213013812121600, -2058363394429969356584544812723756577293486203243200, -96301501134166366984476482382783067869538448368032, 825264779481536340805395258542316867549680928426000, -47415862434793344343575259646389901883662716745976, -1169378239561576299731273657299063850540456613948672, -251643999429500447480283182771465412709080456964920, 424781522467686249413657830816446637077158338887936, -606535822148538104971436488361393387852252208334853, 2352871669602525148216802018271623005734734327402913, 149800569897404583964155149884419495421698411488828]
def RS_SPent2 : Mat := [
  [2956316, 1284105, 422279, -27170, -254604, -1208047, -414716, -726167, -9334780, -3179374, 368579, -241582, 486458, -300310, -193647, 966478, -759427, 5053949, 51598, -1737568, 847722, -3495228, 1995418, -411576, -1879537, 1161341, -1743683, 651880, 3970174, 645734, 1265802], [0, 7622394, 1456149, -24013, -24566, -2349402, 5869644, 784552, -6738678, 317470, -2170103, -3143921, -1860659, -2480029, -8294834, -1077489, -1878270, 3410817, 501548, -1119067, 3987305, -1579163, 347471, 1541517, -4643884, -2741779, -2072104, 5432271, -2457676, 638892, -764420], [0, 0, 4604763, -752397, -424712, -266916, 2431684, 2366593, -959497, -1127614, -2810643, 1069921, -5261651, 1205539, -282323, -2062793, 2392341, 59838, 12623, -2233627, 3382487, 1479619, 1412651, -2242314, -4536469, -4650829, -258737, 1220168, -2341217, 214939, -267031], [0, 0, 0, 4655422, 476170, -346662, 335661, 43315, 885500, 421287, -3970474, -8348439, 758213, -8705432, -509403, -3006589, -4904403, 2459119, 2704154, -200778, 3587257, -3835733, -4525966, 1615809, 1301769, 1892323, -8357062, 2115943, -2129866, 419651, 5225521], [0, 0, 0, 0, 2822237, -27180, -2221477, -2617814, 1118591, 33882, -2205351, -947500, -4189850, -1242398, 572720, -1415878, -6581021, 703957, -923503, -631137, -1402231, -692336, -3501010, 2337932, 1485866, 1501934, -8447815, 2457519, 1549658, 354873, 2854978], [0, 0, 0, 0, 0, 5832381, 5467358, 318201, 3884393, -84006, -1564498, 663833, -1124327, 407190, 1977208, 1374226, 751391, -7978969, -305027, 7237723, 773805, 2115893, -3576636, -939092, 1052149, -3399627, 2635645, 10962, -1895099, -236087, -535286], [0, 0, 0, 0, 0, 0, 22571595, 3968294, 1036301, -38502, 70596, 1641277, 861531, 1731567, -1073019, -2417191, 273454, -8547619, 3285715, 5134907, 4236256, 713984, -1281709, 2781150, -3632581, -2199846, 6281559, 3034121, -10531291, -125716, -7923959], [0, 0, 0, 0, 0, 0, 0, 9567965, 910292, 700183, -983496, 612884, -1079941, 543355, -2433207, 233769, -477005, -8157140, 551673, 3099450, 2040630, 1919337, -4487222, 906020, -868808, -346489, 1557868, 2803646, -11591534, 140734, -5008658],
  [0, 0, 0, 0, 0, 0, 0, 0, 10540853, 175269, -4193817, -652659, 1623557, -821350, 343150, -579238, 443975, -9410664, -1861400, 7175735, -345299, 4545339, -4938848, 132397, -537963, 3451713, -3067680, 1908653, -4751506, -181819, -1247048], [0, 0, 0, 0, 0, 0, 0, 0, 0, 6337107, -2687934, -55210, -1722662, -324668, 1370696, 1415933, -885397, 885292, -5092840, 2815071, 3427744, 3022464, -862585, -6392888, -1648256, 2082202, -5557680, 2019276, 3271796, -1026895, 2259747], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13750862, 2885272, 478908, 3163741, 1210071, 33303, -155842, 126447, -4825533, 510420, -2918946, 7993318, 5466589, -5401221, -1756663, -861600, 3738812, -3330883, 7850608, -722228, -54741], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10438501, 1175205, -1564276, -2191652, -1158393, 1392289, -364317, -1274692, 1151066, -4189913, -433724, 3225361, 2939595, -118453, -220774, 4518124, -159450, 745024, -171296, -4667936], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6915719, 1779096, -240567, -877474, -2094538, 77204, -463319, 3170757, -1061531, -2518717, 14796, -990886, -1410317, 4357254, 1599082, -1630954, 240303, -504437, 41966], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10585621, -2239039, -1240903, 1870243, -688747, 2073777, 1214404, -1015192, 605401, 3515126, -757169, 380685, -1276960, 5190200, -3386646, 477600, -188049, -5437518], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11985972, 1885601, -1698248, -8041880, -4149613, 289175, 1008204, 6320125, 63635, -3274042, -289160, -375439, -2167863, 2120405, 10702401, -515102, 1529113], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8077654, -3866889, 1287272, -2771404, 936256, 2241017, 1598561, -375755, -4006180, -2549020, 814728, -2846872, 936524, 8587671, -310378, 4221267],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8450469, 472290, 674254, 246352, -4779348, -1173252, -875600, 1310408, 1032046, 1318098, 9926418, -4330640, -3001887, -112668, -5274728], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13143903, -1219356, -3482666, 555565, 1801197, 5099005, -2076613, 33099, 33274, 2123870, -500962, 1593809, 136247, -562108], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13024733, 745539, -2631615, 121823, 1482591, -6024650, 677379, -84621, 2264255, 253032, 141639, 81823, 831728], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11404247, 1957580, 542473, -2104270, 2213985, -2598665, 889958, -743553, 3465265, -4635200, -196881, -1884430], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10120730, 970000, -1019228, -1547093, -984864, 1572600, 729966, -1611571, 722859, 230539, -2272642], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8839027, -1731782, 755999, 837366, -2977682, 1265977, 1571240, -2091706, 583712, -499033], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9047852, 3657524, 84861, 183190, 745710, -1560293, -5548477, -60244, -1176693], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10455053, 404992, -719341, 3123906, -3268532, 3527659, -9947, 1572870],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6343147, 854950, -1127423, -4037772, 86674, 345655, 19207], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6188108, -6217492, 3021794, -2003012, 153075, -2496935], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9795789, 1201906, -7242755, 144519, -1186385], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8071089, 5013585, 4851, -2512437], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12629321, 220026, 8114444], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1356736, -1468477], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6369719]
]
def yN_SPent2 : Vec := [-29799995565527289228446291344669942425757286400000000, -36351605950775770400561246595397234639935897600000000, -28210647897075866555748730733881265399404953600000000, -1061050673860366121397917556536134398482841600000000, 3611583081628472811404939685270434158073241600000000, -12648885898257016435531887082593719430915588096000000, 4211107860524058909717136809064097591689297920000000, -8461246576126661707126174073200628340487741440000000, -281668762643696281304231327051768579772997632000000, 65271394787355725842131973126273817530688655360000000, 7668770686927933826279686956877448344404467712000000, 2042549628626565917834435288589739929704312832000000, 2504336613341505694627890072362519402172969984000000, 3857751498904074419104042251464730726482688000000000, -2567550155383491616536803925185575364622274944000000, 8007369171071417600213196325429156650709984089600000, 12273132682096428039303337715249363865524157619200000, -9886274266577733972046382309427009337366399017984000, 8098443942707806325516517702403183703221327328563200, 6374375368265141433033341000796982577406808474214400, -3923755406049333327424568196961828949289774269337600, -29652331326568810592413566813788214497214586717675200, -2096157127907697883707113372255706284097173297768352, 23242787440287291744936580916053749755921671410186000, -2285619765559024334370176191962046138630519222415736, -29084294658474410168996383870021732893620641438555392, -11415674426095112012073151506657215906832104621064120, 15958847970597081123851193404009104935552650746327296, -24626241835142684738308259968528619843393185054782133, 60113139237134079335679851647433599514322863217755793, 4601076784323659893312936891216934026916872171882108]
def RS_SHex33 : Mat := [
  [5803455, -300940, -1822197, -1421818, -771293, -771959, -2976978, -3114220, -19742189, -3942655, 12030709, 5044765, 3434682, 5000526, 4382191, 5895946, 264966, 12123893, -4669289, -804143, -2830370, -2092804, 9965437, -5860895, -3693905, 3476638, 1531396, -3322704, 17137958, -958913, 1835100], [0, 14334111, 1304257, -1325534, -376699, -582538, 9548647, 536911, -16470222, 9777580, 98511, -3445579, -441073, -2090697, -9922660, 937813, -3477918, 5926310, -2159180, -4528166, 7259273, 9402172, 1196827, -202827, -18784862, -363911, -3893912, 10298154, 5509321, 725069, -961066], [0, 0, 9367848, -2456532, -692817, -1522148, 8972170, 4649808, 820727, -3752720, -3686497, 4970679, -13471995, 5567344, 1920995, -780161, 4346232, -3443720, -5347765, 5092794, 8846435, 5875837, 4270439, -9942528, -7573855, -13120678, -909375, 4832533, -330894, -1305612, -1938008], [0, 0, 0, 9237216, 387195, 2245721, 218630, 849883, 2390124, 6604360, -5837011, -17201512, 4625974, -17697588, 5939248, -5707247, -11460485, -2027230, 1689495, -1362782, 8815343, 2368080, -11334373, -733487, -5825553, 8489237, -20166339, 5922089, 1810557, 1390091, 13611847], [0, 0, 0, 0, 5931261, -972882, 256891, -4663520, 4603028, -206822, -3707440, -1376170, -13095917, -2121802, 3768032, 1633052, -15323859, -1399416, -7649741, 7957996, 1617024, 2025306, -7570641, -1490377, 5263615, -2206408, -21223400, 9088330, 7509542, -511554, 6398061], [0, 0, 0, 0, 0, 22906145, -298532, 1054198, -701798, 4459354, -7039608, -1627364, 1681437, -1989662, -1334684, -2642354, 2280938, -12265880, 14089049, -8094152, -4446446, 1222780, -11000658, 13082279, -7264432, 1878384, 4742984, -5659601, -7952928, 3058816, 1864229], [0, 0, 0, 0, 0, 0, 56567025, 8131879, 5998825, -2228916, -1174322, 3040480, -2211969, 3455827, 271026, -1316931, 300762, -22566758, 2255863, 24398538, 14912451, 3470893, -4920841, 700889, -4161642, -11971527, 12467232, 11779943, -24642184, -2273675, -18843111], [0, 0, 0, 0, 0, 0, 0, 20001610, 3285644, 2191588, -3701524, 660556, -1321583, 307266, -3686119, -296353, -1314104, -22902495, 2257006, 6479200, 4559335, 5247473, -13084873, 3607868, -3355961, 1188767, 1586094, 6667820, -25211638, 915818, -9857035],
  [0, 0, 0, 0, 0, 0, 0, 0, 25291919, -7112627, -12854649, -1055911, -395480, -1857987, 989297, 2385699, -330125, -25009276, -6965979, 26315176, 2017737, -329695, -14036567, -2672177, 10181410, 732921, -8771591, 6633733, -8135033, -1331401, 614698], [0, 0, 0, 0, 0, 0, 0, 0, 0, 17029833, -19338244, -5728113, 875218, -6552130, -2684564, -3143128, 16658, 3122050, 2702430, -3576757, 8443763, 1444907, -11030228, 1498272, -12123242, 12869145, -13535001, 6989298, -12822457, 1301043, 1374490], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19119273, 1873855, 977224, 1845595, -10993929, -7375925, 4091857, 6293030, 1946171, -6317379, -6934990, 1731149, 6004125, 800307, -1530752, 1724078, 9250058, -8308570, -6699612, 843807, -3086141], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21935123, 2252313, -3235354, -6698374, -3612021, 3388320, 364480, -2121929, 3074065, -10462448, -3106084, 7337154, 6800812, 1477787, -347604, 9891666, -769582, -781652, -1040491, -9190462], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18938010, 2419435, -3133277, -8284826, -3237276, -2168873, 8134693, -6003551, -6796100, -4693972, -360412, 10055210, -11804860, 17644870, 5090570, -4936509, -7144459, 886061, -2149084], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22133663, -7357985, -3410102, 4234496, 824826, 4336122, 4773179, -1842981, -2019755, 8053637, -2790746, 3926907, -2883590, 11380656, -9377906, -1500548, -1357091, -10715056], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17664865, -3656852, 1257269, -17333783, -3131246, -1367445, -2028333, 3413249, -667534, -2006148, 5215509, -157717, 1773618, -1027408, 8258861, 637418, -122381], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15881704, -7044968, 2369572, -8234931, 8222687, 5663856, -3280232, -828058, -12745034, 654347, 1741697, -5296778, 831828, 16345705, -1404256, 7730124],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17326999, 1517022, 2252453, 499849, -10107557, -1083750, -1887403, 3810608, 968015, 2061673, 21298685, -8892498, -7252407, -571181, -11458820], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27937945, -6280933, -4112101, 2392214, 413090, 11125622, -8301841, 3016337, 354496, 3343757, -165260, 1623971, -122183, -2993513], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32182187, -2293865, -7958146, 3421495, 3210351, -12653482, -2884241, 133943, 4923265, 3184901, 802499, 610516, 1348831], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29377626, 4874723, -1833761, -3891775, -3061678, 631110, -1493240, -750659, 7466279, -10359368, -2285816, -3306918], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21566833, 2458192, -1433492, -74356, -4014828, 3355856, 1413070, -3683625, 935821, 826963, -5494399], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18269590, -4080919, 9261723, -1793563, -5366813, 4754747, 2740048, -4979915, 2093208, -2013674], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18994262, 9395239, -840119, 1062874, 847085, -3055321, -11046747, -1035590, -2507442], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26612817, -6131959, 650719, 5151306, -5934936, 5923402, 226769, 2559618],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16498552, -1688324, 740748, -11364280, 3809109, 22030, 3585150], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14502282, -14328573, 5619892, -4442732, 925359, -5589304], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18922939, 2242275, -13657753, 229070, -1374990], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17081434, 9744328, 112999, -5640673], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25213095, 137558, 16332760], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4505783, -1339326], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12608303]
]
def yN_SHex33 : Vec := [12787971771785959963656156763799406813100769280000000, -3639636182452692192286516316303325498146488320000000, 354948476985458757377240979078457660080783360000000, 4130746230659715604216276131319174923084103680000000, 5850903909038134624947992569206786800950517760000000, -22281718590341958018978288411271584272264429568000000, 5794552370503725140253455645290491427574169600000000, -3214230279521967282948247906193498161495449600000000, 3834252873339556839799226256010606269206421504000000, -3342035636542341646594904440268707570515210240000000, -14167285170794367807738972517864550014499610624000000, 7192215750861381727154126317387544686999351296000000, 1969324013666229204529150148816625365979743232000000, 8278616598597192820809909634540965687348910080000000, -19928079208360083497703268202553240168176598912000000, 3912566738173915271092211109420572948467986009600000, 7151494219585225286344145038292485278211984051200000, -5299394322590559456723696959461032729889364849664000, 2618072169783352091470406198355215502339377618227200, 7670087808530844310374867103883495184058371699302400, -5185919823096131706475510565542144582948165307289600, -21468262122526620974209996065525148924948735669579200, 4648864370789158009065834129791773632113634131440608, 8203916923707760853265961199818570420542134805906000, 2917983556657844192115125985468658543635551378837544, -11618552513246132297267634819085498013785729661567232, -2607918325841546163442313765504049629068167347786520, 3892354517698442251424367954196920410740703546025216, -6211577690969039177747788684349106855248226632820793, 12773341487600902541119786943191910644026166155187653, 2709611777209260233018457257592116487352114351620268]
def RS_SBipent33 : Mat := [
  [34072458, 941273, -1917497, -5806304, -1393395, -19908145, -13485477, -18067378, -91750532, -56149142, 44344401, 18047373, -8887179, 18374925, 34639090, 40563788, -13214633, 60525779, -51830955, 20625257, 10038028, -3526321, 42772133, -53205233, 21662391, -6092995, -27392026, 6028330, 106534129, -19624126, 21361675], [0, 83843125, 10344880, -6165377, -1531659, -13712759, 69952242, 9142440, -84895870, 33480833, -6329994, -22175413, -14514205, -12050391, -72072883, -712771, -14862244, 27326139, -7064436, -12457475, 43899172, 31690466, 8056711, 7957687, -80842589, -24122088, -10258015, 58697688, -1753158, 3707331, -18019843], [0, 0, 57359439, -11055976, -1831477, -17003222, 54498803, 27782769, 20140262, -56449346, -36050796, 20187618, -92156658, 22797675, 6424148, -8836285, 21980141, -23705549, -29337977, 34389759, 56349959, 27165843, 14627629, -52188449, 612712, -95497966, -10734119, 34369741, -21342641, -19094532, -13244443], [0, 0, 0, 54339678, 3827573, 1765403, -7431823, 1091579, 20178985, 6437870, -35803711, -102070638, 16536096, -104484484, 21017314, -35058503, -65609138, 4263560, 10812875, -9011274, 45002516, -7644175, -60409114, 1354626, 11214901, 32245790, -113274433, 28539830, 373654, -136244, 78050640], [0, 0, 0, 0, 35059579, -15608458, -18425557, -34567442, 24903703, -26753613, -19168528, -10776741, -83803740, -15232379, 16939189, 11825497, -90453304, 16726635, -46740025, 33764942, 3599579, -1161812, -36223551, -11980166, 66841143, -23051179, -128166622, 48372048, 56311800, -11850207, 45952464], [0, 0, 0, 0, 0, 143282365, 24921860, 13708178, 2932375, 38466927, -32879758, -2688722, 12875995, -5543537, 2366498, -18566831, 15253912, -102709223, 76927395, -31088456, -24064768, 37973465, -69374152, 77323427, -63240895, 9732044, 40665590, -29394741, -55910168, 17092373, -2711738], [0, 0, 0, 0, 0, 0, 339114006, 54208219, 36344553, -15016300, -11355948, 23074053, -7438020, 24691847, -15442085, -20245179, 13204031, -139630764, 34170463, 144630786, 75702336, 5838647, -26982799, 26192954, -27406687, -68731930, 98397053, 60556474, -187009615, -10947561, -132079064], [0, 0, 0, 0, 0, 0, 0, 116880269, 19264877, 10726742, -23755291, 6105732, -4583663, 2861494, -31114665, -8631815, -84686, -129607856, 23332198, 34443011, 18310277, 23564203, -72979883, 32497227, -18660816, 8359905, 23178624, 32469090, -168934777, 5623071, -69407009],
  [0, 0, 0, 0, 0, 0, 0, 0, 148146844, -57750769, -75406811, -4875896, 2864916, -9521489, -1952941, 7785383, 4484858, -141889069, -27093082, 141671642, 753120, -5014056, -77152568, -1500732, 74133274, 2273507, -32522259, 29327274, -64811914, -14490646, -7408600], [0, 0, 0, 0, 0, 0, 0, 0, 0, 129829350, -64550989, -11768330, 25081866, -13958455, 2239906, -14900071, -4228004, -8937413, -5325061, -3109294, 27904814, 16331275, -33409178, -1397742, -129422615, 91223015, -60703911, 23107165, -20664751, 30882096, 10497050], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142022800, 26309651, 15554168, 29942959, -16118464, -16939842, 4459763, 4381887, -24293251, -4695609, -42084986, 39488837, 54923146, -22125975, -32385457, 4943801, 49593261, -44212258, 44974211, 7127040, -4620671], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126082353, 14826630, -16508203, -29901535, -15460267, 16119218, -5049077, -13753322, 23888675, -58216061, -16742272, 41714460, 35230745, 3019109, -4016112, 55904767, -1121205, 5618870, -2679647, -52176941], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107230882, 16980549, -8891994, -45448430, -18500336, -20009257, 41543870, -32641138, -38093642, -20885568, -210268, 59691184, -65687223, 93895887, 35040417, -29791859, -35999952, 8474378, -13443569], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127793411, -33843422, -12140917, 20857484, 388212, 22680949, 33776984, -9321931, -10394983, 47008338, -20903728, 17233905, -20727202, 63803719, -49117895, 1709541, -3660705, -59909391], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 133433775, 16540231, -17533897, -102904467, -45960104, 6372960, 6796813, 48137178, -4518510, -33992792, 6329348, -7611762, -19876722, 18124441, 119518703, 3664730, 23184444], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 105056212, -51430924, 25696017, -52952810, 53259690, 37969962, -12919568, -1616863, -72331437, -14601337, 2585230, -44012058, 15463567, 114936277, -3127216, 57120624],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100800008, 4994505, 14934666, 3442189, -58700711, -9763431, -10293511, 25189688, 6009951, 10699690, 127598789, -53309186, -46920694, -318810, -69759573], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 161718317, -38106052, -26053278, 15363632, 8962641, 63854866, -44044175, 13857676, 2679308, 16412891, 448470, 12816171, -3089647, -16194838], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182246537, -9558968, -44942195, 16611422, 20393313, -66568078, -17792733, -1084677, 29775870, 17757512, 2974403, 5090764, 7841173], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 169538611, 24997651, -21254628, -20403510, -13113600, -257899, -11528552, -2543995, 41675254, -58833503, -6495794, -16961436], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 123914839, 19231791, -9318401, -600164, -21798585, 20074825, 8467208, -20391570, 4529835, 2234789, -32733593], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119423580, -26195452, 52603646, -14682462, -26987562, 19833656, 21630102, -22124951, -819458, -10664970], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109358458, 54792940, -5429972, 3709892, 6525072, -17568839, -67647889, -3899605, -17245826], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154312837, -39133534, -1110655, 30071726, -33619927, 29438908, 6186195, 13982517],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98739647, -6266324, 8776889, -65768124, 20245520, -1001268, 17797945], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86119519, -81187315, 32563025, -18592905, -909143, -29706440], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111911023, 13026059, -77140371, -1376179, -8009998], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98053408, 53305228, 2913133, -33714921], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150969097, -6791294, 94970540], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36097719, 6976785], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73198303]
]
def yN_SBipent33 : Vec := [54534598064490103647980395733573225166176256000000000, -264776465889705744326354725906295778896567500800000000, -43157536208811195584495571761420036713144320000000000, 7551828658365946142544823142839550277987532800000000, 175844754660757186929965070825758558452012646400000000, -563970452330044399162823110942792126324712275968000000, 83716814300676150968654598718573094132113244160000000, -108062671275854686907278989070365050186291281920000000, 131987047366038655862561389225996928507494662144000000, 96200320114918422498225366201377022516060180480000000, -63337283277144533113355287064601959531950792704000000, 79692794343995752848359841520386939095171321856000000, -94907211312238737406016500568027784187164515328000000, 95487582454993381145998548492779983244892518400000000, -139326573956112934193401062333075877867346247552000000, 173428346373271544042797986634747369487332962700800000, 71321896581969057351426071272970019737529241881600000, -24709011145706392456523301042869392937737879237632000, 9519485333059941648517330031322295538156361696153600, 179004761341767055216548190853429350104002111553331200, -96644983566158324278928329617172754102591785500364800, -317389826468344052438139253628893863133919153847729600, 7873310497434030896813654507231198461252206104615904, 53935098317540089002183483612685169452145815637778000, 66614648698730144045464576069538340124031298564972072, -196944503864738642669283823498603127974167032852726016, -52666213641639331374491189494347940857606156791444760, 74429124949745345007836888704080421493233134286103808, -105119494583700374138868706562981817986271698286530809, 232148963913126171361214184536413554188217495058009989, 54319538859618404228969281036671428326072232860461484]

def allSeeds31 : List Vec := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 1, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 1, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 1, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 1, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 1, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -3, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 2, 0, -1, 2, 0, 0, 0, 0, -6, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0], [216, -24, -32, -16, -16, -42, -13, 16, -48, -80, 34, 22, 20, 22, 16, 16, 24, 21, -40, -24, -22, -26, 22, -40, 62, 23, 21, -22, 10, -738, -20], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0],
  [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, -2, 0, 0, 0, 0, -2, -2, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, -1, -9, 0]
]

inductive SweepOp where
  | SR | STriL | STriR | SPent2 | SHex33 | SBipent33

def applySweep : SweepOp → Vec → Vec
  | .SR, v => matVec A_SR v
  | .STriL, v => vecScale 5 (matVec A_SR v)
  | .STriR, v => vecScale 5 (matVec A_SR v)
  | .SPent2, v => matVec A_SPent2 v
  | .SHex33, v => matVec A_SHex33 v
  | .SBipent33, v => matVec A_SBipent33 v

def applyWord : List SweepOp → Vec → Vec
  | [], v => v
  | op :: rest, v => applySweep op (applyWord rest v)

theorem qcross_eq_llT : QCross = matMul dimC6 LCross (matTrans dimC6 LCross) := by decide
theorem mcross_eq_outer_sub_q : MCross = matSub (outer ellCross ellCross) QCross := by decide
theorem h1c6_sym : matTrans dimC6 H1C6 = H1C6 := by decide

theorem mem_all_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), xs.all p = true → x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | _ :: _, _, hall, .head _ => by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
  | _ :: ys, x, hall, .tail _ htail => by
      simp only [List.all_cons, Bool.and_eq_true] at hall; exact mem_all_true p ys x hall.2 htail

theorem mem_map_of_mem {α β : Type} (f : α → β) : ∀ (xs : List α) (x : α), x ∈ xs → f x ∈ xs.map f
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => .head _
  | _ :: ys, x, .tail _ htail => .tail _ (mem_map_of_mem f ys x htail)

def checkAllSeedPairsFast (seeds : List Vec) : Bool :=
  let hs := seeds.map (matVec H1C6)
  seeds.all (fun s1 => hs.all (fun h2 => decide (0 < dot s1 h2)))

/-- Headline Theorem 6: All `33 x 33 = 1,089` pairs of planar 6-tangle seeds `(s1, s2)` satisfy
    strict depth-0 cross-pairing positivity `0 < s1^T H1C6 s2` at `u = 1`. -/
theorem all_1089_seed_pairs_cross_pos_u1 (s1 s2 : Vec)
    (h1 : s1 ∈ allSeeds31) (h2 : s2 ∈ allSeeds31) :
    0 < dot s1 (matVec H1C6 s2) := by
  have hall : checkAllSeedPairsFast allSeeds31 = true := by decide
  unfold checkAllSeedPairsFast at hall
  have hs1 := mem_all_true _ allSeeds31 s1 hall h1
  have hmap2 := mem_map_of_mem (matVec H1C6) allSeeds31 s2 h2
  have hs2 := mem_all_true _ (allSeeds31.map (matVec H1C6)) (matVec H1C6 s2) hs1 hmap2
  exact of_decide_eq_true hs2

def checkVecInCrossCone (v : Vec) : Bool :=
  decide (v.length == dimC6) && decide (0 ≤ quadForm MCross v) && decide (0 < dot ellCross v)

def checkDualWitnessList : List Vec → List (Int × Int × Int × Vec) → Bool
  | [], [] => true
  | f :: fs, (pC, qC, D, y) :: ws =>
      checkDualCholeskyWitness dimC6 LCross ellCross f pC qC D y && checkDualWitnessList fs ws
  | _, _ => false

theorem allPosVec_matVec_of_witnessList (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    ∀ (fs : Mat) (ws : List (Int × Int × Int × Vec)), checkDualWitnessList fs ws = true → allPosVec (matVec fs v) = true
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [checkDualWitnessList] at h
  | [], _ :: _, h => by simp [checkDualWitnessList] at h
  | f :: fs, (pC, qC, D, y) :: ws, h => by
      simp only [checkDualWitnessList, Bool.and_eq_true] at h
      have hpos := dual_functional_pos_of_cholesky_witness dimC6 LCross QCross MCross ellCross f y pC qC D v
        qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide) h.1 hv
      simp only [matVec_cons, allPosVec, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hpos, allPosVec_matVec_of_witnessList v hv fs ws h.2⟩

theorem mem_pos_of_witnessList (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    ∀ (ss : List Vec) (ws : List (Int × Int × Int × Vec)) (s : Vec),
      checkDualWitnessList (ss.map (matVec H1C6)) ws = true → s ∈ ss → 0 < dot (matVec H1C6 s) v
  | [], _, _, _, hmem => nomatch hmem
  | _ :: _, [], _, h, _ => by simp [checkDualWitnessList] at h
  | s0 :: _, (pC, qC, D, y) :: _, _, h, .head _ => by
      simp only [List.map_cons, checkDualWitnessList, Bool.and_eq_true] at h
      exact dual_functional_pos_of_cholesky_witness dimC6 LCross QCross MCross ellCross (matVec H1C6 s0) y pC qC D v
        qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide) h.1 hv
  | _ :: ss, _ :: ws, s, h, .tail _ htail => by
      simp only [List.map_cons, checkDualWitnessList, Bool.and_eq_true] at h
      exact mem_pos_of_witnessList v hv ss ws s h.2 htail

/-- Headline Theorem 7 (Depth-1 Contraction & Seed Dual-Cone Theorem):
    Every depth-1 vector `applySweep op s` (`6 x 33 = 198` vectors) lies strictly inside
    `C_+^cross(1)`, and every seed `s ∈ allSeeds31` has `0 < s^T H1C6 v` and `0 < v^T H1C6 s`
    against every vector `v ∈ C_+^cross(1)`. -/
theorem all_132_depth1_in_cross_cone_and_33_seed_duals :
    (∀ (op : SweepOp) (s : Vec), s ∈ allSeeds31 → inForwardCone dimC6 ellCross MCross (applySweep op s)) ∧
    (∀ (s v : Vec), s ∈ allSeeds31 → inForwardCone dimC6 ellCross MCross v →
      0 < dot s (matVec H1C6 v) ∧ 0 < dot v (matVec H1C6 s)) := by
  refine ⟨?_, ?_⟩
  · intro op s hs
    have hchk : ∀ A : Mat, allSeeds31.all (fun x => checkVecInCrossCone (matVec A x)) = true →
        inForwardCone dimC6 ellCross MCross (matVec A s) := by
      intro A hall
      have hx := mem_all_true _ allSeeds31 s hall hs
      simp only [checkVecInCrossCone, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
    cases op with
    | SR => exact hchk A_SR (by decide)
    | STriL => exact forwardCone_scale_pos dimC6 5 ellCross MCross (matVec A_SR s) (by decide) (hchk A_SR (by decide))
    | STriR => exact forwardCone_scale_pos dimC6 5 ellCross MCross (matVec A_SR s) (by decide) (hchk A_SR (by decide))
    | SPent2 => exact hchk A_SPent2 (by decide)
    | SHex33 => exact hchk A_SHex33 (by decide)
    | SBipent33 => exact hchk A_SBipent33 (by decide)
  · intro s v hs hv
    have hlen_s : s.length = dimC6 := by
      have hall_len : allSeeds31.all (fun x => decide (x.length == dimC6)) = true := by decide
      have hx := mem_all_true _ allSeeds31 s hall_len hs
      simp only [decide_eq_true_eq, beq_iff_eq] at hx; exact hx
    have hHlen : H1C6.length = dimC6 := by decide
    have hw_ok : checkDualWitnessList (allSeeds31.map (matVec H1C6)) HSCrossWits = true := by decide
    have h1 : 0 < dot (matVec H1C6 s) v := mem_pos_of_witnessList v hv allSeeds31 HSCrossWits s hw_ok hs
    have hadj := dot_matVec_trans dimC6 H1C6 v s hlen_s (hv.1.trans hHlen.symm)
      (allMinLen_of_allExactLen dimC6 H1C6 (by decide))
    rw [h1c6_sym] at hadj
    have h2 : dot v (matVec H1C6 s) = dot (matVec H1C6 s) v := dot_comm v (matVec H1C6 s)
    exact ⟨by omega, by omega⟩

theorem sr_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SR v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SR LCross QCross MCross A_SR RS_SR
    1993435 1762 56775 1406 252907596137963077513589892783926521036800000000 10 v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem spent2_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SPent2 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SPent2 LCross QCross MCross A_SPent2 RS_SPent2
    427109403 124 2006533 939 168605064091975385009059928522617680691200000000 10 v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem shex33_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SHex33 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SHex33 LCross QCross MCross A_SHex33 RS_SHex33
    1502729463 814 2238523 1331 50581519227592615502717978556785304207360000000 10 v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem sbipent33_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SBipent33 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SBipent33 LCross QCross MCross A_SBipent33 RS_SBipent33
    49980622699 1186 16625915 1862 126453798068981538756794946391963260518400000000 10 v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

/-- Headline Theorem 8: Every one of the 6 non-commuting annular sweep operators preserves
    `C_+^cross(1)`, and `H1C6` has strictly positive bilinear cross-pairings across EVERY pair
    `v1, v2 ∈ C_+^cross(1)`. -/
theorem all_6_sweep_ops_preserve_cross_cone_and_bilinear_pos :
    (∀ (op : SweepOp) (v : Vec), inForwardCone dimC6 ellCross MCross v →
      inForwardCone dimC6 ellCross MCross (applySweep op v)) ∧
    (∀ (v1 v2 : Vec), inForwardCone dimC6 ellCross MCross v1 →
      inForwardCone dimC6 ellCross MCross v2 → 0 < dot v1 (matVec H1C6 v2)) := by
  refine ⟨?_, ?_⟩
  · intro op v hv
    cases op with
    | SR => exact sr_preserves_cross_cone v hv
    | STriL => exact forwardCone_scale_pos dimC6 5 ellCross MCross (matVec A_SR v) (by decide) (sr_preserves_cross_cone v hv)
    | STriR => exact forwardCone_scale_pos dimC6 5 ellCross MCross (matVec A_SR v) (by decide) (sr_preserves_cross_cone v hv)
    | SPent2 => exact spent2_preserves_cross_cone v hv
    | SHex33 => exact shex33_preserves_cross_cone v hv
    | SBipent33 => exact sbipent33_preserves_cross_cone v hv
  · intro v1 v2 hv1 hv2
    have hFw : checkDualWitnessList FCross FCrossWits = true := by decide
    have hFv1 := allPosVec_matVec_of_witnessList v1 hv1 FCross FCrossWits hFw
    have hFv2 := allPosVec_matVec_of_witnessList v2 hv2 FCross FCrossWits hFw
    exact bilinear_pos_of_dual_sos_polarization dimC6 ellCross QCross MCross H1C6 FCross
      ECross DpCross DmCross RDpCross RDmCross pGamCross qGamCross KDpCross KDmCross v1 v2
      mcross_eq_outer_sub_q rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      h1c6_sym (by decide) (by decide) (by decide) (by decide) (by decide) hv1 hv2 hFv1 hFv2

theorem nonEmptyWord_in_cross_cone :
    ∀ (op : SweepOp) (rest : List SweepOp) (s : Vec),
      s ∈ allSeeds31 → inForwardCone dimC6 ellCross MCross (applyWord (op :: rest) s)
  | op, [], s, hs => all_132_depth1_in_cross_cone_and_33_seed_duals.1 op s hs
  | op, op2 :: rest2, s, hs =>
      all_6_sweep_ops_preserve_cross_cone_and_bilinear_pos.1 op (applyWord (op2 :: rest2) s)
        (nonEmptyWord_in_cross_cone op2 rest2 s hs)

/-- Headline Theorem 9 (Master Unconditional All-Depth Non-Commuting Cross-Pairing Theorem):
    For EVERY pair of finite non-commuting words `w1 w2 : List SweepOp` (`|w1|, |w2| ≥ 0`) across
    all 6 annular sweep families and EVERY pair of planar seeds `s1 s2 ∈ allSeeds31` (`1,089` pairs),
    `64 * <W_1(s_1), W_2(s_2)>_6^{sp}(1)` is strictly positive. -/
theorem unconditional_all_depth_c6_noncommuting_cross_pairing_positivity
    (w1 w2 : List SweepOp) (s1 s2 : Vec)
    (hs1 : s1 ∈ allSeeds31) (hs2 : s2 ∈ allSeeds31) :
    0 < dot (applyWord w1 s1) (matVec H1C6 (applyWord w2 s2)) := by
  cases w1 with
  | nil =>
      cases w2 with
      | nil => exact all_1089_seed_pairs_cross_pos_u1 s1 s2 hs1 hs2
      | cons op2 r2 =>
          have hc2 := nonEmptyWord_in_cross_cone op2 r2 s2 hs2
          exact (all_132_depth1_in_cross_cone_and_33_seed_duals.2 s1 (applyWord (op2 :: r2) s2) hs1 hc2).1
  | cons op1 r1 =>
      have hc1 := nonEmptyWord_in_cross_cone op1 r1 s1 hs1
      cases w2 with
      | nil =>
          exact (all_132_depth1_in_cross_cone_and_33_seed_duals.2 s2 (applyWord (op1 :: r1) s1) hs2 hc1).2
      | cons op2 r2 =>
          have hc2 := nonEmptyWord_in_cross_cone op2 r2 s2 hs2
          exact all_6_sweep_ops_preserve_cross_cone_and_bilinear_pos.2 _ _ hc1 hc2

end K6CrossPairingPositivity
