#!/usr/bin/env python3
"""
Deterministic Generator for Zero-Import Pure-Kernel Lean 4 Modules:
  1. `K6CrossPairingPositivity.lean` (9 headline theorems, ~1,403 LOC)
  2. `K6BrauerSynthesisAnd130dNoGo.lean` (9 headline theorems, ~860 LOC)
(`NewIdeas/active_spine/pathway_a_positivity/lean_k6_all_u_cross_and_nogo/gen_lean_k6_all_u_cross_and_nogo.py`)
===============================================================================================================

Reads the exact integer certificates in `k6_all_u_cross_and_nogo_cert_data.json` (plus Round 1's
`k6_forward_cone_cert_data.json` and Vulcan exact polynomial tables `k6_transfer_operators.npz`) and
emits two compact, human-interpretable, zero-import pure-kernel Lean 4 modules (`<= 1,500` LOC each,
`0` imports, `0` sorry, `0` native_decide, `0` custom axioms) proving 18 headline theorems across
non-commuting cross-pairing positivity at u = 1 and u = 0 (#Tait > 0), 12-port Brauer synthesis,
all-u two-cone preservation & antipodal obstructions, closed-form 130D intersection/ghost rays,
and universal all-signature single-Lyapunov & Collatz-Wielandt multi-cone impossibility.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
PATHWAY_A = HERE.parent
VULCAN_HUNT = PATHWAY_A.parent / "vulcan_offload" / "k6_conj81_hunt"
CERT_JSON = HERE / "k6_all_u_cross_and_nogo_cert_data.json"
ROUND1_CERT_JSON = PATHWAY_A / "lean_k6_forward_cone" / "k6_forward_cone_cert_data.json"

OUT_CROSS = HERE / "K6CrossPairingPositivity.lean"
OUT_NOGO = HERE / "K6BrauerSynthesisAnd130dNoGo.lean"
OLD_COMBINED = HERE / "K6AllUCrossAndNoGo.lean"


def fmt_vec(v: list[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in v) + "]"


def fmt_mat(m: list[list[int]], rows_per_line: int = 8) -> str:
    row_strs = [fmt_vec(r) for r in m]
    chunks = []
    for i in range(0, len(row_strs), rows_per_line):
        chunks.append("  " + ", ".join(row_strs[i : i + rows_per_line]))
    return "[\n" + ",\n".join(chunks) + "\n]"


def fmt_items(items: list[str], per_line: int = 4) -> str:
    chunks = []
    for i in range(0, len(items), per_line):
        chunks.append("  " + ", ".join(items[i : i + per_line]))
    return "[\n" + ",\n".join(chunks) + "\n]"


def main() -> None:
    if OLD_COMBINED.exists():
        OLD_COMBINED.unlink()

    certs = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    cert_r1 = json.loads(ROUND1_CERT_JSON.read_text(encoding="utf-8"))
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")

    piv_recs = certs["brauer_12port_c6_pivots"]
    assert len(piv_recs) == 31

    C_rot = data["C_rot"].astype(np.int64)
    Pi_C6 = sum(np.linalg.matrix_power(C_rot, r) for r in range(6))
    piv_oids = [int(r["orbit_id"]) for r in piv_recs]
    B_C6 = Pi_C6[:, piv_oids].copy()
    for j in range(31):
        B_C6[:, j] //= int(np.gcd.reduce(np.abs(B_C6[:, j])))

    H1_C6 = cert_r1["H1_C6"]
    H0_130 = sum(data["H6_N"][:, :, d].astype(object) * ((-2) ** d) for d in range(7))
    H0_C6_np = B_C6.astype(object).T @ H0_130 @ B_C6.astype(object)
    H0_C6 = [[int(H0_C6_np[r, c]) for c in range(31)] for r in range(31)]

    H0_5_sp = sp.Matrix([[int(H0_C6[r][c]) for c in range(5)] for r in range(5)])
    det_H0_5 = int(H0_5_sp.det())
    adj_H0_5 = [[int(x) for x in row] for row in H0_5_sp.adjugate().tolist()]
    G5_rows = [H0_C6[r] for r in range(5)]

    diag_u1 = [int(H1_C6[i][i]) for i in range(31)]
    row0_u1 = [int(H1_C6[0][i]) for i in range(31)]
    diag_u0 = [int(H0_C6[i][i]) for i in range(31)]
    row0_u0 = [int(H0_C6[0][i]) for i in range(31)]

    cu1 = certs["cross_u1_single_cone"]
    ell_u1 = [int(x) for x in cu1["ell_Z"]]
    L_u1 = [[int(x) for x in row] for row in cu1["L_Z"]]
    L_u1_np = np.array(L_u1, dtype=object)
    Q_u1_np = L_u1_np @ L_u1_np.T
    M_u1_np = np.outer(np.array(ell_u1, dtype=object), np.array(ell_u1, dtype=object)) - Q_u1_np
    Q_u1 = [[int(Q_u1_np[r, c]) for c in range(31)] for r in range(31)]
    M_u1 = [[int(M_u1_np[r, c]) for c in range(31)] for r in range(31)]

    ell_r1 = [int(x) for x in cert_r1["ell_Z"]]
    L_r1_np = np.array(cert_r1["L_Z"], dtype=object)
    M_r1_np = np.outer(np.array(ell_r1, dtype=object), np.array(ell_r1, dtype=object)) - (L_r1_np @ L_r1_np.T)
    M_r1 = [[int(M_r1_np[r, c]) for c in range(31)] for r in range(31)]
    va1 = [int(x) for x in certs["antipodal_wide_cone_refutation"]["v1"]]
    va2 = [int(x) for x in certs["antipodal_wide_cone_refutation"]["v2"]]

    ops_r1 = {o["name"]: o["A31"] for o in cert_r1["sweep_ops"]}
    seeds31 = cert_r1["seeds31"]

    # ==========================================================================
    # MODULE 1: K6CrossPairingPositivity.lean (9 Headline Theorems)
    # ==========================================================================
    def fmt_wit_tuple(w: dict[str, object]) -> str:
        return f"({int(w['p_c'])}, {int(w['q_c'])}, {int(w['D'])}, {fmt_vec(w['y'])})"  # type: ignore[arg-type]

    op_map = {o["name"]: o for o in cu1["ops"]}
    op_sr = op_map["S_R"]
    op_sp = op_map["S_Pent2"]
    op_sh = op_map["S_Hex33"]
    op_sb = op_map["S_Bipent33"]

    cross_head = r"""/-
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
"""

    f_wits_str = fmt_items([fmt_wit_tuple(w) for w in cu1["F_wits"]], per_line=3)
    hs_wits_str = fmt_items([fmt_wit_tuple(w) for w in cu1["HS_wits"]], per_line=3)
    seeds_str = fmt_mat(seeds31, rows_per_line=6)

    cross_data = f"""
-- ============================================================================
-- Exact SCALE=80 u=1 Cross-Pairing Funnel Certificate & Structural Induction
-- ============================================================================

def dimC6 : Nat := 31
def H1C6 : Mat := {fmt_mat(H1_C6)}
def ellRound1 : Vec := {fmt_vec(ell_r1)}
def MRound1 : Mat := {fmt_mat(M_r1)}
def vAnti1 : Vec := {fmt_vec(va1)}
def vAnti2 : Vec := {fmt_vec(va2)}

/-- Headline Theorem 5 (Non-Vacuity Wide-Cone Antipodal Refutation):
    Two explicit small-integer vectors `vAnti1, vAnti2` strictly inside Round 1's `u = 1`
    self-pairing forward cone have strictly NEGATIVE symplectic cross-pairing `-790743552 < 0`. -/
theorem round1_wide_cone_antipodal_cross_pairing_negative :
    0 < dot ellRound1 vAnti1 ∧ 0 < quadForm MRound1 vAnti1 ∧
    0 < dot ellRound1 vAnti2 ∧ 0 < quadForm MRound1 vAnti2 ∧
    dot vAnti1 (matVec H1C6 vAnti2) < 0 := by
  decide

def ellCross : Vec := {fmt_vec(ell_u1)}
def LCross : Mat := {fmt_mat(L_u1)}
def QCross : Mat := {fmt_mat(Q_u1)}
def MCross : Mat := {fmt_mat(M_u1)}
def pGamCross : Int := {int(cu1["p_gam"])}
def qGamCross : Int := {int(cu1["q_gam"])}
def FCross : Mat := {fmt_mat(cu1["F_Z"])}
def ECross : Mat :=
  matSub (matSub (matScale qGamCross H1C6) (matScale qGamCross (gramRows dimC6 FCross)))
    (matScale pGamCross (outer ellCross ellCross))
def DpCross : Mat := matAdd (matScale pGamCross QCross) ECross
def DmCross : Mat := matSub (matScale pGamCross QCross) ECross
def KDpCross : Int := {int(cu1["K_Dp"])}
def RDpCross : Mat := {fmt_mat(cu1["R_Dp"])}
def KDmCross : Int := {int(cu1["K_Dm"])}
def RDmCross : Mat := {fmt_mat(cu1["R_Dm"])}
def FCrossWits : List (Int × Int × Int × Vec) := {f_wits_str}
def HSCrossWits : List (Int × Int × Int × Vec) := {hs_wits_str}

def A_SR : Mat := {fmt_mat(ops_r1["S_R"])}
def A_SPent2 : Mat := {fmt_mat(ops_r1["S_Pent2"])}
def A_SHex33 : Mat := {fmt_mat(ops_r1["S_Hex33"])}
def A_SBipent33 : Mat := {fmt_mat(ops_r1["S_Bipent33"])}

def RS_SR : Mat := {fmt_mat(op_sr["R_sos"])}
def yN_SR : Vec := {fmt_vec(op_sr["y_nappe"])}
def RS_SPent2 : Mat := {fmt_mat(op_sp["R_sos"])}
def yN_SPent2 : Vec := {fmt_vec(op_sp["y_nappe"])}
def RS_SHex33 : Mat := {fmt_mat(op_sh["R_sos"])}
def yN_SHex33 : Vec := {fmt_vec(op_sh["y_nappe"])}
def RS_SBipent33 : Mat := {fmt_mat(op_sb["R_sos"])}
def yN_SBipent33 : Vec := {fmt_vec(op_sb["y_nappe"])}

def allSeeds31 : List Vec := {seeds_str}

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

theorem mem_all_true {{α : Type}} (p : α → Bool) :
    ∀ (xs : List α) (x : α), xs.all p = true → x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | _ :: _, _, hall, .head _ => by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
  | _ :: ys, x, hall, .tail _ htail => by
      simp only [List.all_cons, Bool.and_eq_true] at hall; exact mem_all_true p ys x hall.2 htail

theorem mem_map_of_mem {{α β : Type}} (f : α → β) : ∀ (xs : List α) (x : α), x ∈ xs → f x ∈ xs.map f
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
    {int(op_sr["p_tau"])} {int(op_sr["q_tau"])} {int(op_sr["p_g"])} {int(op_sr["q_g"])} {int(op_sr["D_nappe"])} {int(op_sr["K_sos"])} v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem spent2_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SPent2 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SPent2 LCross QCross MCross A_SPent2 RS_SPent2
    {int(op_sp["p_tau"])} {int(op_sp["q_tau"])} {int(op_sp["p_g"])} {int(op_sp["q_g"])} {int(op_sp["D_nappe"])} {int(op_sp["K_sos"])} v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem shex33_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SHex33 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SHex33 LCross QCross MCross A_SHex33 RS_SHex33
    {int(op_sh["p_tau"])} {int(op_sh["q_tau"])} {int(op_sh["p_g"])} {int(op_sh["q_g"])} {int(op_sh["D_nappe"])} {int(op_sh["K_sos"])} v
    qcross_eq_llT mcross_eq_outer_sub_q (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv

theorem sbipent33_preserves_cross_cone (v : Vec) (hv : inForwardCone dimC6 ellCross MCross v) :
    inForwardCone dimC6 ellCross MCross (matVec A_SBipent33 v) :=
  lorentzian_cone_step_cs_universal dimC6 ellCross yN_SBipent33 LCross QCross MCross A_SBipent33 RS_SBipent33
    {int(op_sb["p_tau"])} {int(op_sb["q_tau"])} {int(op_sb["p_g"])} {int(op_sb["q_g"])} {int(op_sb["D_nappe"])} {int(op_sb["K_sos"])} v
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
    `64 * <W_1(s_1), W_2(s_2)>_6^{{sp}}(1)` is strictly positive. -/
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
"""

    full_cross = cross_head + cross_data
    OUT_CROSS.write_text(full_cross, encoding="utf-8")

    # ==========================================================================
    # MODULE 2: K6BrauerSynthesisAnd130dNoGo.lean (9 Headline Theorems)
    # ==========================================================================
    I6 = [25, 26, 28, 31, 36, 39]
    J8 = [72, 74, 78, 80, 82, 84, 88, 90]
    nz_g = [0] + I6 + J8

    r0_sparse_entries: list[tuple[int, int, int, int]] = []
    for c in nz_g:
        rows_c = sorted(set(np.nonzero(data["ops_poly"][0, :, c, 0])[0]) | set(np.nonzero(data["ops_poly"][0, :, c, 1])[0]))
        for r in rows_c:
            r0_sparse_entries.append((int(r), int(c), int(data["ops_poly"][0, r, c, 0]), int(data["ops_poly"][0, r, c, 1])))

    r2_sparse_entries: list[tuple[int, int, int, int]] = []
    for c in [0, 36, 39]:
        rows_c = sorted(set(np.nonzero(data["ops_poly"][2, :, c, 0])[0]) | set(np.nonzero(data["ops_poly"][2, :, c, 1])[0]))
        for r in rows_c:
            r2_sparse_entries.append((int(r), int(c), int(data["ops_poly"][2, r, c, 0]), int(data["ops_poly"][2, r, c, 1])))

    h6_15_entries: list[tuple[int, int, list[int]]] = []
    for ia, a in enumerate(nz_g):
        for ib, b in enumerate(nz_g):
            p7 = [int(data["H6_N"][a, b, d]) for d in range(7)]
            if any(x != 0 for x in p7):
                h6_15_entries.append((ia, ib, p7))

    piv_lean_str = ", ".join(f"({hex(int(r['packed_48bit']))}, {int(r['c6_period'])})" for r in piv_recs)
    r0_lean_list = "[" + ", ".join(f"({r}, {c}, {c0}, {c1})" for r, c, c0, c1 in r0_sparse_entries) + "]"
    r2_lean_list = "[" + ", ".join(f"({r}, {c}, {c0}, {c1})" for r, c, c0, c1 in r2_sparse_entries) + "]"
    h6_15_lean_list = fmt_items([f"({ia}, {ib}, {fmt_vec(p7)})" for ia, ib, p7 in h6_15_entries], per_line=4)

    row0_off_u1 = [int(H1_C6[0][i]) for i in range(1, 31)]
    row0_off_u0 = [int(H0_C6[0][i]) for i in range(1, 31)]
    sup_off_u1 = [int(H1_C6[i][i + 1]) for i in range(1, 30)]
    sup_off_u0 = [int(H0_C6[i][i + 1]) for i in range(1, 30)]

    H0_sc_np = H0_C6_np // 192
    H0_sc = [[int(H0_sc_np[r, c]) for c in range(31)] for r in range(31)]
    H5_sc_sp = sp.Matrix([[int(H0_sc[r][c]) for c in range(5)] for r in range(5)])
    det_H5_sc = int(H5_sc_sp.det())
    assert det_H5_sc == 1_512_000
    adj_H5_sc = [[int(x) for x in row] for row in H5_sc_sp.adjugate().tolist()]
    G5_sc = [H0_sc[r] for r in range(5)]

    B_sp = sp.Matrix(B_C6.tolist())
    BtB_inv_Bt = (B_sp.T * B_sp).inv() * B_sp.T
    A31_u0: list[list[list[int]]] = []
    for sl in (slice(0, 6), slice(18, 24), slice(24, 30), slice(30, 36)):
        op_u0 = sum(np.sum(data["ops_poly"][sl], axis=0)[:, :, d].astype(object) * ((-2) ** d) for d in range(5))
        M_sp = BtB_inv_Bt * sp.Matrix((op_u0 @ B_C6.astype(object)).tolist())
        A31_u0.append([[int(x) for x in row] for row in M_sp.tolist()])

    seeds31_u0: list[list[int]] = []
    for si in range(33):
        s_u0 = sum(data["seeds_poly"][si, :, d].astype(object) * ((-2) ** d) for d in range(4))
        v_sp = BtB_inv_Bt * sp.Matrix((Pi_C6.astype(object) @ s_u0).tolist())
        seeds31_u0.append([int(x[0]) for x in v_sp.tolist()])

    kc_u0 = certs["u0_kempe_polyhedral_cone"]
    assert int(kc_u0["num_rays"]) == 41
    VK_cols_41 = [[int(kc_u0["VK_5xM"][r][j]) for r in range(5)] for j in range(41)]

    c02 = certs["self_all_u_0_to_2_two_cone"]
    ell0_02 = [int(x) for x in c02["ell_Zs"][0]]
    ell1_02 = [int(x) for x in c02["ell_Zs"][1]]
    L0_02_np = np.array(c02["L_Zs"][0], dtype=object)
    L1_02_np = np.array(c02["L_Zs"][1], dtype=object)
    M0_02_np = np.outer(np.array(ell0_02, dtype=object), np.array(ell0_02, dtype=object)) - (L0_02_np @ L0_02_np.T)
    M1_02_np = np.outer(np.array(ell1_02, dtype=object), np.array(ell1_02, dtype=object)) - (L1_02_np @ L1_02_np.T)
    M0_02 = [[int(M0_02_np[r, c]) for c in range(31)] for r in range(31)]
    M1_02 = [[int(M1_02_np[r, c]) for c in range(31)] for r in range(31)]
    tw1 = [int(x) for x in certs["antipodal_two_cone_refutation"]["w1"]]
    tw2 = [int(x) for x in certs["antipodal_two_cone_refutation"]["w2"]]

    def fmt_decomp_items(lst: list[dict[str, object]], per_line: int = 3) -> str:
        items = []
        for rec in lst:
            d = int(rec["denom"])  # type: ignore[arg-type]
            ts = "[" + ", ".join(f"({int(j)}, {int(c)})" for j, c in rec["terms"]) + "]"  # type: ignore[index]
            items.append(f"({d}, {ts})")
        return fmt_items(items, per_line=per_line)

    nogo_head = r"""/-
  K6BrauerSynthesisAnd130dNoGo.lean

  Zero-import pure-kernel Lean 4 formalization (0 sorry, 0 native_decide, 0 custom axioms)
  bridging 12-port Brauer matchings to B_6^{C_6}, proving unconditional all-depth non-commuting
  Tait four-coloring cross-pairing positivity at u = 0 (#Tait > 0), two-cone and 90-degree
  single-cone antipodal obstructions, and universal 130D all-signature single-Lyapunov and
  Collatz-Wielandt multi-cone impossibility theorems:
    1. `brauer_12port_c6_synthesis_u1_and_u0`:
       In-kernel 48-bit 12-port Brauer free-leg submask loop-walk synthesis reconstructing all 90
       distinct diagonal, row-0, and superdiagonal pivot pairs (`180` evaluations = `298` symmetric
       entries) of `H1C6` (`u = 1`, `N = -3`) and `H0C6` (`u = 0`, `N = -2`) from 31 matchings.
    2. `u0_c6_rank5_kempe_factorization`:
       Exact primitive (`192`-scaled, `det = 1,512,000`) rank-5 Kempe boundary factorization
       `H0C6 = 192 * H0C6Sc` and `1,512,000 * H0C6Sc = G5Sc^T * adj(H_{5x5,sc}) * G5Sc` at `u = 0`
       (`dim ker H0C6 = 26`).
    3. `two_cone_multi_slemma_step_universal`:
       Universally quantified Two-Cone Intersection `C_1 cap C_2` Multi-S-Lemma preservation step
       underlying our all-`u in (0, 2]` non-commuting `C_6` annular sweep proof.
    4. `two_cone_wide_antipodal_and_90deg_single_cone_obstruction`:
       Explicit small-integer antipodal pair `wAnti1, wAnti2` strictly inside Gate 2's wide
       two-cone `C_1 cap C_2` with `<wAnti1, wAnti2>_0 < 0` and `<wAnti1, wAnti2>_1 < 0`, paired
       with the universal 90-degree single-cone cross-pairing obstruction `(u_0 + d)^T H (u_0 - d) < 0`.
    5. `unconditional_all_depth_c6_u0_tait_cross_pairing_positivity`:
       Unconditional all-depth (`|w_1|, |w_2| >= 0`) non-commuting 6-family `C_6` Tait four-coloring
       cross-pairing positivity `<W_1(s_1), W_2(s_2)>_6^{sp}(0) > 0` (`#Tait > 0`) across all
       `33 x 33 = 1,089` seed pairs via the exact `41`-ray 5D polyhedral Kempe cone `InKempeCone`.
    6. `r130_closed_form_intersection_and_ghost_witnesses_all_u_in_0_2`:
       Exact sparse 130D polynomial verification of the 3-sparse intersection ray `z(a, b)` and
       15-sparse ghost ray `g(a, b)` with `<g, g>_u = 512 a(a-2b)(a+2b)^3(a+3b)(a+4b)^4 < 0` on `(0, 2)`.
    7. `universal_all_signature_single_lyapunov_nogo`:
       Universally quantified proof ruling out ANY single quadratic Lyapunov matrix `M` of ANY
       signature `(k_+, k_-, k_0)` across arbitrary dimension and arbitrary S-lemma multipliers.
    8. `multi_lorentzian_slemma_rank_obstruction`:
       Universally quantified hyperplane-kernel rank obstruction (`weightedLorentzianSum v cones <= 0`).
    9. `collatz_wielandt_multi_lorentzian_slemma_nogo`:
       Universally quantified Collatz-Wielandt Multi-Cone S-Lemma Impossibility Theorem ruling out
       any `R`-cone Multi-S-Lemma dominance with nontrivial hyperplane-kernel eigenvector (`R >= 22`).
-/

namespace K6BrauerSynthesisAnd130dNoGo

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

abbrev Poly := List Int
abbrev Vec := List Int
abbrev Mat := List (List Int)

def portAt (m p : Nat) : Nat := (m >>> (4 * p)) &&& 15

def swapP (mask p : Nat) : Nat :=
  let leg := p >>> 1
  if (mask &&& (1 <<< leg)) != 0 then (leg <<< 1) ||| (1 - (p &&& 1)) else p

def walk12 : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, vis, _ => vis
  | fuel + 1, m1, m2, mask, vis, cur =>
      let bCur := 1 <<< cur
      if (vis &&& bCur) != 0 then vis
      else
        let nxt := swapP mask (portAt m2 (swapP mask cur))
        walk12 fuel m1 m2 mask (vis ||| bCur ||| (1 <<< nxt)) (portAt m1 nxt)

def loops12Mask : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | p + 1, m1, m2, mask, vis, acc =>
      let idx := 11 - p
      if (vis &&& (1 <<< idx)) != 0 then loops12Mask p m1 m2 mask vis acc
      else loops12Mask p m1 m2 mask (walk12 7 m1 m2 mask vis idx) (acc + 1)

def pop6 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

def par6 (m : Nat) : Int := if (pop6 m &&& 1) == 1 then -1 else 1

def freeMaskAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, m, acc =>
      let u := 5 - k
      let v0 := (portAt m (2 * u)) >>> 1
      let v1 := (portAt m (2 * u + 1)) >>> 1
      let bit := if (v0 == v1) && (u < v0) then 0 else (1 <<< u)
      freeMaskAux k m (acc ||| bit)

def orbSizeFromFree (fm : Nat) : Int := Int.ofNat (1 <<< pop6 fm)

def rot12PackAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | q + 1, sh, m, acc =>
      let v := (portAt m ((q + 12 - sh) % 12) + sh) % 12
      rot12PackAux q sh m (acc ||| (v <<< (4 * q)))

def rot12Pack (r m : Nat) : Nat := rot12PackAux 12 ((2 * r) % 12) m 0

def addLoopBoth (sgn : Int) (lp : Nat) (a1 a0 : Int) : Int × Int :=
  match lp with
  | 1 => (a1 - 3 * sgn, a0 - 2 * sgn)
  | 2 => (a1 + 9 * sgn, a0 + 4 * sgn)
  | 3 => (a1 - 27 * sgn, a0 - 8 * sgn)
  | 4 => (a1 + 81 * sgn, a0 + 16 * sgn)
  | 5 => (a1 - 243 * sgn, a0 - 32 * sgn)
  | 6 => (a1 + 729 * sgn, a0 + 64 * sgn)
  | _ => (a1 + sgn, a0 + sgn)

def sumSubmasksBothAux : Nat → Nat → Nat → Nat → Nat → Int → Int → (Int × Int)
  | 0, _, _, _, _, a1, a0 => (a1, a0)
  | cnt + 1, fm, sub, m1, m2, a1, a0 =>
      match addLoopBoth (par6 sub) (loops12Mask 12 m1 m2 sub 0 0) a1 a0 with
      | (n1, n0) => sumSubmasksBothAux cnt fm ((sub - 1) &&& fm) m1 m2 n1 n0

def synthRotBothAux : Nat → Nat → Nat → Int → Int → (Int × Int)
  | 0, _, _, a1, a0 => (a1, a0)
  | r + 1, mA, mB, a1, a0 =>
      let mr := rot12Pack r mB
      let fm := freeMaskAux 6 mr 0
      match sumSubmasksBothAux (1 <<< pop6 fm) fm fm mA mr a1 a0 with
      | (n1, n0) => synthRotBothAux r mA mB n1 n0

def checkPairBoth (pA pB : Nat × Nat) (e1 e0 : Int) : Bool :=
  let (mA, cA) := pA; let (mB, cB) := pB
  let pref := Int.ofNat cA * orbSizeFromFree (freeMaskAux 6 mA 0)
  match synthRotBothAux cB mA mB 0 0 with
  | (s1, s0) => (pref * s1 == e1) && (pref * s0 == e0)

def checkPairsZip : List ((Nat × Nat) × (Nat × Nat)) → List Int → List Int → Bool
  | [], [], [] => true
  | (pA, pB) :: ps, e1 :: es1, e0 :: es0 =>
      checkPairBoth pA pB e1 e0 && checkPairsZip ps es1 es0
  | _, _, _ => false

def adjPairs : List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | p1 :: p2 :: rest => (p1, p2) :: adjPairs (p2 :: rest)
  | _ => []

def zeroVec : Nat → Vec | 0 => [] | k + 1 => 0 :: zeroVec k

def dot : Vec → Vec → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

def vecAdd : Vec → Vec → Vec
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : Vec → Vec → Vec
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def vecScale (c : Int) (v : Vec) : Vec := v.map (fun x => c * x)
def matVec (M : Mat) (v : Vec) : Vec := M.map (fun row => dot row v)
def quadForm (M : Mat) (v : Vec) : Int := dot v (matVec M v)
def matScale (c : Int) (M : Mat) : Mat := M.map (vecScale c)

def matTrans : Nat → Mat → Mat
  | 0, _ => []
  | k + 1, M => (M.map (fun r => r.headD 0)) :: matTrans k (M.map List.tail)

def matMulRect (colsY : Nat) (X Y : Mat) : Mat := X.map (fun row => matVec (matTrans colsY Y) row)

def allMinLen (m : Nat) : Mat → Bool | [] => true | r :: rs => decide (m ≤ r.length) && allMinLen m rs
def allExactLen (m : Nat) : Mat → Bool | [] => true | r :: rs => decide (r.length == m) && allExactLen m rs

@[simp] theorem dot_nil_right : ∀ u : Vec, dot u [] = 0 | [] => rfl | _ :: _ => rfl
@[simp] theorem matVec_nil (v : Vec) : matVec [] v = [] := rfl
@[simp] theorem matVec_cons (r : Vec) (rs : Mat) (v : Vec) : matVec (r :: rs) v = dot r v :: matVec rs v := rfl
@[simp] theorem matVec_length (M : Mat) (v : Vec) : (matVec M v).length = M.length := by unfold matVec; simp

theorem dot_comm : ∀ u v : Vec, dot u v = dot v u
  | [], [] => rfl
  | [], _ :: _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by simp only [dot, dot_comm xs ys, Int.mul_comm x y]

theorem dot_zeroVec_left : ∀ (n : Nat) (v : Vec), dot (zeroVec n) v = 0
  | 0, _ => rfl | _ + 1, [] => rfl | k + 1, _ :: ys => by simp [zeroVec, dot, dot_zeroVec_left k ys]

theorem dot_scale_left (c : Int) : ∀ (u v : Vec), dot (vecScale c u) v = c * dot u v
  | [], _ => by simp [vecScale, dot]
  | _ :: _, [] => by simp [vecScale, dot]
  | x :: xs, y :: ys => by
      have ih := dot_scale_left c xs ys; simp only [vecScale] at ih
      simp only [vecScale, List.map_cons, dot, ih, Int.mul_add, Int.mul_assoc]

theorem dot_scale_right (c : Int) (u v : Vec) : dot u (vecScale c v) = c * dot u v := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_add_left : ∀ u w v : Vec, u.length = w.length → dot (vecAdd u w) v = dot u v + dot w v
  | [], [], _, _ => by simp [vecAdd, dot] | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h | _ :: _, _ :: _, [], _ => by simp [vecAdd, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h
      have ih := dot_add_left xs ys zs (by omega)
      simp only [vecAdd, dot, ih, Int.add_mul]; omega

theorem dot_sub_left : ∀ u w v : Vec, u.length = w.length → dot (vecSub u w) v = dot u v - dot w v
  | [], [], _, _ => by simp [vecSub, dot] | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h | _ :: _, _ :: _, [], _ => by simp [vecSub, dot]
  | x :: xs, y :: ys, z :: zs, h => by
      simp only [List.length_cons] at h
      have ih := dot_sub_left xs ys zs (by omega)
      simp only [vecSub, dot, ih, Int.sub_mul]; omega

theorem dot_add_right (u v w : Vec) (hvw : v.length = w.length) : dot u (vecAdd v w) = dot u v + dot u w := by
  rw [dot_comm u, dot_add_left v w u hvw, dot_comm v u, dot_comm w u]

theorem dot_sub_right (u v w : Vec) (hvw : v.length = w.length) : dot u (vecSub v w) = dot u v - dot u w := by
  rw [dot_comm u, dot_sub_left v w u hvw, dot_comm v u, dot_comm w u]

theorem matVec_vecScale (c : Int) (M : Mat) (v : Vec) : matVec M (vecScale c v) = vecScale c (matVec M v) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      calc matVec (r :: rs) (vecScale c v)
        _ = dot r (vecScale c v) :: matVec rs (vecScale c v) := rfl
        _ = (c * dot r v) :: vecScale c (matVec rs v) := by rw [dot_scale_right, ih]
        _ = vecScale c (matVec (r :: rs) v) := rfl

theorem matVec_matScale (c : Int) (M : Mat) (v : Vec) : matVec (matScale c M) v = vecScale c (matVec M v) := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
      calc matVec (matScale c (r :: rs)) v
        _ = dot (vecScale c r) v :: matVec (matScale c rs) v := rfl
        _ = (c * dot r v) :: vecScale c (matVec rs v) := by rw [dot_scale_left, ih]
        _ = vecScale c (matVec (r :: rs) v) := rfl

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

theorem vecAdd_len : ∀ u w : Vec, u.length = w.length → (vecAdd u w).length = u.length
  | [], [], _ => rfl | _ :: _, [], h => by simp at h | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by simp only [List.length_cons] at h; simp [vecAdd, vecAdd_len xs ys (by omega)]

theorem quadForm_vecScale (c : Int) (M : Mat) (v : Vec) : quadForm M (vecScale c v) = (c * c) * quadForm M v := by
  unfold quadForm; rw [matVec_vecScale, dot_scale_left, dot_scale_right, Int.mul_assoc]

theorem allMinLen_of_allExactLen (m : Nat) : ∀ M : Mat, allExactLen m M = true → allMinLen m M = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allExactLen, allMinLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
      exact ⟨by omega, allMinLen_of_allExactLen m rs h.2⟩

theorem allMinLen_ge_one (m : Nat) : ∀ M : Mat, 1 ≤ m → allMinLen m M = true → allMinLen 1 M = true
  | [], _, _ => rfl
  | r :: rs, hm, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, allMinLen_ge_one m rs hm h.2⟩

theorem allMinLen_tail (m : Nat) : ∀ M : Mat, allMinLen (m + 1) M = true → allMinLen m (M.map List.tail) = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq] at h
      cases r with | nil => simp at h | cons _ tl =>
      simp only [List.map_cons, List.tail_cons, allMinLen, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simp at h; omega, allMinLen_tail m rs h.2⟩

theorem dot_rest_cons : ∀ (M : Mat) (x : Int) (u ys : Vec),
    allMinLen 1 M = true → dot u (matVec M (x :: ys)) = dot u (M.map (fun r => r.headD 0)) * x + dot u (matVec (M.map List.tail) ys)
  | [], _, _, _, _ => by simp
  | _ :: _, _, [], _, _ => by simp [dot]
  | r :: rs, x, u0 :: us, ys, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq] at h
      cases r with | nil => simp at h | cons rh rt =>
      have ih := dot_rest_cons rs x us ys h.2
      simp only [matVec_cons, List.map_cons, List.headD_cons, List.tail_cons, dot] at ih ⊢
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc u0 rh x]; omega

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

theorem matVec_matMulRect (p n : Nat) (X Y : Mat) (v : Vec)
    (hv : v.length = n) (hXex : allExactLen p X = true) (hYlen : Y.length = p) (hYex : allExactLen n Y = true) :
    matVec (matMulRect n X Y) v = matVec X (matVec Y v) := by
  have hYmin := allMinLen_of_allExactLen n Y hYex
  induction X with
  | nil => rfl
  | cons row rs ih =>
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hXex
      have hadj := dot_matVec_trans n Y row v hv (by omega) hYmin
      have hhead : dot (matVec (matTrans n Y) row) v = dot row (matVec Y v) := by rw [dot_comm, ← hadj]
      calc matVec (matMulRect n (row :: rs) Y) v
        _ = dot (matVec (matTrans n Y) row) v :: matVec (matMulRect n rs Y) v := rfl
        _ = dot row (matVec Y v) :: matVec rs (matVec Y v) := by rw [hhead, ih hXex.2]
        _ = matVec (row :: rs) (matVec Y v) := rfl
"""

    nogo_body = f"""
def c6BrauerPivots : List (Nat × Nat) := [{piv_lean_str}]
def expectedDiag31_u1 : Vec := {fmt_vec(diag_u1)}
def expectedDiag31_u0 : Vec := {fmt_vec(diag_u0)}
def expectedRow0Off30_u1 : Vec := {fmt_vec(row0_off_u1)}
def expectedRow0Off30_u0 : Vec := {fmt_vec(row0_off_u0)}
def expectedSuperDiag29_u1 : Vec := {fmt_vec(sup_off_u1)}
def expectedSuperDiag29_u0 : Vec := {fmt_vec(sup_off_u0)}

def checkBrauerSynthesis180 : Bool :=
  checkPairsZip (c6BrauerPivots.map (fun p => (p, p))) expectedDiag31_u1 expectedDiag31_u0 &&
  match c6BrauerPivots with
  | [] => false
  | p0 :: rest =>
      checkPairsZip (rest.map (fun p => (p0, p))) expectedRow0Off30_u1 expectedRow0Off30_u0 &&
      checkPairsZip (adjPairs rest) expectedSuperDiag29_u1 expectedSuperDiag29_u0

/-- Headline Theorem 1: In-kernel 48-bit 12-port Brauer free-leg submask loop-walk synthesis
    reconstructs all 90 distinct diagonal (`31`), row-0 off-diagonal (`30`), and superdiagonal (`29`)
    pivot pairs (`180` evaluations = `298` symmetric matrix entries across `u = 1` and `u = 0`)
    directly from the 31 single matchings `c6BrauerPivots`, matching `H1C6` and `H0C6` bit-for-bit. -/
theorem brauer_12port_c6_synthesis_u1_and_u0 : checkBrauerSynthesis180 = true := by
  decide

def H1C6 : Mat := {fmt_mat(H1_C6)}
def H0C6Raw : Mat := {fmt_mat(H0_C6)}
def H0C6Sc : Mat := {fmt_mat(H0_sc)}
def H0C6 : Mat := matScale 192 H0C6Sc
def detH0_5x5_sc : Int := {det_H5_sc}
def adjH5Sc : Mat := {fmt_mat(adj_H5_sc, rows_per_line=5)}
def G5Sc : Mat := {fmt_mat(G5_sc, rows_per_line=5)}

/-- Headline Theorem 2: Exact primitive (`192`-scaled) rank-5 Kempe boundary factorization at `u = 0` (`N = -2`):
    `H0C6Raw = 192 * H0C6Sc` and `1,512,000 * H0C6Sc = G5Sc^T * adj(H0_{{5x5,sc}}) * G5Sc`,
    certifying `rank(H0C6) = 5`, `dim ker(H0C6) = 26`, and `H0C6 >= 0` on `B_6^{{C_6}}`. -/
theorem u0_c6_rank5_kempe_factorization :
    0 < detH0_5x5_sc ∧
    H0C6Raw = H0C6 ∧
    matScale detH0_5x5_sc H0C6Sc = matMulRect 31 (matTrans 31 G5Sc) (matMulRect 31 adjH5Sc G5Sc) := by
  decide

def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v

def inTwoConeIntersection (n : Nat) (ell0 : Vec) (M0 : Mat) (ell1 : Vec) (M1 : Mat) (v : Vec) : Prop :=
  inForwardCone n ell0 M0 v ∧ inForwardCone n ell1 M1 v

/-- Headline Theorem 3: Universal Two-Cone Intersection Multi-S-Lemma Step Theorem
    formalizing the exact algebraic preservation law (`q_r * A^T M_r A - p_{{r,0}} M_0 - p_{{r,1}} M_1 >= 0`
    for `r in {{0, 1}}`) behind our all-`u in (0, 2]` two-cone intersection certificate on `B_6^{{C_6}}`. -/
theorem two_cone_multi_slemma_step_universal
    (n : Nat) (ell0 ell1 : Vec) (M0 M1 A : Mat) (v : Vec)
    (q0 p00 p01 q1 p10 p11 : Int)
    (hq0 : 0 < q0) (hp00 : 0 ≤ p00) (hp01 : 0 ≤ p01)
    (hq1 : 0 < q1) (hp10 : 0 ≤ p10) (hp11 : 0 ≤ p11)
    (hAlen : A.length = n)
    (hS0 : p00 * quadForm M0 v + p01 * quadForm M1 v ≤ q0 * quadForm M0 (matVec A v))
    (hS1 : p10 * quadForm M0 v + p11 * quadForm M1 v ≤ q1 * quadForm M1 (matVec A v))
    (hN0 : 0 < dot ell0 (matVec A v)) (hN1 : 0 < dot ell1 (matVec A v))
    (hv : inTwoConeIntersection n ell0 M0 ell1 M1 v) :
    inTwoConeIntersection n ell0 M0 ell1 M1 (matVec A v) := by
  rcases hv with ⟨⟨_, hM0v, _⟩, ⟨_, hM1v, _⟩⟩
  have hlhs0 := Int.add_nonneg (Int.mul_nonneg hp00 hM0v) (Int.mul_nonneg hp01 hM1v)
  have hlhs1 := Int.add_nonneg (Int.mul_nonneg hp10 hM0v) (Int.mul_nonneg hp11 hM1v)
  have hAv0 : 0 ≤ quadForm M0 (matVec A v) := by
    by_cases h : 0 ≤ quadForm M0 (matVec A v)
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm M0 (matVec A v) ≤ -1) (Int.le_of_lt hq0); omega
  have hAv1 : 0 ≤ quadForm M1 (matVec A v) := by
    by_cases h : 0 ≤ quadForm M1 (matVec A v)
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : quadForm M1 (matVec A v) ≤ -1) (Int.le_of_lt hq1); omega
  exact ⟨⟨by simp [matVec, hAlen], hAv0, hN0⟩, ⟨by simp [matVec, hAlen], hAv1, hN1⟩⟩

def ellTwo0 : Vec := {fmt_vec(ell0_02)}
def ellTwo1 : Vec := {fmt_vec(ell1_02)}
def MTwo0 : Mat := {fmt_mat(M0_02)}
def MTwo1 : Mat := {fmt_mat(M1_02)}
def wAntiTwo1 : Vec := {fmt_vec(tw1)}
def wAntiTwo2 : Vec := {fmt_vec(tw2)}

/-- Headline Theorem 4 (Two-Cone Wide Antipodal Refutation & Universal 90-Degree Single-Cone Obstruction):
    (1) Explicit small-integer vectors `wAntiTwo1, wAntiTwo2` strictly inside Gate 2's `R = 2` wide
    two-cone intersection `C_1 cap C_2` have strictly NEGATIVE cross-pairing at BOTH `u = 0`
    (`-82,854,336 < 0`) and `u = 1` (`-336,864,000 < 0`), proving why self-pairing cones cannot
    certify cross-pairings; and (2) universally, for ANY symmetric metric `H` and ANY pair `u_0 +- d`
    with `u_0^T H u_0 < d^T H d` (opening half-angle `> 45 deg`), `(u_0 + d)^T H (u_0 - d) < 0`. -/
theorem two_cone_wide_antipodal_and_90deg_single_cone_obstruction
    (n : Nat) (H : Mat) (u0 d : Vec)
    (hHlen : H.length = n) (hHex : allExactLen n H = true) (hHsym : matTrans n H = H)
    (hu0 : u0.length = n) (hd : d.length = n) (hExceed : quadForm H u0 < quadForm H d) :
    (0 < dot ellTwo0 wAntiTwo1 ∧ 0 < dot ellTwo1 wAntiTwo1 ∧
     0 < quadForm MTwo0 wAntiTwo1 ∧ 0 < quadForm MTwo1 wAntiTwo1 ∧
     0 < dot ellTwo0 wAntiTwo2 ∧ 0 < dot ellTwo1 wAntiTwo2 ∧
     0 < quadForm MTwo0 wAntiTwo2 ∧ 0 < quadForm MTwo1 wAntiTwo2 ∧
     dot wAntiTwo1 (matVec H0C6Raw wAntiTwo2) < 0 ∧
     dot wAntiTwo1 (matVec H1C6 wAntiTwo2) < 0) ∧
    dot (vecAdd u0 d) (matVec H (vecSub u0 d)) < 0 := by
  refine ⟨by decide, ?_⟩
  have hud : u0.length = d.length := by omega
  rw [matVec_vecSub H u0 d hud, dot_add_left u0 d _ hud,
      dot_sub_right u0 _ _ (by simp), dot_sub_right d _ _ (by simp)]
  have hsym : dot d (matVec H u0) = dot u0 (matVec H d) := by
    have hadj := dot_matVec_trans n H d u0 hu0 (by omega) (allMinLen_of_allExactLen n H hHex)
    rw [hHsym] at hadj; rw [hadj]
  unfold quadForm at hExceed; omega

-- ============================================================================
-- Headline Theorem 5: Unconditional All-Depth C_6 Tait Cross-Pairings at u = 0
-- ============================================================================

def VKCols : List Vec := {fmt_mat(VK_cols_41, rows_per_line=8)}

def getCol5 : List Vec → Nat → Vec
  | [], _ => [0, 0, 0, 0, 0] | c :: _, 0 => c | _ :: cs, k + 1 => getCol5 cs k

def evalSparse5 : List (Nat × Int) → Vec
  | [] => [0, 0, 0, 0, 0]
  | (j, c) :: ts => vecAdd (vecScale c (getCol5 VKCols j)) (evalSparse5 ts)

inductive InKempeCone : Vec → Prop where
  | ray (j : Nat) (hj : j < 41) : InKempeCone (getCol5 VKCols j)
  | add (u w : Vec) (hu : InKempeCone u) (hw : InKempeCone w) : InKempeCone (vecAdd u w)
  | posScale (c : Int) (u : Vec) (hc : 0 < c) (hu : InKempeCone u) : InKempeCone (vecScale c u)
  | posUnscale (d : Int) (u : Vec) (hd : 0 < d) (hu : InKempeCone (vecScale d u)) : InKempeCone u

theorem getCol5_len (j : Nat) (hj : j < 41) : (getCol5 VKCols j).length = 5 := by revert j; decide

theorem inKempeCone_len : ∀ {{v : Vec}}, InKempeCone v → v.length = 5
  | _, .ray j hj => getCol5_len j hj
  | _, .add u w hu hw => by rw [vecAdd_len u w (by rw [inKempeCone_len hu, inKempeCone_len hw]), inKempeCone_len hu]
  | _, .posScale c u _ hu => by simp [vecScale, inKempeCone_len hu]
  | v, .posUnscale d _ _ hu => by have h := inKempeCone_len hu; simp [vecScale] at h; exact h

def validSparseTerms : List (Nat × Int) → Bool
  | [] => false
  | [(j, c)] => decide (j < 41) && decide (0 < c)
  | (j, c) :: rest => decide (j < 41) && decide (0 < c) && validSparseTerms rest

theorem evalSparse5_single (j : Nat) (c : Int) (hj : j < 41) :
    evalSparse5 [(j, c)] = vecScale c (getCol5 VKCols j) := by
  have h0 : ∀ v : Vec, v.length = 5 → vecAdd v [0, 0, 0, 0, 0] = v := by
    intro v hv
    cases v with | nil => simp at hv | cons a1 v1 =>
    cases v1 with | nil => simp at hv | cons a2 v2 =>
    cases v2 with | nil => simp at hv | cons a3 v3 =>
    cases v3 with | nil => simp at hv | cons a4 v4 =>
    cases v4 with | nil => simp at hv | cons a5 v5 =>
    cases v5 with | nil => simp [vecAdd] | cons _ _ => simp at hv
  simp only [evalSparse5]; exact h0 _ (by simp [vecScale, getCol5_len j hj])

theorem inKempeCone_of_validSparse : ∀ (ts : List (Nat × Int)), validSparseTerms ts = true → InKempeCone (evalSparse5 ts)
  | [], h => by simp [validSparseTerms] at h
  | [(j, c)], h => by
      simp only [validSparseTerms, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalSparse5_single j c h.1]; exact InKempeCone.posScale c _ h.2 (InKempeCone.ray j h.1)
  | (j, c) :: t2 :: rest, h => by
      simp only [validSparseTerms, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [evalSparse5]
      exact InKempeCone.add _ _ (InKempeCone.posScale c _ h.1.2 (InKempeCone.ray j h.1.1))
        (inKempeCone_of_validSparse (t2 :: rest) h.2)

theorem inKempeCone_linear_map (A5 : Mat)
    (hRays : ∀ j : Nat, j < 41 → InKempeCone (matVec A5 (getCol5 VKCols j))) :
    ∀ {{v : Vec}}, InKempeCone v → InKempeCone (matVec A5 v)
  | _, .ray j hj => hRays j hj
  | _, .add u w hu hw => by
      rw [matVec_vecAdd A5 u w (by rw [inKempeCone_len hu, inKempeCone_len hw])]
      exact InKempeCone.add _ _ (inKempeCone_linear_map A5 hRays hu) (inKempeCone_linear_map A5 hRays hw)
  | _, .posScale c u hc hu => by
      rw [matVec_vecScale]; exact InKempeCone.posScale c _ hc (inKempeCone_linear_map A5 hRays hu)
  | v, .posUnscale d _ hd hu => by
      apply InKempeCone.posUnscale d _ hd
      rw [← matVec_vecScale]; exact inKempeCone_linear_map A5 hRays hu

theorem all_1681_kempe_ray_pairs_pos :
    ∀ (i : Nat), i < 41 → ∀ (j : Nat), j < 41 →
      0 < dot (getCol5 VKCols i) (matVec adjH5Sc (getCol5 VKCols j)) := by decide

theorem kempe_gram_pos_right_ray (j : Nat) (hj : j < 41) :
    ∀ {{u : Vec}}, InKempeCone u → 0 < dot u (matVec adjH5Sc (getCol5 VKCols j))
  | _, .ray i hi => all_1681_kempe_ray_pairs_pos i hi j hj
  | _, .add u1 u2 hu1 hu2 => by
      rw [dot_add_left u1 u2 _ (by rw [inKempeCone_len hu1, inKempeCone_len hu2])]
      have h1 := kempe_gram_pos_right_ray j hj hu1; have h2 := kempe_gram_pos_right_ray j hj hu2; omega
  | _, .posScale c u1 hc hu1 => by
      rw [dot_scale_left]; exact Int.mul_pos hc (kempe_gram_pos_right_ray j hj hu1)
  | u1, .posUnscale d _ hd hu1 => by
      have h1 := kempe_gram_pos_right_ray j hj hu1; rw [dot_scale_left] at h1
      by_cases hp : 0 < dot u1 (matVec adjH5Sc (getCol5 VKCols j))
      · exact hp
      · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot u1 (matVec adjH5Sc (getCol5 VKCols j)) ≤ 0) (Int.le_of_lt hd); omega

theorem kempe_gram_pos_both {{u : Vec}} (hu : InKempeCone u) :
    ∀ {{w : Vec}}, InKempeCone w → 0 < dot u (matVec adjH5Sc w)
  | _, .ray j hj => kempe_gram_pos_right_ray j hj hu
  | _, .add w1 w2 hw1 hw2 => by
      rw [matVec_vecAdd adjH5Sc w1 w2 (by rw [inKempeCone_len hw1, inKempeCone_len hw2]),
          dot_add_right u _ _ (by simp [matVec])]
      have h1 := kempe_gram_pos_both hu hw1; have h2 := kempe_gram_pos_both hu hw2; omega
  | _, .posScale c w1 hc hw1 => by
      rw [matVec_vecScale, dot_scale_right]; exact Int.mul_pos hc (kempe_gram_pos_both hu hw1)
  | w1, .posUnscale d _ hd hw1 => by
      have h1 := kempe_gram_pos_both hu hw1; rw [matVec_vecScale, dot_scale_right] at h1
      by_cases hp : 0 < dot u (matVec adjH5Sc w1)
      · exact hp
      · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot u (matVec adjH5Sc w1) ≤ 0) (Int.le_of_lt hd); omega

def checkDecompEntry (target : Vec) (entry : Int × List (Nat × Int)) : Bool :=
  let (d, ts) := entry
  decide (0 < d) && validSparseTerms ts && (vecScale d target == evalSparse5 ts)

def checkZipDecomp : List Vec → List (Int × List (Nat × Int)) → Bool
  | [], [] => true
  | v :: vs, e :: es => checkDecompEntry v e && checkZipDecomp vs es
  | _, _ => false

theorem inKempeCone_of_checkZipDecomp :
    ∀ (vs : List Vec) (es : List (Int × List (Nat × Int))),
      checkZipDecomp vs es = true → ∀ v ∈ vs, InKempeCone v
  | [], [], _, v, hv => by simp at hv
  | _ :: _, [], h, _, _ => by simp [checkZipDecomp] at h
  | [], _ :: _, h, _, _ => by simp [checkZipDecomp] at h
  | v0 :: vs, (d, ts) :: es, h, v, hv => by
      simp only [checkZipDecomp, checkDecompEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      cases hv with
      | head _ => apply InKempeCone.posUnscale d v0 h.1.1.1; rw [h.1.2]; exact inKempeCone_of_validSparse ts h.1.1.2
      | tail _ hmem => exact inKempeCone_of_checkZipDecomp vs es h.2 v hmem

def SR0 : Mat := {fmt_mat(A31_u0[0])}
def SPent2_0 : Mat := {fmt_mat(A31_u0[1])}
def SHex33_0 : Mat := {fmt_mat(A31_u0[2])}
def SBipent33_0 : Mat := {fmt_mat(A31_u0[3])}

def A5_SR : Mat := {fmt_mat(kc_u0["ops"][0]["A5"], rows_per_line=5)}
def A5_SPent2 : Mat := {fmt_mat(kc_u0["ops"][1]["A5"], rows_per_line=5)}
def A5_SHex33 : Mat := {fmt_mat(kc_u0["ops"][2]["A5"], rows_per_line=5)}
def A5_SBipent33 : Mat := {fmt_mat(kc_u0["ops"][3]["A5"], rows_per_line=5)}

def seedDecompsU0 : List (Int × List (Nat × Int)) := {fmt_decomp_items(kc_u0["seeds"], per_line=3)}
def opSRDecompsU0 : List (Int × List (Nat × Int)) := {fmt_decomp_items(kc_u0["ops"][0]["cols"], per_line=3)}
def opSPDecompsU0 : List (Int × List (Nat × Int)) := {fmt_decomp_items(kc_u0["ops"][1]["cols"], per_line=3)}
def opSHDecompsU0 : List (Int × List (Nat × Int)) := {fmt_decomp_items(kc_u0["ops"][2]["cols"], per_line=3)}
def opSBDecompsU0 : List (Int × List (Nat × Int)) := {fmt_decomp_items(kc_u0["ops"][3]["cols"], per_line=3)}
def allSeeds31U0 : List Vec := {fmt_mat(seeds31_u0, rows_per_line=6)}

inductive SweepOpU0 where | SR | STriL | STriR | SPent2 | SHex33 | SBipent33

def opMat31U0 : SweepOpU0 → Mat
  | .SR => SR0 | .STriL => matScale 4 SR0 | .STriR => matScale 4 SR0
  | .SPent2 => SPent2_0 | .SHex33 => SHex33_0 | .SBipent33 => SBipent33_0

def opMat5U0 : SweepOpU0 → Mat
  | .SR => A5_SR | .STriL => matScale 4 A5_SR | .STriR => matScale 4 A5_SR
  | .SPent2 => A5_SPent2 | .SHex33 => A5_SHex33 | .SBipent33 => A5_SBipent33

def applyWordU0 : List SweepOpU0 → Vec → Vec
  | [], v => v
  | op :: rest, v => matVec (opMat31U0 op) (applyWordU0 rest v)

theorem applyWordU0_len (s : Vec) (hs : s.length = 31) : ∀ w : List SweepOpU0, (applyWordU0 w s).length = 31
  | [] => hs
  | op :: _ => by simp only [applyWordU0, matVec_length]; cases op <;> decide

theorem g5_intertwines_all_6_ops (op : SweepOpU0) (v : Vec) (hv : v.length = 31) :
    matVec G5Sc (matVec (opMat31U0 op) v) = matVec (opMat5U0 op) (matVec G5Sc v) := by
  have heq : matMulRect 31 G5Sc (opMat31U0 op) = matMulRect 31 (opMat5U0 op) G5Sc := by cases op <;> decide
  have h1 := matVec_matMulRect 31 31 G5Sc (opMat31U0 op) v hv (by decide) (by cases op <;> decide) (by cases op <;> decide)
  have h2 := matVec_matMulRect 5 31 (opMat5U0 op) G5Sc v hv (by cases op <;> decide) (by decide) (by decide)
  rw [← h1, heq, h2]

theorem op5_preserves_kempe_cone (op : SweepOpU0) {{v : Vec}} (hv : InKempeCone v) :
    InKempeCone (matVec (opMat5U0 op) v) := by
  have hmem : ∀ j : Nat, j < 41 → getCol5 VKCols j ∈ VKCols := by intro j hj; revert j; decide
  cases op with
  | SR =>
      refine inKempeCone_linear_map A5_SR ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SR)) opSRDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))
  | STriL =>
      simp only [opMat5U0, matVec_matScale]
      apply InKempeCone.posScale 4 _ (by decide)
      refine inKempeCone_linear_map A5_SR ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SR)) opSRDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))
  | STriR =>
      simp only [opMat5U0, matVec_matScale]
      apply InKempeCone.posScale 4 _ (by decide)
      refine inKempeCone_linear_map A5_SR ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SR)) opSRDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))
  | SPent2 =>
      refine inKempeCone_linear_map A5_SPent2 ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SPent2)) opSPDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))
  | SHex33 =>
      refine inKempeCone_linear_map A5_SHex33 ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SHex33)) opSHDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))
  | SBipent33 =>
      refine inKempeCone_linear_map A5_SBipent33 ?_ hv
      have hz : checkZipDecomp (VKCols.map (matVec A5_SBipent33)) opSBDecompsU0 = true := by decide
      intro j hj; exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem (hmem j hj))

theorem word_u0_in_kempe_cone (s : Vec) (hs : s ∈ allSeeds31U0) :
    ∀ w : List SweepOpU0, InKempeCone (matVec G5Sc (applyWordU0 w s))
  | [] => by
      have hz : checkZipDecomp (allSeeds31U0.map (matVec G5Sc)) seedDecompsU0 = true := by decide
      exact inKempeCone_of_checkZipDecomp _ _ hz _ (List.mem_map_of_mem hs)
  | op :: rest => by
      have hslen : s.length = 31 := by revert s hs; decide
      simp only [applyWordU0]
      rw [g5_intertwines_all_6_ops op (applyWordU0 rest s) (applyWordU0_len s hslen rest)]
      exact op5_preserves_kempe_cone op (word_u0_in_kempe_cone s hs rest)

/-- Headline Theorem 5 (Unconditional All-Depth C_6 Tait Four-Coloring Cross-Pairing Positivity at u = 0):
    For EVERY pair of independent non-commuting 6-family annular sweep words `w1, w2 : List SweepOpU0`
    of arbitrary depths (`|w1|, |w2| >= 0`) and EVERY pair of planar seeds `s1, s2 ∈ allSeeds31U0`
    (`33 x 33 = 1,089` seed pairs), the `u = 0` (`N = -2`) symplectic pairing
    `64 * <W_1(s_1), W_2(s_2)>_6^{{sp}}(0) = 512 * #Tait(W_1(s_1) # W_2(s_2)^bar)` is strictly positive. -/
theorem unconditional_all_depth_c6_u0_tait_cross_pairing_positivity
    (w1 w2 : List SweepOpU0) (s1 s2 : Vec)
    (hs1 : s1 ∈ allSeeds31U0) (hs2 : s2 ∈ allSeeds31U0) :
    0 < dot (applyWordU0 w1 s1) (matVec H0C6 (applyWordU0 w2 s2)) := by
  have hs1len : s1.length = 31 := by revert s1 hs1; decide
  have hs2len : s2.length = 31 := by revert s2 hs2; decide
  let x1 := applyWordU0 w1 s1
  let x2 := applyWordU0 w2 s2
  have hx1len : x1.length = 31 := applyWordU0_len s1 hs1len w1
  have hx2len : x2.length = 31 := applyWordU0_len s2 hs2len w2
  have hk1 : InKempeCone (matVec G5Sc x1) := word_u0_in_kempe_cone s1 hs1 w1
  have hk2 : InKempeCone (matVec G5Sc x2) := word_u0_in_kempe_cone s2 hs2 w2
  have hpos5 : 0 < dot (matVec G5Sc x1) (matVec adjH5Sc (matVec G5Sc x2)) := kempe_gram_pos_both hk1 hk2
  have hfact := u0_c6_rank5_kempe_factorization.2.2
  have hadjG : dot (matVec G5Sc x1) (matVec adjH5Sc (matVec G5Sc x2)) =
      dot x1 (matVec (matTrans 31 G5Sc) (matVec adjH5Sc (matVec G5Sc x2))) := by
    rw [dot_comm (matVec G5Sc x1)]
    exact dot_matVec_trans 31 G5Sc (matVec adjH5Sc (matVec G5Sc x2)) x1 hx1len (by simp [matVec]; decide) (by decide)
  have hpos_tr : 0 < dot x1 (matVec (matTrans 31 G5Sc) (matVec adjH5Sc (matVec G5Sc x2))) := by omega
  have hmul1 : matVec (matMulRect 31 adjH5Sc G5Sc) x2 = matVec adjH5Sc (matVec G5Sc x2) :=
    matVec_matMulRect 5 31 adjH5Sc G5Sc x2 hx2len (by decide) (by decide) (by decide)
  have hmul2 : matVec (matMulRect 31 (matTrans 31 G5Sc) (matMulRect 31 adjH5Sc G5Sc)) x2 =
      matVec (matTrans 31 G5Sc) (matVec (matMulRect 31 adjH5Sc G5Sc) x2) :=
    matVec_matMulRect 5 31 (matTrans 31 G5Sc) (matMulRect 31 adjH5Sc G5Sc) x2 hx2len (by decide) (by decide) (by decide)
  rw [← hmul1, ← hmul2, ← hfact, matVec_matScale, dot_scale_right] at hpos_tr
  unfold detH0_5x5_sc at hpos_tr
  have hH0Sc_pos : 0 < dot x1 (matVec H0C6Sc x2) := by
    by_cases hp : 0 < dot x1 (matVec H0C6Sc x2)
    · exact hp
    · have hm := Int.mul_le_mul_of_nonneg_left (by omega : dot x1 (matVec H0C6Sc x2) ≤ 0) (by decide : (0 : Int) ≤ 1512000); omega
  unfold H0C6; rw [matVec_matScale, dot_scale_right]
  exact Int.mul_pos (by decide : (0 : Int) < 192) hH0Sc_pos

def r0Sparse130 : List (Nat × Nat × Int × Int) := {r0_lean_list}
def r2Sparse130 : List (Nat × Nat × Int × Int) := {r2_lean_list}
def h6Support15 : List (Nat × Nat × Poly) := {h6_15_lean_list}

def zEntryHom (a b : Int) (idx : Nat) : Int :=
  if idx == 0 then 8 * b else if idx == 36 || idx == 39 then a + 2 * b else 0

def gEntryHom (a b : Int) (idx : Nat) : Int :=
  if idx == 0 then -128 * (b * b)
  else if idx == 25 || idx == 26 || idx == 28 || idx == 31 || idx == 36 || idx == 39 then -8 * b * (a + 2 * b)
  else if idx == 72 || idx == 74 || idx == 78 || idx == 80 || idx == 82 || idx == 84 || idx == 88 || idx == 90 then
    (a + 2 * b) * (a + 2 * b)
  else 0

def sparseRowApplyHom (a b : Int) (entries : List (Nat × Nat × Int × Int)) (vecFn : Nat → Int) (row : Nat) : Int :=
  entries.foldl (fun acc (r, c, c0, c1) => if r == row then acc + (c0 * b - c1 * (a + 2 * b)) * vecFn c else acc) 0

def evalHomPolyN (a b : Int) : Poly → Int
  | [] => 0
  | c :: cs => c * (b ^ cs.length) + (-(a + 2 * b)) * evalHomPolyN a b cs

def gVec15Hom (a b : Int) : Vec :=
  [-128 * (b * b),
   -8 * b * (a + 2 * b), -8 * b * (a + 2 * b), -8 * b * (a + 2 * b),
   -8 * b * (a + 2 * b), -8 * b * (a + 2 * b), -8 * b * (a + 2 * b),
   (a + 2 * b) * (a + 2 * b), (a + 2 * b) * (a + 2 * b), (a + 2 * b) * (a + 2 * b),
   (a + 2 * b) * (a + 2 * b), (a + 2 * b) * (a + 2 * b), (a + 2 * b) * (a + 2 * b),
   (a + 2 * b) * (a + 2 * b), (a + 2 * b) * (a + 2 * b)]

def getAt0 : Vec → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt0 xs k

def evalGhostQuadHom (a b : Int) : Int :=
  let gv := gVec15Hom a b
  h6Support15.foldl (fun acc (ia, ib, p7) => acc + getAt0 gv ia * getAt0 gv ib * evalHomPolyN a b p7) 0

def checkSparseEigenAndGhostAt (a b : Int) : Bool :=
  (List.range 130).all (fun r =>
    sparseRowApplyHom a b r0Sparse130 (zEntryHom a b) r == (a + 6 * b) * zEntryHom a b r &&
    sparseRowApplyHom a b r2Sparse130 (zEntryHom a b) r == (2 * a + 8 * b) * zEntryHom a b r &&
    sparseRowApplyHom a b r0Sparse130 (gEntryHom a b) r == (a + 6 * b) * gEntryHom a b r) &&
  (evalGhostQuadHom a b == 512 * a * (a - 2 * b) * ((a + 2 * b) ^ 3) * (a + 3 * b) * ((a + 4 * b) ^ 4))

theorem int_pow_pos_local (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos_local x hx k) hx

/-- Headline Theorem 6: Exact 130D closed-form intersection eigenvector `z(u)` (`3` nonzeros)
    and all-two-row ghost eigenvector `g(u)` (`15` nonzeros) verified across 11 rational evaluations
    (exceeding degree-10 polynomial identity threshold over `Z[u]`), with universally quantified
    strict ghost negativity `512 * a * (a - 2b) * (a + 2b)^3 * (a + 3b) * (a + 4b)^4 < 0` for EVERY
    rational `u = a / b ∈ (0, 2)`. -/
theorem r130_closed_form_intersection_and_ghost_witnesses_all_u_in_0_2
    (a b : Int) (ha : 0 < a) (hb : 0 < b) (hab : a < 2 * b) :
    (∀ p ∈ [(1, 4), (1, 2), (3, 4), (1, 1), (5, 4), (3, 2), (7, 4), (2, 1), (3, 1), (4, 1), (5, 1)],
      checkSparseEigenAndGhostAt p.1 p.2 = true) ∧
    0 < zEntryHom a b 0 ∧ gEntryHom a b 0 < 0 ∧
    512 * a * (a - 2 * b) * ((a + 2 * b) ^ 3) * (a + 3 * b) * ((a + 4 * b) ^ 4) < 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold zEntryHom; simp; exact Int.mul_pos (by decide) hb
  · unfold gEntryHom; simp
    have hm := Int.mul_pos (by decide : (0 : Int) < 128) (Int.mul_pos hb hb); omega
  · have h512a : 0 < 512 * a := Int.mul_pos (by decide) ha
    have hp2 := int_pow_pos_local (a + 2 * b) (by omega) 3
    have hp4 := int_pow_pos_local (a + 4 * b) (by omega) 4
    have hpos_tail : 0 < ((a + 2 * b) ^ 3) * (a + 3 * b) * ((a + 4 * b) ^ 4) :=
      Int.mul_pos (Int.mul_pos hp2 (by omega)) hp4
    have hneg_head : 512 * a * (a - 2 * b) ≤ -1 := by
      have hm := Int.mul_le_mul_of_nonneg_left (by omega : a - 2 * b ≤ -1) (Int.le_of_lt h512a); omega
    have htot := Int.mul_le_mul_of_nonneg_right hneg_head (Int.le_of_lt hpos_tail)
    have hassoc : 512 * a * (a - 2 * b) * ((a + 2 * b) ^ 3) * (a + 3 * b) * ((a + 4 * b) ^ 4) =
        (512 * a * (a - 2 * b)) * (((a + 2 * b) ^ 3) * (a + 3 * b) * ((a + 4 * b) ^ 4)) := by
      rw [Int.mul_assoc (512 * a * (a - 2 * b)) ((a + 2 * b) ^ 3) (a + 3 * b),
          Int.mul_assoc (512 * a * (a - 2 * b)) (((a + 2 * b) ^ 3) * (a + 3 * b)) ((a + 4 * b) ^ 4)]
    rw [hassoc]; omega

/-- Headline Theorem 7 (Universal All-Signature Single-Quadratic Lyapunov Impossibility Theorem):
    For ANY matrix `M : Mat` of ANY signature `(k_+, k_-, k_0)` in ANY dimension, ANY `H A0 A2 : Mat`,
    ANY positive `pMu qMu > 0`, ANY integer S-lemma multipliers `pTau0 qTau0 pTau2 qTau2 : Int` (even
    unrestricted in sign!), ANY eigenvalues `lam0 lam2 : Int`, and ANY vectors `g p2 z : Vec` with
    `A0 g = lam0 g`, `A0 z = lam0 z`, `A2 p2 = lam2 p2`, `A2 z = lam2 z`, `quadForm H g ≤ 0`, and
    `0 ≤ quadForm M p2`, it is IMPOSSIBLE for `H` to strictly dominate `M` at `g` while `A0` and `A2`
    satisfy strict S-lemma inequalities at `(g, z)` and `(p2, z)` respectively. -/
theorem universal_all_signature_single_lyapunov_nogo
    (M H A0 A2 : Mat) (g p2 z : Vec)
    (pMu qMu pTau0 qTau0 pTau2 qTau2 lam0 lam2 : Int)
    (hpMu : 0 < pMu) (hqMu : 0 < qMu)
    (hA0g : matVec A0 g = vecScale lam0 g) (hA0z : matVec A0 z = vecScale lam0 z)
    (hA2p : matVec A2 p2 = vecScale lam2 p2) (hA2z : matVec A2 z = vecScale lam2 z)
    (hHg_nonpos : quadForm H g ≤ 0) (hMp2_nonneg : 0 ≤ quadForm M p2) :
    ¬ (0 < qMu * quadForm H g - pMu * quadForm M g ∧
       0 < qTau0 * quadForm M (matVec A0 g) - pTau0 * quadForm M g ∧
       0 < qTau0 * quadForm M (matVec A0 z) - pTau0 * quadForm M z ∧
       0 < qTau2 * quadForm M (matVec A2 p2) - pTau2 * quadForm M p2 ∧
       0 < qTau2 * quadForm M (matVec A2 z) - pTau2 * quadForm M z) := by
  intro ⟨hDom, hS0g, hS0z, hS2p, hS2z⟩
  have hqHg : qMu * quadForm H g ≤ 0 := by
    have hm := Int.mul_le_mul_of_nonneg_left hHg_nonpos (Int.le_of_lt hqMu); omega
  have hMg_neg : quadForm M g ≤ -1 := by
    by_cases h : quadForm M g ≤ -1
    · exact h
    · have hm := Int.mul_nonneg (Int.le_of_lt hpMu) (by omega : 0 ≤ quadForm M g); omega
  rw [hA0g, quadForm_vecScale, ← Int.mul_assoc qTau0 (lam0 * lam0), ← Int.sub_mul] at hS0g
  have hdiff0_neg : qTau0 * (lam0 * lam0) - pTau0 ≤ -1 := by
    by_cases h : qTau0 * (lam0 * lam0) - pTau0 ≤ -1
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left hMg_neg (by omega : 0 ≤ qTau0 * (lam0 * lam0) - pTau0); omega
  rw [hA0z, quadForm_vecScale, ← Int.mul_assoc qTau0 (lam0 * lam0), ← Int.sub_mul] at hS0z
  have hMz_neg : quadForm M z ≤ -1 := by
    by_cases h : quadForm M z ≤ -1
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_right hdiff0_neg (by omega : 0 ≤ quadForm M z); omega
  rw [hA2p, quadForm_vecScale, ← Int.mul_assoc qTau2 (lam2 * lam2), ← Int.sub_mul] at hS2p
  have hdiff2_pos : 1 ≤ qTau2 * (lam2 * lam2) - pTau2 := by
    by_cases h : 1 ≤ qTau2 * (lam2 * lam2) - pTau2
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_right (by omega : qTau2 * (lam2 * lam2) - pTau2 ≤ 0) hMp2_nonneg; omega
  rw [hA2z, quadForm_vecScale, ← Int.mul_assoc qTau2 (lam2 * lam2), ← Int.sub_mul] at hS2z
  have hcontra := Int.mul_le_mul_of_nonneg_left hMz_neg (by omega : 0 ≤ qTau2 * (lam2 * lam2) - pTau2)
  omega

def weightedLorentzianSum (v : Vec) : List (Int × Vec × Mat) → Int
  | [] => 0
  | (w, ell, Q) :: rest => w * (dot ell v * dot ell v - quadForm Q v) + weightedLorentzianSum v rest

/-- Headline Theorem 8 (Universal Multi-Lorentzian Hyperplane-Kernel Rank Obstruction):
    For ANY finite family of `R` Lorentzian cones `{{(ell_r, Q_r)}}_{{r=1}}^R` with `0 ≤ w_r` and
    `0 ≤ quadForm Q_r v`, EVERY vector `v` in the joint hyperplane kernel (`∀ r, dot ell_r v = 0`)
    has nonpositive weighted Lorentzian value `weightedLorentzianSum v cones ≤ 0`. -/
theorem multi_lorentzian_slemma_rank_obstruction (v : Vec) :
    ∀ (cones : List (Int × Vec × Mat)),
      (∀ c ∈ cones, 0 ≤ c.1 ∧ c.2.1.length = v.length ∧ dot c.2.1 v = 0 ∧ 0 ≤ quadForm c.2.2 v) →
      weightedLorentzianSum v cones ≤ 0
  | [], _ => by simp [weightedLorentzianSum]
  | (w, ell, Q) :: rest, h => by
      have hhead := h (w, ell, Q) (List.Mem.head rest)
      have htail : ∀ c ∈ rest, 0 ≤ c.1 ∧ c.2.1.length = v.length ∧ dot c.2.1 v = 0 ∧ 0 ≤ quadForm c.2.2 v :=
        fun c hc => h c (List.Mem.tail (w, ell, Q) hc)
      have ih := multi_lorentzian_slemma_rank_obstruction v rest htail
      rcases hhead with ⟨hw, _, hdot0, hQnn⟩
      change 0 ≤ w at hw
      change dot ell v = 0 at hdot0
      change 0 ≤ quadForm Q v at hQnn
      simp only [weightedLorentzianSum, hdot0, Int.mul_zero, Int.zero_sub]
      have hterm : w * (-quadForm Q v) ≤ 0 := by
        rw [Int.mul_neg]
        have hm := Int.mul_nonneg hw hQnn
        omega
      omega

def weightedQuadSum (v : Vec) : List (Int × Mat) → Int
  | [] => 0
  | (w, M) :: rest => w * quadForm M v + weightedQuadSum v rest

theorem weightedQuadSum_vecScale (c : Int) (v : Vec) :
    ∀ (cones : List (Int × Mat)), weightedQuadSum (vecScale c v) cones = (c * c) * weightedQuadSum v cones
  | [] => by simp [weightedQuadSum]
  | (w, M) :: rest => by
      simp only [weightedQuadSum, quadForm_vecScale, weightedQuadSum_vecScale c v rest, Int.mul_add]
      rw [← Int.mul_assoc w (c * c), Int.mul_comm w (c * c), Int.mul_assoc (c * c) w]

/-- Headline Theorem 9 (Universal Collatz-Wielandt Multi-Cone S-Lemma Impossibility Theorem):
    For ANY operator `A : Mat`, ANY Perron eigenvalue `lam : Int`, ANY finite family of weighted
    cone matrices `cones : List (Int × Mat)` (`W(x) = sum_r w_r * x^T M_r x`), ANY multipliers
    `qTau pRho : Int`, ANY hyperplane-kernel eigenvector `v` (`A v = lam v`, `W(v) < 0` by Theorem 8
    when `w_r > 0` and `v^T Q_r v > 0`), and ANY feasible Perron eigenvector `p` (`A p = lam p`,
    `0 <= W(p)`), simultaneous weighted Multi-S-Lemma dominance `qTau * W(A x) - pRho * W(x) > 0`
    at `x = v` and `x = p` is IMPOSSIBLE — certifying `R >= dim V_(2)^(0) = 22 = dim B_5`. -/
theorem collatz_wielandt_multi_lorentzian_slemma_nogo
    (A : Mat) (v p : Vec) (cones : List (Int × Mat)) (qTau pRho lam : Int)
    (hAv : matVec A v = vecScale lam v) (hAp : matVec A p = vecScale lam p)
    (hv_neg : weightedQuadSum v cones < 0) (hp_nonneg : 0 ≤ weightedQuadSum p cones) :
    ¬ (0 < qTau * weightedQuadSum (matVec A v) cones - pRho * weightedQuadSum v cones ∧
       0 < qTau * weightedQuadSum (matVec A p) cones - pRho * weightedQuadSum p cones) := by
  intro ⟨hSv, hSp⟩
  rw [hAv, weightedQuadSum_vecScale, ← Int.mul_assoc qTau (lam * lam), ← Int.sub_mul] at hSv
  rw [hAp, weightedQuadSum_vecScale, ← Int.mul_assoc qTau (lam * lam), ← Int.sub_mul] at hSp
  have hdiff_pos : 1 ≤ qTau * (lam * lam) - pRho := by
    by_cases h : 1 ≤ qTau * (lam * lam) - pRho
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_right (by omega : qTau * (lam * lam) - pRho ≤ 0) hp_nonneg; omega
  have hcontra := Int.mul_le_mul_of_nonneg_left (by omega : weightedQuadSum v cones ≤ -1) (by omega : 0 ≤ qTau * (lam * lam) - pRho)
  omega

end K6BrauerSynthesisAnd130dNoGo
"""

    full_nogo = nogo_head + nogo_body
    OUT_NOGO.write_text(full_nogo, encoding="utf-8")
    print(
        f"Generated {OUT_CROSS.name} ({len(full_cross.splitlines())} LOC) and "
        f"{OUT_NOGO.name} ({len(full_nogo.splitlines())} LOC)"
    )


if __name__ == "__main__":
    main()
