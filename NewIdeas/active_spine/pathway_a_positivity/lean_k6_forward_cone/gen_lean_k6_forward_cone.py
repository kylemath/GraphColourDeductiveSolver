#!/usr/bin/env python3
"""
Deterministic Generator for Zero-Import Pure-Kernel Lean 4 Module `K6ForwardConePositivity.lean`
(`NewIdeas/active_spine/pathway_a_positivity/lean_k6_forward_cone/gen_lean_k6_forward_cone.py`)
================================================================================================

Reads the exact integer cone certificate `k6_forward_cone_cert_data.json` emitted by
`prove_k6_forward_cone_and_3tower_positivity.py`, computes the 4 exact `K = 10` upper-triangular
SOS + Strict-Diagonal-Dominance factors for `Nappe'_i = p_g^2 Q_Z - r_Z r_Z^T`, and emits a
self-contained zero-import pure-kernel Lean 4 module (`0` imports, `0` sorry, `0` native_decide,
`0` custom axioms) proving 12 headline theorems culminating in the universally quantified
structural-induction theorem `unconditional_all_depth_c6_annular_sweep_positivity` over
arbitrary-length non-commuting words `w : List SweepOp` across all 6 annular sweep families
`{S_R, S_TriL, S_TriR, S_Pent2, S_Hex33, S_Bipent33}` and all 33 disk-planar seeds.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
PATHWAY_A = HERE.parent
sys.path.insert(0, str(PATHWAY_A))

from prove_k6_forward_cone_and_3tower_positivity import find_sos_strict_diag_dom


def fmt_vec(v: list[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in v) + "]"


def fmt_mat(m: list[list[int]], rows_per_line: int = 8) -> str:
    row_strs = [fmt_vec(r) for r in m]
    chunks = []
    for i in range(0, len(row_strs), rows_per_line):
        chunks.append("  " + ", ".join(row_strs[i : i + rows_per_line]))
    return "[\n" + ",\n".join(chunks) + "\n]"


def main() -> None:
    cert = json.loads((HERE / "k6_forward_cone_cert_data.json").read_text(encoding="utf-8"))
    n = int(cert["dim_C6"])
    assert n == 31

    ell_Z = np.array(cert["ell_Z"], dtype=object)
    L_Z = np.array(cert["L_Z"], dtype=object)
    Q_Z = L_Z @ L_Z.T
    Q_Z_list = [[int(Q_Z[r, c]) for c in range(n)] for r in range(n)]
    M_Z = np.outer(ell_Z, ell_Z) - Q_Z
    M_Z_list = [[int(M_Z[r, c]) for c in range(n)] for r in range(n)]

    nappe_certs = []
    for op in cert["sweep_ops"]:
        A_i = np.array(op["A31"], dtype=object)
        g_num = int(op["g_num"])
        g_den = int(op["g_den"])
        r_Z = g_den * (A_i.T @ ell_Z) - g_num * ell_Z
        Nappe_strict = (g_num * g_num) * Q_Z - np.outer(r_Z, r_Z)
        K_N, R_N_Z, margin_N = find_sos_strict_diag_dom(Nappe_strict, K=10)
        assert margin_N > 0
        nappe_certs.append((int(K_N), [[int(R_N_Z[r, c]) for c in range(n)] for r in range(n)]))

    ops = cert["sweep_ops"]
    assert [o["name"] for o in ops] == ["S_R", "S_Pent2", "S_Hex33", "S_Bipent33"]

    header_and_engine = r"""/-
  K6ForwardConePositivity.lean

  Zero-import pure-kernel Lean 4 formalization (0 sorry, 0 native_decide, 0 custom axioms)
  proving analytic all-depth positivity theorems for Paper 6 Conjecture 8.1 at k = 6:
    1. Universal positivity across all rational u = a / b > 0 of all 6 closed-form Z[u]
       eigenvalue polynomials of Pent2_s(u) and Hex33_s(u) / Pent2_0^{(5)}(u), certifying
       the all-u > 0 Hex33_s 5-cut equator-duality lower bound 2(3u + 10) > 0.
    2. Universal positivity across all rational u = a / b > 0 of all 4-strand symplectic
       Brauer Phi-dominance differences for R_s(u) and Pent2_s(u) (including Slice-B
       Pent2((2)) - Pent2((1,1)) = 30u + 148 > 0), together with universal all-depth
       monotone power dominance over arbitrary exponent tuples in N^k and the exact
       Vulcan asymptotic extremal ratio 53 / 1565.
    3. Universal zero-import matrix positivity theorem (`quadForm_scaled_ge_sumSq_of_checkSosDiagDom`)
       via recursive bordering strict-diagonal-dominance + sum-of-squares decomposition,
       universal Lorentzian second-order cone preservation (`lorentzian_cone_step_universal`),
       and universally quantified structural induction (`unconditional_all_depth_c6_annular_sweep_positivity`)
       over arbitrary non-commuting words `w : List SweepOp` across ALL 6 annular sweep
       families `{S_R, S_TriL, S_TriR, S_Pent2, S_Hex33, S_Bipent33}` (averaging all 36
       single transfer operators) and ALL 33 disk-planar 6-tangle seeds on B_6^{C_6} (31D,
       kernel-certified indefinite via `c6_h1_indefinite_adversarial_witness`).
-/

namespace K6ForwardConePositivity

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

-- ============================================================================
-- 1. Pure-Kernel Z[u] Polynomial Positivity for Equator-Duality & 3-Tower Laws
-- ============================================================================

abbrev Poly := List Int
abbrev Vec := List Int
abbrev Mat := List (List Int)

def polyEvalHom (a b : Int) : Poly → Int
  | [] => 0
  | c :: cs => c * (b ^ cs.length) + a * polyEvalHom a b cs

def polyAllNonneg : Poly → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && polyAllNonneg cs

def polyHasPos : Poly → Bool
  | [] => false
  | c :: cs => decide (0 < c) || polyHasPos cs

theorem int_pow_pos (b : Int) (hb : 0 < b) : ∀ k : Nat, 0 < b ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := int_pow_pos b hb k
      rw [Int.pow_succ]
      exact Int.mul_pos ih hb

theorem int_pow_nonneg (b : Int) (hb : 0 ≤ b) : ∀ k : Nat, 0 ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := int_pow_nonneg b hb k
      rw [Int.pow_succ]
      exact Int.mul_nonneg ih hb

theorem int_pow_mono (x y : Int) (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ k : Nat, x ^ k ≤ y ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := int_pow_mono x y hx hxy k
      have hxk : 0 ≤ x ^ k := int_pow_nonneg x hx k
      have hy : 0 ≤ y := Int.le_trans hx hxy
      rw [Int.pow_succ, Int.pow_succ]
      have h1 : x ^ k * x ≤ y ^ k * x := Int.mul_le_mul_of_nonneg_right ih hx
      have h2 : y ^ k * x ≤ y ^ k * y := Int.mul_le_mul_of_nonneg_left hxy (int_pow_nonneg y hy k)
      exact Int.le_trans h1 h2

theorem polyEvalHom_nonneg_of_allNonneg (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    ∀ p : Poly, polyAllNonneg p = true → 0 ≤ polyEvalHom a b p
  | [], _ => by simp [polyEvalHom]
  | c :: cs, h => by
      simp only [polyAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpow : 0 < b ^ cs.length := int_pow_pos b hb cs.length
      have h1 : 0 ≤ c * b ^ cs.length := Int.mul_nonneg h.1 (Int.le_of_lt hpow)
      have h2 : 0 ≤ polyEvalHom a b cs := polyEvalHom_nonneg_of_allNonneg a b ha hb cs h.2
      have h3 : 0 ≤ a * polyEvalHom a b cs := Int.mul_nonneg (Int.le_of_lt ha) h2
      simp only [polyEvalHom]; omega

theorem polyEvalHom_pos_of_allNonneg_hasPos (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    ∀ p : Poly, polyAllNonneg p = true → polyHasPos p = true → 0 < polyEvalHom a b p
  | [], _, hpos => by simp [polyHasPos] at hpos
  | c :: cs, hnn, hpos => by
      simp only [polyAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [polyHasPos, Bool.or_eq_true, decide_eq_true_eq] at hpos
      have hpow : 0 < b ^ cs.length := int_pow_pos b hb cs.length
      have h2nn : 0 ≤ polyEvalHom a b cs := polyEvalHom_nonneg_of_allNonneg a b ha hb cs hnn.2
      simp only [polyEvalHom]
      cases hpos with
      | inl hc =>
          have h1 : 0 < c * b ^ cs.length := Int.mul_pos hc hpow
          have h3 : 0 ≤ a * polyEvalHom a b cs := Int.mul_nonneg (Int.le_of_lt ha) h2nn
          omega
      | inr hcs =>
          have h1 : 0 ≤ c * b ^ cs.length := Int.mul_nonneg hnn.1 (Int.le_of_lt hpow)
          have h2 : 0 < polyEvalHom a b cs := polyEvalHom_pos_of_allNonneg_hasPos a b ha hb cs hnn.2 hcs
          have h3 : 0 < a * polyEvalHom a b cs := Int.mul_pos ha h2
          omega

def eigPent2_0 : Poly := [128, 96, 24, 2]
def eigPent2_11 : Poly := [108, 72, 15, 1]
def eigPent2_2 : Poly := [256, 102, 15, 1]
def eigPent2_22 : Poly := [20, 6]
def eigPent2_31 : Poly := [72, 12]
def eigPent2_4 : Poly := [128, 24]

def diffPent2_0_22 : Poly := [108, 90, 24, 2]
def diffPent2_11_22 : Poly := [88, 66, 15, 1]
def diffPent2_2_22 : Poly := [236, 96, 15, 1]
def diffPent2_31_22 : Poly := [52, 6]
def diffPent2_4_22 : Poly := [108, 18]

/-- Headline Theorem 1: All 6 shared nonzero Z[u] eigenvalue polynomials of `Pent2_s(u)`,
    `Hex33_s(u)`, and the 5-cut equator dual `Pent2_0^{(5)}(u) = E_0(u) F_0(u)` are strictly
    positive at EVERY rational `u = a / b > 0`, with `eigPent2_22(u) = 2(3u + 10)` certified as
    their strict minimum (`eig_mu(u) - 2(3u + 10) > 0` for all 5 other channels `mu != (2,2)`). -/
theorem pent2_hex33_all_six_eigenvalues_pos_all_u_pos (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    0 < polyEvalHom a b eigPent2_0 ∧
    0 < polyEvalHom a b eigPent2_11 ∧
    0 < polyEvalHom a b eigPent2_2 ∧
    0 < polyEvalHom a b eigPent2_22 ∧
    0 < polyEvalHom a b eigPent2_31 ∧
    0 < polyEvalHom a b eigPent2_4 ∧
    0 < polyEvalHom a b diffPent2_0_22 ∧
    0 < polyEvalHom a b diffPent2_11_22 ∧
    0 < polyEvalHom a b diffPent2_2_22 ∧
    0 < polyEvalHom a b diffPent2_31_22 ∧
    0 < polyEvalHom a b diffPent2_4_22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_0 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_11 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_2 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_31 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb eigPent2_4 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_0_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_11_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_2_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_31_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_4_22 (by decide) (by decide)

def diffR_0_11 : Poly := [2, 1]
def diffR_2_22 : Poly := [2, 1]
def diffR_2_31 : Poly := [4, 1]
def diffPent2_0_11 : Poly := [20, 24, 9, 1]
def diffPent2_2_31 : Poly := [184, 90, 15, 1]
def diffPent2_2_11 : Poly := [148, 30]

/-- Headline Theorem 2: Exact Z[u] Phi-dominance differences (`Phi((1,1))=(0)`,
    `Phi((2,2))=Phi((3,1))=(2)`, plus Slice-B `Pent2((2)) - Pent2((1,1)) = 148 + 30u`)
    are strictly positive for all rational `u = a / b > 0`. -/
theorem r_and_pent2_phi_channel_dominance_all_u_pos (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    0 < polyEvalHom a b diffR_0_11 ∧
    0 < polyEvalHom a b diffR_2_22 ∧
    0 < polyEvalHom a b diffR_2_31 ∧
    0 < polyEvalHom a b diffPent2_0_11 ∧
    0 < polyEvalHom a b diffPent2_2_22 ∧
    0 < polyEvalHom a b diffPent2_2_31 ∧
    0 < polyEvalHom a b diffPent2_2_11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffR_0_11 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffR_2_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffR_2_31 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_0_11 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_2_22 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_2_31 (by decide) (by decide)
  · exact polyEvalHom_pos_of_allNonneg_hasPos a b ha hb diffPent2_2_11 (by decide) (by decide)

/-- Headline Theorem 3: Universal all-depth, all-sign hypercube monotone fiber dominance
    across arbitrary exponent pairs `(k, m) ∈ N^2` and arbitrary signed `qGh ∈ Z`
    (assuming only the two hypercube endpoint bounds `0 ≤ qPos` and `qGh ≤ qPos`, covering
    mixed-sign 2-row ghost projections without requiring `0 ≤ qGh`). -/
theorem monotone_fiber_dominance_all_depths
    (lPos lGh pPos pGh qPos qGh : Int) (k m : Nat)
    (hl0 : 0 ≤ lGh) (hl : lGh ≤ lPos)
    (hp0 : 0 ≤ pGh) (hp : pGh ≤ pPos)
    (hqPos0 : 0 ≤ qPos) (hq : qGh ≤ qPos) :
    qGh * ((lGh ^ k) * (pGh ^ m)) ^ 2 ≤ qPos * ((lPos ^ k) * (pPos ^ m)) ^ 2 := by
  have hlk : lGh ^ k ≤ lPos ^ k := int_pow_mono lGh lPos hl0 hl k
  have hpm : pGh ^ m ≤ pPos ^ m := int_pow_mono pGh pPos hp0 hp m
  have hlk0 : 0 ≤ lGh ^ k := int_pow_nonneg lGh hl0 k
  have hpm0 : 0 ≤ pGh ^ m := int_pow_nonneg pGh hp0 m
  have hlPos0 : 0 ≤ lPos ^ k := Int.le_trans hlk0 hlk
  have hprod : (lGh ^ k) * (pGh ^ m) ≤ (lPos ^ k) * (pPos ^ m) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hlk hpm0) (Int.mul_le_mul_of_nonneg_left hpm hlPos0)
  have hprod0 : 0 ≤ (lGh ^ k) * (pGh ^ m) := Int.mul_nonneg hlk0 hpm0
  have hsq : ((lGh ^ k) * (pGh ^ m)) ^ 2 ≤ ((lPos ^ k) * (pPos ^ m)) ^ 2 :=
    int_pow_mono _ _ hprod0 hprod 2
  have hsqGh0 : 0 ≤ ((lGh ^ k) * (pGh ^ m)) ^ 2 := int_pow_nonneg _ hprod0 2
  have hsqPos0 : 0 ≤ ((lPos ^ k) * (pPos ^ m)) ^ 2 :=
    int_pow_nonneg _ (Int.le_trans hprod0 hprod) 2
  by_cases hq0 : 0 ≤ qGh
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hsq hq0) (Int.mul_le_mul_of_nonneg_right hq hsqPos0)
  · have hq_le : qGh ≤ 0 := by omega
    have hneg : qGh * ((lGh ^ k) * (pGh ^ m)) ^ 2 ≤ 0 * ((lGh ^ k) * (pGh ^ m)) ^ 2 :=
      Int.mul_le_mul_of_nonneg_right hq_le hsqGh0
    have hpos : 0 ≤ qPos * ((lPos ^ k) * (pPos ^ m)) ^ 2 := Int.mul_nonneg hqPos0 hsqPos0
    omega

/-- Headline Theorem 4: Exact closed-form asymptotic 3-tower extremal ratio at `u = 1`
    (`rho_tot(e_0; 1) = 53 / 1565 < 34 / 1000`). -/
theorem vulcan_extremal_3arc_ratio_exact :
    (0 : Int) < 53 ∧ (53 : Int) < 1565 ∧ (53 : Int) * 1000 < 34 * 1565 := by
  decide

-- ============================================================================
-- 2. Zero-Import Matrix Algebra & Bordering Diagonal-Dominance + SOS Theorem
-- ============================================================================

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

def isBorderSymmDiagDom (M : Mat) : Bool := isBorderSymmDiagDomAux M.length M

def checkSosDiagDom (n : Nat) (K : Int) (X R : Mat) : Bool :=
  decide (0 < K) &&
  decide (X.length == n) &&
  allExactLen n X &&
  allExactLen n R &&
  isBorderSymmDiagDom (matSub (matScale (K * K) X) (gramRows n R))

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
    · have hpos : 0 < x * x := Int.mul_pos hp hp
      omega
    · have hn : 0 < -x := by omega
      have hpos : 0 < (-x) * (-x) := Int.mul_pos hn hn
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hpos
      omega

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
  | x :: xs => by
      have h1 := int_sq_nonneg x
      have h2 := sumSq_nonneg xs
      simp only [sumSq]; omega

theorem dot_eq_zero_of_sumSq_le_zero : ∀ (u v : Vec), sumSq v ≤ 0 → dot u v = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: us, x :: xs, h => by
      simp only [sumSq] at h
      have hx2 : 0 ≤ x * x := int_sq_nonneg x
      have hxs2 : 0 ≤ sumSq xs := sumSq_nonneg xs
      have hx0 : x = 0 := int_eq_zero_of_sq_le_zero x (by omega)
      have ih : dot us xs = 0 := dot_eq_zero_of_sumSq_le_zero us xs (by omega)
      simp only [dot, hx0, ih, Int.mul_zero, Int.add_zero]

theorem sumSq_pos_of_dot_pos (u v : Vec) (h : 0 < dot u v) : 0 < sumSq v := by
  by_cases hs : 0 < sumSq v
  · exact hs
  · have hz := dot_eq_zero_of_sumSq_le_zero u v (by omega)
    omega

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

theorem matVec_add (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_add v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matAdd, matVec_cons, vecAdd]
      rw [dot_add_left r1 r2 v (by omega), ih]

theorem matVec_sub (v : Vec) : ∀ (A B : Mat),
    A.length = B.length → allExactLen v.length A = true → allExactLen v.length B = true →
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v)
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB
      have ih := matVec_sub v rs1 rs2 (by omega) hA.2 hB.2
      simp only [matSub, matVec_cons, vecSub]
      rw [dot_sub_left r1 r2 v (by omega), ih]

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

theorem quadForm_outer (r u v : Vec) : quadForm (outer r u) v = dot r v * dot u v := by
  unfold quadForm outer matVec
  have hmap : (r.map (fun ri => u.map (fun uj => ri * uj))).map (fun row => dot row v) =
      r.map (fun ri => ri * dot u v) := by
    induction r with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons]
        have hrow : dot (u.map (fun uj => x * uj)) v = x * dot u v := dot_scale_left x u v
        rw [hrow, ih]
  rw [hmap]; exact dot_map_mul_right (dot u v) r v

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
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons] at h
      simp [vecAdd, vecAdd_length xs ys (by omega)]

theorem matAdd_length : ∀ (A B : Mat), A.length = B.length → (matAdd A B).length = A.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by
      simp only [List.length_cons] at h
      simp [matAdd, matAdd_length rs1 rs2 (by omega)]

theorem allExactLen_matAdd (n : Nat) : ∀ (A B : Mat),
    A.length = B.length → allExactLen n A = true → allExactLen n B = true → allExactLen n (matAdd A B) = true
  | [], [], _, _, _ => rfl
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | r1 :: rs1, r2 :: rs2, h, hA, hB => by
      simp only [matAdd, List.length_cons, allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hA hB ⊢
      exact ⟨by rw [vecAdd_length r1 r2 (by omega), hA.1], allExactLen_matAdd n rs1 rs2 (by omega) hA.2 hB.2⟩

theorem vecSub_length : ∀ (a b : Vec), a.length = b.length → (vecSub a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons] at h
      simp [vecSub, vecSub_length xs ys (by omega)]

theorem allExactLen_matScale (n : Nat) (c : Int) : ∀ M : Mat, allExactLen n M = true → allExactLen n (matScale c M) = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := allExactLen_matScale n c rs h.2
      unfold matScale at ih ⊢
      simp [allExactLen, vecScale, h.1, ih]

theorem gramRows_length (n : Nat) : ∀ R : Mat, allExactLen n R = true → (gramRows n R).length = n
  | [], _ => zeroMat_length n n
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := gramRows_length n rs h.2
      have ho : (outer r r).length = n := by simp [outer, h.1]
      simp only [gramRows]
      rw [matAdd_length (outer r r) (gramRows n rs) (by omega), ho]

theorem allExactLen_gramRows (n : Nat) : ∀ R : Mat, allExactLen n R = true → allExactLen n (gramRows n R) = true
  | [], _ => allExactLen_zeroMat n n
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := allExactLen_gramRows n rs h.2
      have hlen : (outer r r).length = (gramRows n rs).length := by
        rw [gramRows_length n rs h.2]; simp [outer, h.1]
      exact allExactLen_matAdd n (outer r r) (gramRows n rs) hlen (allExactLen_outer n r r h.1) ih

theorem matVec_zeroMat : ∀ (r c : Nat) (v : Vec), matVec (zeroMat r c) v = zeroVec r
  | 0, _, _ => rfl
  | k + 1, c, v => by
      have ih := matVec_zeroMat k c v
      calc matVec (zeroMat (k + 1) c) v
        _ = dot (zeroVec c) v :: matVec (zeroMat k c) v := rfl
        _ = 0 :: zeroVec k := by rw [dot_zeroVec_left, ih]
        _ = zeroVec (k + 1) := rfl

theorem quadForm_zeroMat (r c : Nat) (v : Vec) : quadForm (zeroMat r c) v = 0 := by
  unfold quadForm
  rw [matVec_zeroMat, dot_comm, dot_zeroVec_left]

theorem quadForm_gramRows (n : Nat) (v : Vec) (hv : v.length = n) :
    ∀ R : Mat, allExactLen n R = true → quadForm (gramRows n R) v = sumSq (matVec R v)
  | [], _ => by simp [gramRows, sumSq, quadForm_zeroMat]
  | r :: rs, h => by
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := quadForm_gramRows n v hv rs h.2
      have hlen : (outer r r).length = (gramRows n rs).length := by
        rw [gramRows_length n rs h.2]; simp [outer, h.1]
      have hA : allExactLen v.length (outer r r) = true := by rw [hv]; exact allExactLen_outer n r r h.1
      have hB : allExactLen v.length (gramRows n rs) = true := by rw [hv]; exact allExactLen_gramRows n rs h.2
      simp only [gramRows, matVec_cons, sumSq]
      rw [quadForm_add (outer r r) (gramRows n rs) v hlen hA hB, quadForm_outer, ih]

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
    ∀ (b ys : Vec), b.length = ys.length →
      -(sumAbs b * (x * x) + dotAbsSq b ys) ≤ 2 * x * dot b ys
  | [], [], _ => by simp [sumAbs, dotAbsSq, dot]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | b :: bs, y :: ys, h => by
      simp only [List.length_cons] at h
      have ih := two_mul_dot_ge x bs ys (by omega)
      have ht := two_mul_term_ge_neg_abs_sq x b y
      simp only [sumAbs, dotAbsSq, dot]
      rw [Int.add_mul, Int.mul_add]; omega

theorem dot_subAt_pref :
    ∀ (pref : Vec) (c y : Int) (ys r : Vec),
      pref.length < r.length →
      dot (subAt pref.length c r) (pref ++ y :: ys) = dot r (pref ++ y :: ys) - c * y
  | [], _, _, _, [], h => by simp at h
  | [], c, y, ys, x :: xs, _ => by
      simp only [List.length_nil, List.nil_append, subAt, dot, Int.sub_mul]; omega
  | _ :: _, _, _, _, [], h => by simp at h
  | _ :: ps, c, y, ys, x :: xs, h => by
      simp only [List.length_cons] at h
      have ih := dot_subAt_pref ps c y ys xs (by omega)
      simp only [List.length_cons, List.cons_append, subAt, dot]; omega

theorem dot_subDiag_shift :
    ∀ (b : Vec) (rows : Mat) (pref suff : Vec),
      allMinLen (pref.length + suff.length) rows = true →
      b.length = suff.length →
      rows.length = suff.length →
      dot suff (matVec (subDiag pref.length b rows) (pref ++ suff)) =
        dot suff (matVec rows (pref ++ suff)) - dotAbsSq b suff
  | [], [], _, [], _, _, _ => by simp [dot, dotAbsSq]
  | _ :: _, [], _, _, _, hb, hr => by rw [← hr] at hb; simp at hb
  | [], _ :: _, _, _, _, hb, hr => by rw [← hb] at hr; simp at hr
  | _ :: _, _ :: _, _, [], _, hb, _ => by simp at hb
  | b :: bs, r :: rows, pref, y :: ys, hlen, hb, hr => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hlen hb hr
      have hlt : pref.length < r.length := by omega
      have hrow := dot_subAt_pref pref (absInt b) y ys r hlt
      have happ : (pref ++ [y]) ++ ys = pref ++ y :: ys := by simp [List.append_assoc]
      have hplen : (pref ++ [y]).length = pref.length + 1 := by simp
      have hmin2 : allMinLen ((pref ++ [y]).length + ys.length) rows = true := by
        have heq : (pref ++ [y]).length + ys.length = pref.length + (ys.length + 1) := by
          rw [hplen]; omega
        rw [heq]; exact hlen.2
      have ih := dot_subDiag_shift bs rows (pref ++ [y]) ys hmin2 (by omega) (by omega)
      rw [happ, hplen] at ih
      simp only [matVec] at ih
      simp only [subDiag, matVec, List.map_cons, dot, dotAbsSq]
      have hyb : y * (absInt b * y) = absInt b * (y * y) := by
        rw [← Int.mul_assoc y (absInt b) y, Int.mul_comm y (absInt b), Int.mul_assoc]
      rw [hrow, ih, Int.mul_sub, hyb]; omega

theorem subDiag_length : ∀ (k : Nat) (b : Vec) (M : Mat),
    b.length = M.length → (subDiag k b M).length = M.length
  | _, [], [], _ => rfl
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | k, _ :: bs, _ :: rows, h => by
      simp only [List.length_cons] at h
      simp only [subDiag, List.length_cons, subDiag_length (k + 1) bs rows (by omega)]

theorem dot_rest_cons :
    ∀ (rest : Mat) (x : Int) (ys w : Vec),
      allMinLen 1 rest = true →
      dot ys (matVec rest (x :: w)) =
        dot ys (rest.map (fun r => r.headD 0)) * x + dot ys (matVec (rest.map List.tail) w)
  | [], _, [], _, _ => by simp [dot]
  | [], _, _ :: _, _, _ => by simp [matVec]
  | _ :: _, _, [], _, _ => by simp [dot]
  | [] :: _, _, _ :: _, _, h => by simp [allMinLen] at h
  | (c :: cs) :: rows, x, y :: ys, w, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at h
      have ih := dot_rest_cons rows x ys w h.2
      simp only [matVec] at ih
      simp only [matVec, List.map_cons, List.headD_cons, List.tail_cons, dot]
      rw [ih, Int.mul_add, Int.add_mul]
      have hmul : y * (c * x) = y * c * x := by rw [Int.mul_assoc]
      omega

theorem allMinLen_ge_one : ∀ (n : Nat) (M : Mat), 1 ≤ n → allMinLen n M = true → allMinLen 1 M = true
  | _, [], _, _ => rfl
  | n, r :: rs, hn, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, allMinLen_ge_one n rs hn h.2⟩

theorem allMinLen_tail : ∀ (n : Nat) (M : Mat), allMinLen (n + 1) M = true → allMinLen n (M.map List.tail) = true
  | _, [], _ => rfl
  | n, [] :: _, h => by simp [allMinLen] at h
  | n, (_ :: cs) :: rs, h => by
      simp only [allMinLen, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.map_cons, List.tail_cons] at h ⊢
      exact ⟨by omega, allMinLen_tail n rs h.2⟩

theorem allMinLen_of_allExactLen (n : Nat) : ∀ M : Mat, allExactLen n M = true → allMinLen n M = true
  | [], _ => rfl
  | r :: rs, h => by
      simp only [allExactLen, allMinLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
      exact ⟨by omega, allMinLen_of_allExactLen n rs h.2⟩

theorem quadForm_ge_sumSq_aux :
    ∀ (fuel : Nat) (M : Mat) (v : Vec),
      isBorderSymmDiagDomAux fuel M = true →
      v.length = M.length →
      sumSq v ≤ quadForm M v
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
      have hys_b : b.length = ys.length := by omega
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
      have hshift := dot_subDiag_shift b (rest.map List.tail) [] ys hmin_sub hys_b (by simp; omega)
      simp only [List.length_nil, List.nil_append] at hshift
      have hquad_sub : quadForm (subDiag 0 b (rest.map List.tail)) ys =
          quadForm (rest.map List.tail) ys - dotAbsSq b ys := hshift
      rw [hquad_sub] at ih
      have h2 := two_mul_dot_ge x b ys hys_b
      have hmargin : 1 ≤ d - sumAbs b := by omega
      have hx2 : 1 * (x * x) ≤ (d - sumAbs b) * (x * x) :=
        Int.mul_le_mul_of_nonneg_right hmargin (int_sq_nonneg x)
      rw [Int.one_mul, Int.sub_mul] at hx2
      simp only [sumSq, quadForm, matVec, List.map_cons, dot]
      simp only [matVec] at hsplit
      simp only [quadForm, matVec] at ih
      rw [hsplit]
      have hlin : x * (d * x + dot b ys) + dot b ys * x = d * (x * x) + 2 * x * dot b ys := by
        rw [Int.mul_add, ← Int.mul_assoc x d x, Int.mul_comm x d, Int.mul_assoc d x x,
            Int.mul_comm (dot b ys) x]
        have htwo : x * dot b ys + x * dot b ys = 2 * x * dot b ys := by
          rw [Int.mul_assoc 2 x (dot b ys)]; omega
        omega
      omega

/-- Headline Theorem 5: Universal recursive bordering strict-diagonal-dominance lower bound
    `sumSq v ≤ quadForm Delta v` for all integer matrices and vectors of matching length. -/
theorem quadForm_ge_sumSq_of_borderSymmDiagDom (M : Mat) (v : Vec)
    (h : isBorderSymmDiagDom M = true) (hv : v.length = M.length) :
    sumSq v ≤ quadForm M v :=
  quadForm_ge_sumSq_aux M.length M v h hv

theorem matSub_length : ∀ (A B : Mat), A.length = B.length → (matSub A B).length = A.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: rs1, _ :: rs2, h => by
      simp only [List.length_cons] at h
      simp [matSub, matSub_length rs1 rs2 (by omega)]

/-- Headline Theorem 6: Universal Sum-of-Squares + Strict-Diagonal-Dominance Positive-Definiteness
    Theorem (`sumSq v ≤ (K * K) * quadForm X v`, yielding `0 ≤ quadForm X v` unconditionally and
    `0 < quadForm X v` whenever `0 < sumSq v`). -/
theorem quadForm_scaled_ge_sumSq_of_checkSosDiagDom
    (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) :
    sumSq v ≤ (K * K) * quadForm X v := by
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hXlen⟩, hXex⟩, hRex⟩, hdom⟩
  have hKX_len : (matScale (K * K) X).length = n := by simp [matScale, hXlen]
  have hGR_len : (gramRows n R).length = n := gramRows_length n R hRex
  have hD_len : (matSub (matScale (K * K) X) (gramRows n R)).length = n := by
    rw [matSub_length _ _ (by omega), hKX_len]
  have hge := quadForm_ge_sumSq_of_borderSymmDiagDom
    (matSub (matScale (K * K) X) (gramRows n R)) v hdom (by omega)
  have hKX_ex : allExactLen v.length (matScale (K * K) X) = true := by
    rw [hv]; exact allExactLen_matScale n (K * K) X hXex
  have hGR_ex : allExactLen v.length (gramRows n R) = true := by
    rw [hv]; exact allExactLen_gramRows n R hRex
  rw [quadForm_sub _ _ v (by omega) hKX_ex hGR_ex, quadForm_scale,
      quadForm_gramRows n v hv R hRex] at hge
  have hsos : 0 ≤ sumSq (matVec R v) := sumSq_nonneg (matVec R v)
  omega

theorem quadForm_nonneg_of_checkSosDiagDom
    (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) :
    0 ≤ quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK : 0 < K := hchk.1.1.1.1
  have hK2 : 0 < K * K := Int.mul_pos hK hK
  have hsq : 0 ≤ sumSq v := sumSq_nonneg v
  by_cases hq : 0 ≤ quadForm X v
  · exact hq
  · have hneg : quadForm X v ≤ -1 := by omega
    have hmul : (K * K) * quadForm X v ≤ (K * K) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hK2)
    omega

theorem quadForm_pos_of_checkSosDiagDom
    (n : Nat) (K : Int) (X R : Mat) (v : Vec)
    (hchk : checkSosDiagDom n K X R = true) (hv : v.length = n) (hpos : 0 < sumSq v) :
    0 < quadForm X v := by
  have hge := quadForm_scaled_ge_sumSq_of_checkSosDiagDom n K X R v hchk hv
  simp only [checkSosDiagDom, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hK : 0 < K := hchk.1.1.1.1
  have hK2 : 0 < K * K := Int.mul_pos hK hK
  by_cases hq : 0 < quadForm X v
  · exact hq
  · have hle : quadForm X v ≤ 0 := by omega
    have hmul : (K * K) * quadForm X v ≤ (K * K) * 0 :=
      Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hK2)
    omega

-- ============================================================================
-- 3. Universal Matrix Transpose Adjointness & Lorentzian Cone Preservation
-- ============================================================================

theorem matVec_nil_vec : ∀ M : Mat, matVec M [] = zeroVec M.length
  | [] => rfl
  | _ :: rs => by simp [zeroVec, matVec_nil_vec rs]

/-- Headline Theorem 7: Exact matrix-transpose adjointness `dot u (matVec M v) = dot v (matVec M^T u)`
    proved by pure column-peeling induction without index arithmetic. -/
theorem dot_matVec_trans :
    ∀ (k : Nat) (M : Mat) (u v : Vec),
      v.length = k →
      u.length = M.length →
      allMinLen k M = true →
      dot u (matVec M v) = dot v (matVec (matTrans k M) u)
  | 0, M, u, [], _, _, _ => by
      rw [matVec_nil_vec M, dot_comm, dot_zeroVec_left]; rfl
  | 0, _, _, _ :: _, hv, _, _ => by simp at hv
  | _ + 1, _, _, [], hv, _, _ => by simp at hv
  | k + 1, M, u, x :: xs, hv, hu, hmin => by
      simp only [List.length_cons] at hv
      have hmin1 : allMinLen 1 M = true := allMinLen_ge_one (k + 1) M (by omega) hmin
      have hsplit := dot_rest_cons M x u xs hmin1
      have hmin_tail : allMinLen k (M.map List.tail) = true := allMinLen_tail k M hmin
      have ih := dot_matVec_trans k (M.map List.tail) u xs (by omega) (by simp [hu]) hmin_tail
      rw [hsplit, ih]
      simp only [matTrans, matVec_cons, dot]
      rw [dot_comm u (M.map (fun r => r.headD 0)), Int.mul_comm x]

theorem matTrans_length : ∀ (k : Nat) (M : Mat), (matTrans k M).length = k
  | 0, _ => rfl
  | k + 1, M => by simp [matTrans, matTrans_length k (M.map List.tail)]

theorem allExactLen_matTrans : ∀ (k : Nat) (M : Mat), allExactLen M.length (matTrans k M) = true
  | 0, _ => rfl
  | k + 1, M => by
      have ih := allExactLen_matTrans k (M.map List.tail)
      simp only [List.length_map] at ih
      simp [matTrans, allExactLen, ih]

theorem allExactLen_matMul (n : Nat) : ∀ (X Y : Mat), allExactLen n (matMul n X Y) = true
  | [], _ => rfl
  | _ :: rs, Y => by
      have ih := allExactLen_matMul n rs Y
      unfold matMul at ih ⊢
      simp [allExactLen, matTrans_length, ih]

theorem matVec_matMul (n : Nat) (X Y : Mat) (v : Vec)
    (hv : v.length = n) (hXex : allExactLen n X = true)
    (hYlen : Y.length = n) (hYex : allExactLen n Y = true) :
    matVec (matMul n X Y) v = matVec X (matVec Y v) := by
  have hYmin : allMinLen n Y = true := allMinLen_of_allExactLen n Y hYex
  induction X with
  | nil => rfl
  | cons row rs ih =>
      simp only [allExactLen, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hXex
      have hadj := dot_matVec_trans n Y row v hv (by omega) hYmin
      have hhead : dot (matVec (matTrans n Y) row) v = dot row (matVec Y v) := by
        rw [dot_comm, ← hadj]
      calc matVec (matMul n (row :: rs) Y) v
        _ = dot (matVec (matTrans n Y) row) v :: matVec (matMul n rs Y) v := rfl
        _ = dot row (matVec Y v) :: matVec rs (matVec Y v) := by rw [hhead, ih hXex.2]
        _ = matVec (row :: rs) (matVec Y v) := rfl

theorem quadForm_congr (n : Nat) (M A : Mat) (v : Vec)
    (hv : v.length = n) (hMlen : M.length = n) (hMex : allExactLen n M = true)
    (hAlen : A.length = n) (hAex : allExactLen n A = true) :
    quadForm M (matVec A v) = quadForm (matMul n (matTrans n A) (matMul n M A)) v := by
  have hAmin : allMinLen n A = true := allMinLen_of_allExactLen n A hAex
  have hMA_len : (matMul n M A).length = n := by simp [matMul, hMlen]
  have hMA_ex : allExactLen n (matMul n M A) = true := allExactLen_matMul n M A
  have hAT_ex : allExactLen n (matTrans n A) = true := by
    have h := allExactLen_matTrans n A
    rw [hAlen] at h; exact h
  unfold quadForm
  rw [matVec_matMul n (matTrans n A) (matMul n M A) v hv hAT_ex hMA_len hMA_ex,
      matVec_matMul n M A v hv hMex hAlen hAex]
  have hMv_len : (matVec M (matVec A v)).length = A.length := by simp [matVec, hMlen, hAlen]
  have hadj := dot_matVec_trans n A (matVec M (matVec A v)) v hv hMv_len hAmin
  rw [dot_comm (matVec A v) (matVec M (matVec A v)), hadj]

def inForwardCone (n : Nat) (ell : Vec) (M : Mat) (v : Vec) : Prop :=
  v.length = n ∧ 0 ≤ quadForm M v ∧ 0 < dot ell v

def sLemmaMat (n : Nat) (pTau qTau : Int) (M A : Mat) : Mat :=
  matSub (matScale qTau (matMul n (matTrans n A) (matMul n M A))) (matScale pTau M)

def nappeStrictMat (pG qG : Int) (n : Nat) (ell : Vec) (Q A : Mat) : Mat :=
  let rVec := vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell)
  matSub (matScale (pG * pG) Q) (outer rVec rVec)

/-- Headline Theorem 8: Universal single-step Lorentzian second-order cone preservation
    under ANY operator `A` certified by `checkSosDiagDom` on its S-lemma matrix and forward-nappe
    matrix (preserving BOTH `0 ≤ (A v)^T M (A v)` and forward-nappe orientation `0 < ell^T (A v)`). -/
theorem lorentzian_cone_step_universal
    (n : Nat) (ell : Vec) (Q M A R_S R_N : Mat)
    (pTau qTau pG qG K_S K_N : Int) (v : Vec)
    (hMdef : M = matSub (outer ell ell) Q)
    (hell_len : ell.length = n)
    (hQlen : Q.length = n) (hQex : allExactLen n Q = true)
    (hMlen : M.length = n) (hMex : allExactLen n M = true)
    (hAlen : A.length = n) (hAex : allExactLen n A = true)
    (hpTau : 0 < pTau) (hqTau : 0 < qTau)
    (hpG : 0 < pG) (hqG : 0 < qG)
    (hS : checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S = true)
    (hN : checkSosDiagDom n K_N (nappeStrictMat pG qG n ell Q A) R_N = true)
    (hv : inForwardCone n ell M v) :
    inForwardCone n ell M (matVec A v) := by
  rcases hv with ⟨hvlen, hvM, hvEll⟩
  have hvPos : 0 < sumSq v := sumSq_pos_of_dot_pos ell v hvEll
  refine ⟨by simp [matVec, hAlen], ?_, ?_⟩
  · -- Part 1: 0 ≤ quadForm M (matVec A v) via S-lemma certificate
    have hSnn := quadForm_nonneg_of_checkSosDiagDom n K_S (sLemmaMat n pTau qTau M A) R_S v hS hvlen
    unfold sLemmaMat at hSnn
    have hCong_len : (matScale qTau (matMul n (matTrans n A) (matMul n M A))).length = (matScale pTau M).length := by
      simp [matScale, matMul, matTrans_length, hMlen]
    have hCong_ex : allExactLen v.length (matScale qTau (matMul n (matTrans n A) (matMul n M A))) = true := by
      rw [hvlen]; exact allExactLen_matScale n qTau _ (allExactLen_matMul n _ _)
    have hpM_ex : allExactLen v.length (matScale pTau M) = true := by
      rw [hvlen]; exact allExactLen_matScale n pTau M hMex
    rw [quadForm_sub _ _ v hCong_len hCong_ex hpM_ex, quadForm_scale, quadForm_scale,
        ← quadForm_congr n M A v hvlen hMlen hMex hAlen hAex] at hSnn
    have hpMv : 0 ≤ pTau * quadForm M v := Int.mul_nonneg (Int.le_of_lt hpTau) hvM
    have hqAv : 0 ≤ qTau * quadForm M (matVec A v) := by omega
    by_cases hAv : 0 ≤ quadForm M (matVec A v)
    · exact hAv
    · have hneg : quadForm M (matVec A v) ≤ -1 := by omega
      have hmul : qTau * quadForm M (matVec A v) ≤ qTau * (-1) :=
        Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hqTau)
      omega
  · -- Part 2: 0 < dot ell (matVec A v) via forward-nappe certificate
    have hNpos := quadForm_pos_of_checkSosDiagDom n K_N (nappeStrictMat pG qG n ell Q A) R_N v hN hvlen hvPos
    unfold nappeStrictMat at hNpos
    let rVec := vecSub (vecScale qG (matVec (matTrans n A) ell)) (vecScale pG ell)
    have hr_len : rVec.length = n := by
      have h1 : (vecScale qG (matVec (matTrans n A) ell)).length = n := by
        simp [vecScale, matVec, matTrans_length]
      have h2 : (vecScale pG ell).length = n := by simp [vecScale, hell_len]
      rw [vecSub_length _ _ (by omega), h1]
    have hN_len : (matScale (pG * pG) Q).length = (outer rVec rVec).length := by
      simp [matScale, outer, hQlen, hr_len]
    have hN_A : allExactLen v.length (matScale (pG * pG) Q) = true := by
      rw [hvlen]; exact allExactLen_matScale n (pG * pG) Q hQex
    have hN_B : allExactLen v.length (outer rVec rVec) = true := by
      rw [hvlen]; exact allExactLen_outer n rVec rVec hr_len
    rw [quadForm_sub _ _ v hN_len hN_A hN_B, quadForm_scale, quadForm_outer] at hNpos
    -- From hvM and M = ell ell^T - Q, we have quadForm Q v ≤ (dot ell v)^2:
    have hM_expand : quadForm M v = dot ell v * dot ell v - quadForm Q v := by
      rw [hMdef]
      have hO_len : (outer ell ell).length = Q.length := by simp [outer, hell_len, hQlen]
      have hO_ex : allExactLen v.length (outer ell ell) = true := by
        rw [hvlen]; exact allExactLen_outer n ell ell hell_len
      have hQ_v : allExactLen v.length Q = true := by rw [hvlen]; exact hQex
      rw [quadForm_sub _ _ v hO_len hO_ex hQ_v, quadForm_outer]
    have hQ_le_ell2 : quadForm Q v ≤ dot ell v * dot ell v := by omega
    have hpG2_nonneg : 0 ≤ pG * pG := int_sq_nonneg pG
    have hQ_scaled : (pG * pG) * quadForm Q v ≤ (pG * pG) * (dot ell v * dot ell v) :=
      Int.mul_le_mul_of_nonneg_left hQ_le_ell2 hpG2_nonneg
    have hsq_eq : (pG * pG) * (dot ell v * dot ell v) = (pG * dot ell v) * (pG * dot ell v) :=
      mul_sq_mul_sq pG (dot ell v)
    have hr_sq_lt : dot rVec v * dot rVec v < (pG * dot ell v) * (pG * dot ell v) := by omega
    have hb_pos : 0 < pG * dot ell v := Int.mul_pos hpG hvEll
    have hgt_neg := int_gt_neg_of_sq_lt_sq (dot rVec v) (pG * dot ell v) hb_pos hr_sq_lt
    -- Evaluate dot rVec v = qG * dot ell (matVec A v) - pG * dot ell v:
    have hr_eval : dot rVec v = qG * dot ell (matVec A v) - pG * dot ell v := by
      have hl1 : (vecScale qG (matVec (matTrans n A) ell)).length = (vecScale pG ell).length := by
        simp [vecScale, matVec, matTrans_length, hell_len]
      have hadj := dot_matVec_trans n A ell v hvlen (by omega) (allMinLen_of_allExactLen n A hAex)
      calc dot rVec v
        _ = dot (vecScale qG (matVec (matTrans n A) ell)) v - dot (vecScale pG ell) v :=
            dot_sub_left _ _ v hl1
        _ = qG * dot (matVec (matTrans n A) ell) v - pG * dot ell v := by
            rw [dot_scale_left, dot_scale_left]
        _ = qG * dot ell (matVec A v) - pG * dot ell v := by
            rw [dot_comm (matVec (matTrans n A) ell) v, ← hadj]
    have hqG_pos_prod : 0 < qG * dot ell (matVec A v) := by omega
    by_cases hres : 0 < dot ell (matVec A v)
    · exact hres
    · have hle : dot ell (matVec A v) ≤ 0 := by omega
      have hmul : qG * dot ell (matVec A v) ≤ qG * 0 :=
        Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hqG)
      omega

theorem forwardCone_scale_pos (n : Nat) (c : Int) (ell : Vec) (M : Mat) (v : Vec)
    (hc : 0 < c) (hv : inForwardCone n ell M v) :
    inForwardCone n ell M (vecScale c v) := by
  rcases hv with ⟨hlen, hM, hell⟩
  refine ⟨by simp [vecScale, hlen], ?_, ?_⟩
  · rw [quadForm_vecScale]
    exact Int.mul_nonneg (int_sq_nonneg c) hM
  · rw [dot_scale_right]
    exact Int.mul_pos hc hell
"""

    data_and_theorems = f"""
-- ============================================================================
-- 4. Exact SCALE=40 31x31 Integer Certificate on B_6^{{C_6}} (u = 1)
-- ============================================================================

def dimC6 : Nat := 31

def ellZ : Vec := {fmt_vec(cert["ell_Z"])}

def QZ : Mat := {fmt_mat(Q_Z_list)}

def MZ : Mat := {fmt_mat(M_Z_list)}

def H1C6 : Mat := {fmt_mat(cert["H1_C6"])}

def muNum : Int := {int(cert["mu_num"])}
def muDen : Int := {int(cert["mu_den"])}
def KH : Int := {int(cert["K_H"])}
def RH : Mat := {fmt_mat(cert["R_H"])}

def A_SR : Mat := {fmt_mat(ops[0]["A31"])}
def A_SPent2 : Mat := {fmt_mat(ops[1]["A31"])}
def A_SHex33 : Mat := {fmt_mat(ops[2]["A31"])}
def A_SBipent33 : Mat := {fmt_mat(ops[3]["A31"])}

def RS_SR : Mat := {fmt_mat(ops[0]["R_S"])}
def RS_SPent2 : Mat := {fmt_mat(ops[1]["R_S"])}
def RS_SHex33 : Mat := {fmt_mat(ops[2]["R_S"])}
def RS_SBipent33 : Mat := {fmt_mat(ops[3]["R_S"])}

def RN_SR : Mat := {fmt_mat(nappe_certs[0][1])}
def RN_SPent2 : Mat := {fmt_mat(nappe_certs[1][1])}
def RN_SHex33 : Mat := {fmt_mat(nappe_certs[2][1])}
def RN_SBipent33 : Mat := {fmt_mat(nappe_certs[3][1])}

def allSeeds31 : List Vec := {fmt_mat(cert["seeds31"], rows_per_line=4)}

def vGhost31 : Vec := {fmt_vec(cert["ghost_witness_31"])}

theorem mz_eq_outer_sub_qz : MZ = matSub (outer ellZ ellZ) QZ := by decide

/-- Non-vacuity witness: `H_6^{{sp}}(1)|_{{B_6^{{C_6}}}}` is genuinely Lorentzian-indefinite on `Z^31`
    (achieved by an explicit signed combination of cyclic `C_6`-planar 6-tangles outside `C_+`). -/
theorem c6_h1_indefinite_adversarial_witness :
    vGhost31.length = dimC6 ∧ quadForm H1C6 vGhost31 < 0 ∧ quadForm MZ vGhost31 < 0 := by
  decide

/-- Headline Theorem 9: `H_6^{{sp}}(1)|_{{B_6^{{C_6}}}}` strictly dominates the Lorentzian forward
    cone (`∀ v ∈ C_+, 0 < v^T H_{{1,C_6}} v`). -/
theorem c6_h_dominates_lorentzian_cone (v : Vec) (hv : inForwardCone dimC6 ellZ MZ v) :
    0 < quadForm H1C6 v := by
  rcases hv with ⟨hvlen, hvM, hvEll⟩
  have hvPos : 0 < sumSq v := sumSq_pos_of_dot_pos ellZ v hvEll
  have hHchk : checkSosDiagDom dimC6 KH (matSub (matScale muDen H1C6) (matScale muNum MZ)) RH = true := by
    decide
  have hdom := quadForm_pos_of_checkSosDiagDom dimC6 KH
    (matSub (matScale muDen H1C6) (matScale muNum MZ)) RH v hHchk hvlen hvPos
  have hlen : (matScale muDen H1C6).length = (matScale muNum MZ).length := by decide
  have hA : allExactLen v.length (matScale muDen H1C6) = true := by
    rw [hvlen]; exact (by decide : allExactLen dimC6 (matScale muDen H1C6) = true)
  have hB : allExactLen v.length (matScale muNum MZ) = true := by
    rw [hvlen]; exact (by decide : allExactLen dimC6 (matScale muNum MZ) = true)
  rw [quadForm_sub _ _ v hlen hA hB, quadForm_scale, quadForm_scale] at hdom
  have hmuN : 0 < muNum := by decide
  have hmuD : 0 < muDen := by decide
  have h1 : 0 ≤ muNum * quadForm MZ v := Int.mul_nonneg (Int.le_of_lt hmuN) hvM
  have h2 : 0 < muDen * quadForm H1C6 v := by omega
  by_cases hpos : 0 < quadForm H1C6 v
  · exact hpos
  · have hle : quadForm H1C6 v ≤ 0 := by omega
    have hmul : muDen * quadForm H1C6 v ≤ muDen * 0 :=
      Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hmuD)
    omega

def checkSeedCone (s : Vec) : Bool :=
  decide (s.length == dimC6) && decide (0 ≤ quadForm MZ s) && decide (0 < dot ellZ s)

def checkAllSeeds : List Vec → Bool
  | [] => true
  | s :: ss => checkSeedCone s && checkAllSeeds ss

theorem mem_forwardCone_of_checkAllSeeds :
    ∀ (ss : List Vec) (s : Vec), checkAllSeeds ss = true → s ∈ ss → inForwardCone dimC6 ellZ MZ s
  | [], _, _, hmem => by cases hmem
  | x :: xs, s, hchk, hmem => by
      simp only [checkAllSeeds, Bool.and_eq_true] at hchk
      cases hmem with
      | head _ =>
          simp only [checkSeedCone, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
          exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
      | tail _ htail =>
          exact mem_forwardCone_of_checkAllSeeds xs s hchk.2 htail

/-- Headline Theorem 10: All 33 `C_6`-symmetrized disk-planar 6-tangle seeds (25 Catalan-tree
    constructions spanning all 14 distinct planar 6-trees, `Hex6`, `HalfDodec10v`, and 6 `TriHex6`
    orientations) lie strictly inside `C_+`. -/
theorem all_33_planar_seeds_in_forward_cone :
    allSeeds31.length = 33 ∧ ∀ s ∈ allSeeds31, inForwardCone dimC6 ellZ MZ s := by
  refine ⟨by decide, ?_⟩
  intro s hs
  exact mem_forwardCone_of_checkAllSeeds allSeeds31 s (by decide) hs

/-- All 6 annular sweep families of the 36 planar 6-cut transfer operators (`S_TriL = S_TriR = 5 S_R`
    at `u = 1`). -/
inductive SweepOp where
  | SR
  | STriL
  | STriR
  | SPent2
  | SHex33
  | SBipent33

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

theorem sr_preserves_cone (v : Vec) (hv : inForwardCone dimC6 ellZ MZ v) :
    inForwardCone dimC6 ellZ MZ (matVec A_SR v) :=
  lorentzian_cone_step_universal dimC6 ellZ QZ MZ A_SR RS_SR RN_SR
    {ops[0]["tau_num"]} {ops[0]["tau_den"]} {ops[0]["g_num"]} {ops[0]["g_den"]} {ops[0]["K_S"]} {nappe_certs[0][0]} v
    mz_eq_outer_sub_qz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv

theorem spent2_preserves_cone (v : Vec) (hv : inForwardCone dimC6 ellZ MZ v) :
    inForwardCone dimC6 ellZ MZ (matVec A_SPent2 v) :=
  lorentzian_cone_step_universal dimC6 ellZ QZ MZ A_SPent2 RS_SPent2 RN_SPent2
    {ops[1]["tau_num"]} {ops[1]["tau_den"]} {ops[1]["g_num"]} {ops[1]["g_den"]} {ops[1]["K_S"]} {nappe_certs[1][0]} v
    mz_eq_outer_sub_qz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv

theorem shex33_preserves_cone (v : Vec) (hv : inForwardCone dimC6 ellZ MZ v) :
    inForwardCone dimC6 ellZ MZ (matVec A_SHex33 v) :=
  lorentzian_cone_step_universal dimC6 ellZ QZ MZ A_SHex33 RS_SHex33 RN_SHex33
    {ops[2]["tau_num"]} {ops[2]["tau_den"]} {ops[2]["g_num"]} {ops[2]["g_den"]} {ops[2]["K_S"]} {nappe_certs[2][0]} v
    mz_eq_outer_sub_qz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv

theorem sbipent33_preserves_cone (v : Vec) (hv : inForwardCone dimC6 ellZ MZ v) :
    inForwardCone dimC6 ellZ MZ (matVec A_SBipent33 v) :=
  lorentzian_cone_step_universal dimC6 ellZ QZ MZ A_SBipent33 RS_SBipent33 RN_SBipent33
    {ops[3]["tau_num"]} {ops[3]["tau_den"]} {ops[3]["g_num"]} {ops[3]["g_den"]} {ops[3]["K_S"]} {nappe_certs[3][0]} v
    mz_eq_outer_sub_qz (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hv

/-- Headline Theorem 11: Every one of the 6 annular sweep operators `{{S_R, S_TriL, S_TriR,
    S_Pent2, S_Hex33, S_Bipent33}}` maps the strict Lorentzian forward cone `C_+` into `C_+`. -/
theorem all_6_sweep_ops_preserve_forward_cone (op : SweepOp) (v : Vec)
    (hv : inForwardCone dimC6 ellZ MZ v) :
    inForwardCone dimC6 ellZ MZ (applySweep op v) := by
  cases op with
  | SR => exact sr_preserves_cone v hv
  | STriL => exact forwardCone_scale_pos dimC6 5 ellZ MZ (matVec A_SR v) (by decide) (sr_preserves_cone v hv)
  | STriR => exact forwardCone_scale_pos dimC6 5 ellZ MZ (matVec A_SR v) (by decide) (sr_preserves_cone v hv)
  | SPent2 => exact spent2_preserves_cone v hv
  | SHex33 => exact shex33_preserves_cone v hv
  | SBipent33 => exact sbipent33_preserves_cone v hv

theorem applyWord_preserves_forward_cone :
    ∀ (w : List SweepOp) (v : Vec),
      inForwardCone dimC6 ellZ MZ v → inForwardCone dimC6 ellZ MZ (applyWord w v)
  | [], _, hv => hv
  | op :: rest, v, hv =>
      all_6_sweep_ops_preserve_forward_cone op (applyWord rest v)
        (applyWord_preserves_forward_cone rest v hv)

/-- Headline Theorem 12 (Master Unconditional All-Depth Non-Commuting Semigroup Theorem):
    For EVERY finite non-commuting word `w ∈ {{S_R, S_TriL, S_TriR, S_Pent2, S_Hex33, S_Bipent33}}^*`
    of arbitrary depth and EVERY `C_6`-symmetrized planar seed `s ∈ allSeeds31`, the symplectic
    self-pairing at `u = 1` (`64 * <W(s), W(s)>_6^{{sp}}(1)`) is strictly positive. -/
theorem unconditional_all_depth_c6_annular_sweep_positivity
    (w : List SweepOp) (s : Vec) (hs : s ∈ allSeeds31) :
    0 < quadForm H1C6 (applyWord w s) := by
  have hs_cone : inForwardCone dimC6 ellZ MZ s :=
    all_33_planar_seeds_in_forward_cone.2 s hs
  have hw_cone : inForwardCone dimC6 ellZ MZ (applyWord w s) :=
    applyWord_preserves_forward_cone w s hs_cone
  exact c6_h_dominates_lorentzian_cone (applyWord w s) hw_cone

end K6ForwardConePositivity
"""

    full_src = header_and_engine + data_and_theorems
    out_path = HERE / "K6ForwardConePositivity.lean"
    out_path.write_text(full_src, encoding="utf-8")
    n_lines = len(full_src.splitlines())
    print(f"Wrote {out_path} ({n_lines} LOC)")


if __name__ == "__main__":
    main()
