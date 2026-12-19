import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace SteinbergerContractionFreeR14Spine

open scoped BigOperators

inductive Zone where
  | H | B | I
  deriving DecidableEq, Repr

structure EdgeContrib (V : Type) where
  u : V
  v : V
  cu : ℤ
  cv : ℤ
  hcons : 0 ≤ cu + cv

structure FaceContrib (V : Type) where
  a : V
  b : V
  c : V
  ca : ℤ
  cb : ℤ
  cc : ℤ
  hcons : 0 ≤ ca + cb + cc

structure WingTauContrib (V : Type) where
  v : V
  u : V
  w : V
  tauI : ℤ
  tauHB : ℤ
  hnonneg : 0 ≤ tauI
  hle : tauI ≤ tauHB

def sumEdgeAt {V : Type} [DecidableEq V] (edges : List (EdgeContrib V)) (x : V) : ℤ :=
  (edges.map fun e => (if e.u = x then e.cu else 0) + (if e.v = x then e.cv else 0)).sum

def sumFaceAt {V : Type} [DecidableEq V] (faces : List (FaceContrib V)) (x : V) : ℤ :=
  (faces.map fun f =>
    (if f.a = x then f.ca else 0) + (if f.b = x then f.cb else 0) + (if f.c = x then f.cc else 0)).sum

def sumWingAt {V : Type} [DecidableEq V] (wings : List (WingTauContrib V)) (x : V) : ℤ :=
  (wings.map fun w =>
    (if w.v = x then -(2 * w.tauI) else 0) +
    (if w.u = x then w.tauHB else 0) +
    (if w.w = x then w.tauHB else 0)).sum

def finalChargeUb {V : Type} [DecidableEq V] (S : ℤ) (deg : V → ℤ)
    (edges : List (EdgeContrib V)) (faces : List (FaceContrib V))
    (wings : List (WingTauContrib V)) (x : V) : ℤ :=
  S * (6 - deg x) + sumEdgeAt edges x + sumFaceAt faces x + sumWingAt wings x

def Statement : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V]
    (S : ℤ), 0 < S → ∀ (deg : V → ℤ) (zone : V → Zone),
    (∑ x : V, S * (6 - deg x) = 12 * S) →
    ∀ (edges : List (EdgeContrib V)) (faces : List (FaceContrib V)) (wings : List (WingTauContrib V)),
    (∀ x : V, zone x = .H ∨ zone x = .B → finalChargeUb S deg edges faces wings x ≤ 0) →
    (∀ x : V, zone x = .I → finalChargeUb S deg edges faces wings x ≤ 0) →
    False) ∧
  (∀ (S max5g d : ℤ), 0 < S → 15 * max5g < 9 * S → 15 ≤ d → (6 - d) * S + d * max5g < 0) ∧
  (∀ (d : ℕ) (hd : 0 < d) (π : Fin d → ℤ),
    ∑ i : Fin d, (π ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩ - π i) = 0) ∧
  (∀ {M : Type} [Fintype M] (a q : M → ℤ) (B : ℤ),
    (∀ m, 0 ≤ a m) → (∀ m, q m ≤ B) → ∑ m : M, a m * q m ≤ (∑ m : M, a m) * B) ∧
  (∀ {M : Type} [Fintype M] (a phiI theta : M → ℤ) (R theta_dom : ℤ),
    (∀ m, 0 ≤ a m) → (∀ m, R ≤ phiI m + theta m) → (∑ m : M, a m * theta m ≤ theta_dom) →
    (∑ m : M, a m) * R ≤ (∑ m : M, a m * phiI m) + theta_dom)

end SteinbergerContractionFreeR14Spine
