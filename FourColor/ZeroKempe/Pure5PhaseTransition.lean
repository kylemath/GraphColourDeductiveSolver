import PlanarSpanFarkas
import G132ZeroKempeBridge

/-!
# Pure5PhaseTransition: Exact Pure-Kernel Zero-Kempe Reducibility of `S_8 = [5^8]` & `H_7 = [6; 5^6]`

Formalizes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, `0` custom axioms) the two sharp
positive static Zero-Kempe D-reducibility phase-transition configurations discovered in Track 2:

1. **`S_8 = [5^8]` (`r = 6`, `m = 8`, 4-rung pure-degree-5 antiprism strip, `|S₀| = 24 / 31`)**:
   While 1-, 2- (Birkhoff diamond), and 3-rung pure-degree-5 antiprism strips on a 6-ring are all
   planar-span ghost-obstructed, the 4-rung pure-degree-5 strip `S_8` flips to **static Zero-Kempe
   D-reducible** via a compact 31-integer Farkas vector (`max |w| = 5`), eliminating the infinite
   internally 6-connected `AntiprismCap(n)` (`5^{2n} n²`, `n ≥ 6`) family with **zero Kempe swaps**.

2. **`H_7 = [6; 5^6]` (`r = 6`, `m = 7`, shaved hexagonal 2-ball, `|S₀| = 19 / 31`)**:
   Shaving the six degree-3 boundary corners of the pure-degree-6 hexagonal 2-ball `[6; 6^6]`
   (`r = 12`, which is ghost-obstructed) produces `[6; 5^6]` on a 6-ring, which flips to **static
   Zero-Kempe D-reducible** via a 31-integer Farkas vector (`max |w| = 5`).
-/

namespace FourColor.ZeroKempe.Pure5PhaseTransition

open SimpleGraph SimpleGraph.SphericalMap
open FourColor.PlanarSpanFarkas

/-! ## 1. The 4-Rung Pure-Degree-5 Antiprism Strip `S_8 = [5^8]` (`r = 6`, `m = 8`) -/

/-- Ring-neighbour incidence lists for `S_8 = [5^8]` (`r = 6`, `m = 8`). -/
def s8RA : List (List ℕ) :=
  [[0, 1, 2], [0], [0], [0, 5], [3, 2], [3], [3], [3, 5, 4]]

/-- Lower-triangular interior-neighbour incidence lists (`b < a`) for `S_8 = [5^8]` (`m = 8`). -/
def s8IA : List (List ℕ) :=
  [[], [0], [1], [2], [0, 1], [1, 2, 4], [2, 3, 5], [3, 6]]

/-- Exact 31-integer Farkas vector (`P₆ᵀ u = 0`, `min(u_bad) = +1`, `max |u| = 5`) for `S_8`. -/
def s8FarkasU : List ℤ := [
  2, 0, -2, 0, 0, -2, 0, -3, 0, 0, 5, 1, 1, 1, 1, 1,
  -5, 0, 1, -3, 0, 1, 0, 1, 1, 1, 0, 1, 0, -3, 0
]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem s8_zero_kempe_farkas_cert_ok :
    checkZeroKempeFarkasCert 6 8 s8RA s8IA s8FarkasU = true := by
  decide +kernel

/-- **ZERO-KEMPE D-REDUCIBILITY OF THE 4-RUNG PURE-DEGREE-5 STRIP `S_8 = [5^8]` (`r = 6`, `m = 8`)**:
Every 4-colourable planar exterior `M` around a 6-ring face `R : RingFace M 6 ρ` admits a proper
4-colouring extending to the 8-vertex pure-degree-5 antiprism strip `S_8` with **zero Kempe swaps**. -/
theorem s8_reducible_zero_kempe {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 6 8 s8RA s8IA (fun i : Fin 6 => c (ρ i.val)) :=
  zero_kempe_reducible_of_farkas_cert (by omega) s8_zero_kempe_farkas_cert_ok M R hcol

/-! ## 2. The Shaved Hexagonal 2-Ball `H_7 = [6; 5^6]` (`r = 6`, `m = 7`) -/

/-- Ring-neighbour incidence lists for `H_7 = [6; 5^6]` (`r = 6`, `m = 7`). -/
def h7RA : List (List ℕ) :=
  [[], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]]

/-- Lower-triangular interior-neighbour incidence lists (`b < a`) for `H_7 = [6; 5^6]` (`m = 7`). -/
def h7IA : List (List ℕ) :=
  [[], [0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 1, 5]]

/-- Exact 31-integer Farkas vector (`P₆ᵀ u = 0`, `min(u_bad) = +1`, `max |u| = 5`) for `H_7`. -/
def h7FarkasU : List ℤ := [
  1, 0, 0, 1, -3, -3, 5, 1, -4, 1, 1, 4, 0, 1, -4, -1,
  0, -3, 1, 1, 0, 1, 2, -4, 1, -1, 1, 0, -1, 1, 1
]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem h7_zero_kempe_farkas_cert_ok :
    checkZeroKempeFarkasCert 6 7 h7RA h7IA h7FarkasU = true := by
  decide +kernel

/-- **ZERO-KEMPE D-REDUCIBILITY OF THE SHAVED HEXAGONAL 2-BALL `H_7 = [6; 5^6]` (`r = 6`, `m = 7`)**:
Every 4-colourable planar exterior `M` around a 6-ring face `R : RingFace M 6 ρ` admits a proper
4-colouring extending to `[6; 5^6]` with **zero Kempe swaps**. -/
theorem h7_reducible_zero_kempe {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 6 7 h7RA h7IA (fun i : Fin 6 => c (ρ i.val)) :=
  zero_kempe_reducible_of_farkas_cert (by omega) h7_zero_kempe_farkas_cert_ok M R hcol

end FourColor.ZeroKempe.Pure5PhaseTransition
