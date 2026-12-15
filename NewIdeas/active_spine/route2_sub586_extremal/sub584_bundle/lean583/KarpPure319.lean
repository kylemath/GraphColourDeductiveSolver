import KarpPure281
import Rules319Data

/-!
# KarpPure319: Pure-Kernel Signed 5-Gram Karp Verification for `rules319` (`c = 2` / `L = 7`)

Since `extra38` only adds rules with `nU = 7` (`L = 7`, i.e. `c = 2`), `c ∈ {0, 1, 3}` are
identical to `KarpPure281.karp_c0_ok, karp_c1_ok, karp_c3_ok`. Here we verify `c = 2` (`625`
5-grams) in Lean 4's pure C++ kernel (`by decide +kernel`, `0` axioms), proving `cp5Nat281 ≤ 12`
still bounds all `3,125` 5-grams of `rules319`!
-/

namespace KarpPure319

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586
open KarpPure281 Route2Sub583

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def checkKarp319AtC2 : Bool :=
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3, 4].all fun dd =>
    let posSub := posSubCell319 10 7 (b + 5) (dd + 5)
    let negSub := negSubCell281 10 7 (b + 5) (dd + 5)
    [0, 1, 2, 3, 4].all fun a =>
    [0, 1, 2, 3, 4].all fun e =>
      checkOne5Gram posSub negSub a b 2 dd e

theorem karp319_c2_ok : checkKarp319AtC2 = true := by decide +kernel

end KarpPure319
