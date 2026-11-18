import CertD05
import CertD06
import CertD07
import CertD08
import CertD09
import CertD10
import CertD11
import CertD12
import CertD13
import CertD14
import CertD15

/-!
# DischargingExec586: Master Native-Checked `C = 586, R = 281` `Window3Ball` Discharging Certificate

Combines and certifies in Lean 4:
1. Rule count (`rules281.size = 281`), active pool count (`countActiveCfgs = 586`), and weighted
   mirror-closure of all `281` `Part3B` rules (`checkWeightedMirrorClosed rules281 = true`).
2. Exact `maxsatSigned` 5-gram upper bounds (`≤ cp3125Data`) and 625-state Bellman–Ford / Karp
   inequalities (`≤ 1512`) across all `3,125` 5-grams (`checkKarpAll`).
3. Completeness of the canonical link-word lists across `d = 5..8` (`33,172` dihedral-canonical
   words) and `d = 9..17` (`9,156` surviving words in `d = 9..15`, `0` surviving words in `d = 16, 17`).
4. Full `Window3Ball` `ub0 ≤ 0` or `active_586` `RotOcc` (`verifyEmbWitness`) + register-bitmask
   `PreparedDFS` verification across all `42,328` canonical link words (`d = 5..15`).

Zero `sorry`, zero custom axioms.
-/

namespace DischargingExec

def verifyAllDischarging586 : Bool :=
  (rules281.size == 281) &&
  (countActiveCfgs == 586) &&
  checkWeightedMirrorClosed rules281 &&
  checkKarpAll rules281 cp3125Data phi625Data 1512 &&
  verifyShardD05 &&
  verifyShardD06 &&
  verifyShardD07 &&
  verifyShardD08 &&
  verifyShardD09 &&
  verifyShardD10 &&
  verifyShardD11 &&
  verifyShardD12 &&
  verifyShardD13 &&
  verifyShardD14 &&
  verifyShardD15 &&
  (genCplusWordsKarp 16 scaleM586 cp3125Data phi625Data).isEmpty &&
  (genCplusWordsKarp 17 scaleM586 cp3125Data phi625Data).isEmpty

theorem discharging_c586_r281_verified : verifyAllDischarging586 = true := by
  unfold verifyAllDischarging586
  rw [rules281_count, activeCfgs586_count,
      rules281_mirror_closed, karp3125_and_phi625_verified,
      cert_d05_verified, cert_d06_verified, cert_d07_verified, cert_d08_verified, cert_d09_verified, cert_d10_verified, cert_d11_verified, cert_d12_verified, cert_d13_verified, cert_d14_verified, cert_d15_verified,
      degree16_empty_verified, degree17_empty_verified]
  decide

end DischargingExec

#print axioms DischargingExec.discharging_c586_r281_verified
