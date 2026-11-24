import PureTangleKempe
import FastTangleData633

/-!
# PureCerts21 (Tier B, 12 configs, 185 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_86 : checkPureLinearDCert dict79Exec word_86 cf_86 = true := by
  decide +kernel

theorem cert_90 : checkPureLinearDCert dict79Exec word_90 cf_90 = true := by
  decide +kernel

theorem cert_94 : checkPureLinearCFCert dict79Exec word_94 ms_94 cf_94 eqR_94 eqI_94 lbl_94 = true := by
  decide +kernel

theorem cert_181 : checkPureLinearCFCert dict79Exec word_181 ms_181 cf_181 eqR_181 eqI_181 lbl_181 = true := by
  decide +kernel

theorem cert_395 : checkPureLinearDCert dict79Exec word_395 cf_395 = true := by
  decide +kernel

theorem cert_440 : checkPureLinearCFCert dict79Exec word_440 ms_440 cf_440 eqR_440 eqI_440 lbl_440 = true := by
  decide +kernel

theorem cert_444 : checkPureLinearCFCert dict79Exec word_444 ms_444 cf_444 eqR_444 eqI_444 lbl_444 = true := by
  decide +kernel

theorem cert_474 : checkPureLinearCFCert dict79Exec word_474 ms_474 cf_474 eqR_474 eqI_474 lbl_474 = true := by
  decide +kernel

theorem cert_523 : checkPureLinearCFCert dict79Exec word_523 ms_523 cf_523 eqR_523 eqI_523 lbl_523 = true := by
  decide +kernel

theorem cert_583 : checkPureLinearCMCert dict79Exec word_583 ms_583 cf_583 eqR_583 eqI_583 lbl_583 = true := by
  decide +kernel

theorem cert_585 : checkPureLinearCFCert dict79Exec word_585 ms_585 cf_585 eqR_585 eqI_585 lbl_585 = true := by
  decide +kernel

theorem cert_611 : checkPureLinearDCert dict79Exec word_611 cf_611 = true := by
  decide +kernel

end PureCerts633
