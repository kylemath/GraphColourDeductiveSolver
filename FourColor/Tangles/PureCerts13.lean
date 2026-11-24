import PureTangleKempe
import FastTangleData633

/-!
# PureCerts13 (Tier A, 17 configs, 174 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_1 : checkPureLinearDCert dict79Exec word_1 cf_1 = true := by
  decide +kernel

theorem cert_9 : checkPureLinearDCert dict79Exec word_9 cf_9 = true := by
  decide +kernel

theorem cert_19 : checkPureLinearCMCert dict79Exec word_19 ms_19 cf_19 eqR_19 eqI_19 lbl_19 = true := by
  decide +kernel

theorem cert_49 : checkPureLinearDCert dict79Exec word_49 cf_49 = true := by
  decide +kernel

theorem cert_123 : checkPureLinearCFCert dict79Exec word_123 ms_123 cf_123 eqR_123 eqI_123 lbl_123 = true := by
  decide +kernel

theorem cert_124 : checkPureLinearCFCert dict79Exec word_124 ms_124 cf_124 eqR_124 eqI_124 lbl_124 = true := by
  decide +kernel

theorem cert_130 : checkPureLinearCFCert dict79Exec word_130 ms_130 cf_130 eqR_130 eqI_130 lbl_130 = true := by
  decide +kernel

theorem cert_137 : checkPureLinearCFCert dict79Exec word_137 ms_137 cf_137 eqR_137 eqI_137 lbl_137 = true := by
  decide +kernel

theorem cert_140 : checkPureLinearCFCert dict79Exec word_140 ms_140 cf_140 eqR_140 eqI_140 lbl_140 = true := by
  decide +kernel

theorem cert_156 : checkPureLinearDCert dict79Exec word_156 cf_156 = true := by
  decide +kernel

theorem cert_235 : checkPureLinearDCert dict79Exec word_235 cf_235 = true := by
  decide +kernel

theorem cert_244 : checkPureLinearCFCert dict79Exec word_244 ms_244 cf_244 eqR_244 eqI_244 lbl_244 = true := by
  decide +kernel

theorem cert_324 : checkPureLinearDCert dict79Exec word_324 cf_324 = true := by
  decide +kernel

theorem cert_348 : checkPureLinearDCert dict79Exec word_348 cf_348 = true := by
  decide +kernel

theorem cert_483 : checkPureLinearDCert dict79Exec word_483 cf_483 = true := by
  decide +kernel

theorem cert_527 : checkPureLinearCFCert dict79Exec word_527 ms_527 cf_527 eqR_527 eqI_527 lbl_527 = true := by
  decide +kernel

theorem cert_560 : checkPureLinearDCert dict79Exec word_560 cf_560 = true := by
  decide +kernel

end PureCerts633
