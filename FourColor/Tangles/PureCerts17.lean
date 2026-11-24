import PureTangleKempe
import FastTangleData633

/-!
# PureCerts17 (Tier A, 16 configs, 171 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_16 : checkPureLinearDCert dict79Exec word_16 cf_16 = true := by
  decide +kernel

theorem cert_44 : checkPureLinearDCert dict79Exec word_44 cf_44 = true := by
  decide +kernel

theorem cert_53 : checkPureLinearCFCert dict79Exec word_53 ms_53 cf_53 eqR_53 eqI_53 lbl_53 = true := by
  decide +kernel

theorem cert_70 : checkPureLinearDCert dict79Exec word_70 cf_70 = true := by
  decide +kernel

theorem cert_73 : checkPureLinearCFCert dict79Exec word_73 ms_73 cf_73 eqR_73 eqI_73 lbl_73 = true := by
  decide +kernel

theorem cert_78 : checkPureLinearDCert dict79Exec word_78 cf_78 = true := by
  decide +kernel

theorem cert_91 : checkPureLinearDCert dict79Exec word_91 cf_91 = true := by
  decide +kernel

theorem cert_115 : checkPureLinearCMCert dict79Exec word_115 ms_115 cf_115 eqR_115 eqI_115 lbl_115 = true := by
  decide +kernel

theorem cert_201 : checkPureLinearDCert dict79Exec word_201 cf_201 = true := by
  decide +kernel

theorem cert_350 : checkPureLinearDCert dict79Exec word_350 cf_350 = true := by
  decide +kernel

theorem cert_352 : checkPureLinearCFCert dict79Exec word_352 ms_352 cf_352 eqR_352 eqI_352 lbl_352 = true := by
  decide +kernel

theorem cert_355 : checkPureLinearCFCert dict79Exec word_355 ms_355 cf_355 eqR_355 eqI_355 lbl_355 = true := by
  decide +kernel

theorem cert_401 : checkPureLinearDCert dict79Exec word_401 cf_401 = true := by
  decide +kernel

theorem cert_599 : checkPureLinearDCert dict79Exec word_599 cf_599 = true := by
  decide +kernel

theorem cert_605 : checkPureLinearDCert dict79Exec word_605 cf_605 = true := by
  decide +kernel

theorem cert_632 : checkPureLinearDCert dict79Exec word_632 cf_632 = true := by
  decide +kernel

end PureCerts633
