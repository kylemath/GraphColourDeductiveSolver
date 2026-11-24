import PureTangleKempe
import FastTangleData633

/-!
# PureCerts50 (Tier C, 5 configs, 82 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_225 : checkPureLinearCFCert dict79Exec word_225 ms_225 cf_225 eqR_225 eqI_225 lbl_225 = true := by
  decide +kernel

theorem cert_292 : checkPureLinearCFCert dict79Exec word_292 ms_292 cf_292 eqR_292 eqI_292 lbl_292 = true := by
  decide +kernel

theorem cert_293 : checkPureLinearCFCert dict79Exec word_293 ms_293 cf_293 eqR_293 eqI_293 lbl_293 = true := by
  decide +kernel

theorem cert_313 : checkPureLinearDCert dict79Exec word_313 cf_313 = true := by
  decide +kernel

theorem cert_487 : checkPureLinearCFCert dict79Exec word_487 ms_487 cf_487 eqR_487 eqI_487 lbl_487 = true := by
  decide +kernel

end PureCerts633
