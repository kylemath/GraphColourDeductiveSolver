import PureTangleKempe
import FastTangleData633

/-!
# PureCerts47 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_278 : checkPureLinearDCert dict79Exec word_278 cf_278 = true := by
  decide +kernel

theorem cert_301 : checkPureLinearCFCert dict79Exec word_301 ms_301 cf_301 eqR_301 eqI_301 lbl_301 = true := by
  decide +kernel

theorem cert_302 : checkPureLinearCFCert dict79Exec word_302 ms_302 cf_302 eqR_302 eqI_302 lbl_302 = true := by
  decide +kernel

theorem cert_485 : checkPureLinearCFCert dict79Exec word_485 ms_485 cf_485 eqR_485 eqI_485 lbl_485 = true := by
  decide +kernel

theorem cert_554 : checkPureLinearCFCert dict79Exec word_554 ms_554 cf_554 eqR_554 eqI_554 lbl_554 = true := by
  decide +kernel

end PureCerts633
