import PureTangleKempe
import FastTangleData633

/-!
# PureCerts37 (Tier C, 5 configs, 83 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_202 : checkPureLinearCMCert dict79Exec word_202 ms_202 cf_202 eqR_202 eqI_202 lbl_202 = true := by
  decide +kernel

theorem cert_279 : checkPureLinearDCert dict79Exec word_279 cf_279 = true := by
  decide +kernel

theorem cert_499 : checkPureLinearCFCert dict79Exec word_499 ms_499 cf_499 eqR_499 eqI_499 lbl_499 = true := by
  decide +kernel

theorem cert_502 : checkPureLinearCFCert dict79Exec word_502 ms_502 cf_502 eqR_502 eqI_502 lbl_502 = true := by
  decide +kernel

theorem cert_545 : checkPureLinearDCert dict79Exec word_545 cf_545 = true := by
  decide +kernel

end PureCerts633
