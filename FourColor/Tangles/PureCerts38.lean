import PureTangleKempe
import FastTangleData633

/-! # PureCerts38 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_206 : checkPureCCert cf_206 eqR_206 eqI_206 lbl_206 = true := by
  decide +kernel

theorem cert_230 : checkPureCCert cf_230 eqR_230 eqI_230 lbl_230 = true := by
  decide +kernel

theorem cert_290 : checkPureCCert cf_290 eqR_290 eqI_290 lbl_290 = true := by
  decide +kernel

theorem cert_304 : checkPureCCert cf_304 eqR_304 eqI_304 lbl_304 = true := by
  decide +kernel

theorem cert_531 : checkPureCCert cf_531 eqR_531 eqI_531 lbl_531 = true := by
  decide +kernel

end PureCerts633
