import PureTangleKempe
import FastTangleData633

/-! # PureCerts01 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_6 : checkPureDCert cf_6 = true := by
  decide +kernel

theorem cert_15 : checkPureDCert cf_15 = true := by
  decide +kernel

theorem cert_28 : checkPureCCert cf_28 eqR_28 eqI_28 lbl_28 = true := by
  decide +kernel

theorem cert_30 : checkPureDCert cf_30 = true := by
  decide +kernel

theorem cert_52 : checkPureDCert cf_52 = true := by
  decide +kernel

theorem cert_64 : checkPureDCert cf_64 = true := by
  decide +kernel

theorem cert_131 : checkPureCCert cf_131 eqR_131 eqI_131 lbl_131 = true := by
  decide +kernel

theorem cert_143 : checkPureCCert cf_143 eqR_143 eqI_143 lbl_143 = true := by
  decide +kernel

theorem cert_145 : checkPureCCert cf_145 eqR_145 eqI_145 lbl_145 = true := by
  decide +kernel

theorem cert_176 : checkPureDCert cf_176 = true := by
  decide +kernel

theorem cert_250 : checkPureCCert cf_250 eqR_250 eqI_250 lbl_250 = true := by
  decide +kernel

theorem cert_339 : checkPureCCert cf_339 eqR_339 eqI_339 lbl_339 = true := by
  decide +kernel

theorem cert_369 : checkPureDCert cf_369 = true := by
  decide +kernel

theorem cert_404 : checkPureDCert cf_404 = true := by
  decide +kernel

theorem cert_405 : checkPureDCert cf_405 = true := by
  decide +kernel

theorem cert_417 : checkPureDCert cf_417 = true := by
  decide +kernel

theorem cert_450 : checkPureDCert cf_450 = true := by
  decide +kernel

end PureCerts633
