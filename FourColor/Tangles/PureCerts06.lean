import PureTangleKempe
import FastTangleData633

/-! # PureCerts06 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_0 : checkPureDCert cf_0 = true := by
  decide +kernel

theorem cert_18 : checkPureDCert cf_18 = true := by
  decide +kernel

theorem cert_39 : checkPureCCert cf_39 eqR_39 eqI_39 lbl_39 = true := by
  decide +kernel

theorem cert_40 : checkPureDCert cf_40 = true := by
  decide +kernel

theorem cert_98 : checkPureDCert cf_98 = true := by
  decide +kernel

theorem cert_104 : checkPureDCert cf_104 = true := by
  decide +kernel

theorem cert_118 : checkPureCCert cf_118 eqR_118 eqI_118 lbl_118 = true := by
  decide +kernel

theorem cert_150 : checkPureDCert cf_150 = true := by
  decide +kernel

theorem cert_157 : checkPureDCert cf_157 = true := by
  decide +kernel

theorem cert_172 : checkPureDCert cf_172 = true := by
  decide +kernel

theorem cert_354 : checkPureDCert cf_354 = true := by
  decide +kernel

theorem cert_365 : checkPureCCert cf_365 eqR_365 eqI_365 lbl_365 = true := by
  decide +kernel

theorem cert_392 : checkPureDCert cf_392 = true := by
  decide +kernel

theorem cert_410 : checkPureCCert cf_410 eqR_410 eqI_410 lbl_410 = true := by
  decide +kernel

theorem cert_421 : checkPureDCert cf_421 = true := by
  decide +kernel

theorem cert_452 : checkPureDCert cf_452 = true := by
  decide +kernel

theorem cert_559 : checkPureDCert cf_559 = true := by
  decide +kernel

end PureCerts633
