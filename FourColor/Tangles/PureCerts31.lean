import PureTangleKempe
import FastTangleData633

/-! # PureCerts31 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_177 : checkPureCCert cf_177 eqR_177 eqI_177 lbl_177 = true := by
  decide +kernel

theorem cert_219 : checkPureDCert cf_219 = true := by
  decide +kernel

theorem cert_253 : checkPureCCert cf_253 eqR_253 eqI_253 lbl_253 = true := by
  decide +kernel

theorem cert_254 : checkPureCCert cf_254 eqR_254 eqI_254 lbl_254 = true := by
  decide +kernel

theorem cert_266 : checkPureCCert cf_266 eqR_266 eqI_266 lbl_266 = true := by
  decide +kernel

theorem cert_373 : checkPureCCert cf_373 eqR_373 eqI_373 lbl_373 = true := by
  decide +kernel

theorem cert_377 : checkPureCCert cf_377 eqR_377 eqI_377 lbl_377 = true := by
  decide +kernel

theorem cert_381 : checkPureCCert cf_381 eqR_381 eqI_381 lbl_381 = true := by
  decide +kernel

theorem cert_465 : checkPureCCert cf_465 eqR_465 eqI_465 lbl_465 = true := by
  decide +kernel

theorem cert_529 : checkPureDCert cf_529 = true := by
  decide +kernel

theorem cert_538 : checkPureCCert cf_538 eqR_538 eqI_538 lbl_538 = true := by
  decide +kernel

theorem cert_557 : checkPureCCert cf_557 eqR_557 eqI_557 lbl_557 = true := by
  decide +kernel

end PureCerts633
