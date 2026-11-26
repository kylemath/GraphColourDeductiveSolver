import PureTangleKempe
import FastTangleData633

/-! # PureCerts20 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_82 : checkPureCCert dprog_82 cprog_82 cf_82 eqR_82 eqI_82 lbl_82 = true := by
  decide +kernel

theorem cert_107 : checkPureDCert dprog_107 cf_107 = true := by
  decide +kernel

theorem cert_151 : checkPureCCert dprog_151 cprog_151 cf_151 eqR_151 eqI_151 lbl_151 = true := by
  decide +kernel

theorem cert_163 : checkPureCCert dprog_163 cprog_163 cf_163 eqR_163 eqI_163 lbl_163 = true := by
  decide +kernel

theorem cert_217 : checkPureCCert dprog_217 cprog_217 cf_217 eqR_217 eqI_217 lbl_217 = true := by
  decide +kernel

theorem cert_385 : checkPureDCert dprog_385 cf_385 = true := by
  decide +kernel

theorem cert_443 : checkPureCCert dprog_443 cprog_443 cf_443 eqR_443 eqI_443 lbl_443 = true := by
  decide +kernel

theorem cert_469 : checkPureCCert dprog_469 cprog_469 cf_469 eqR_469 eqI_469 lbl_469 = true := by
  decide +kernel

theorem cert_473 : checkPureCCert dprog_473 cprog_473 cf_473 eqR_473 eqI_473 lbl_473 = true := by
  decide +kernel

theorem cert_479 : checkPureCCert dprog_479 cprog_479 cf_479 eqR_479 eqI_479 lbl_479 = true := by
  decide +kernel

theorem cert_558 : checkPureCCert dprog_558 cprog_558 cf_558 eqR_558 eqI_558 lbl_558 = true := by
  decide +kernel

theorem cert_630 : checkPureDCert dprog_630 cf_630 = true := by
  decide +kernel

end PureCerts633
