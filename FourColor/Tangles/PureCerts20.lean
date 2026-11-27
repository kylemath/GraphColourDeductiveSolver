import PureTangleKempe
import FastTangleData633

/-! # PureCerts20 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_82 : checkPureCCert cf_82 eqR_82 eqI_82 lbl_82 = true := by
  decide +kernel

theorem cert_107 : checkPureDCert cf_107 = true := by
  decide +kernel

theorem cert_151 : checkPureCCert cf_151 eqR_151 eqI_151 lbl_151 = true := by
  decide +kernel

theorem cert_163 : checkPureCCert cf_163 eqR_163 eqI_163 lbl_163 = true := by
  decide +kernel

theorem cert_217 : checkPureCCert cf_217 eqR_217 eqI_217 lbl_217 = true := by
  decide +kernel

theorem cert_385 : checkPureDCert cf_385 = true := by
  decide +kernel

theorem cert_443 : checkPureCCert cf_443 eqR_443 eqI_443 lbl_443 = true := by
  decide +kernel

theorem cert_469 : checkPureCCert cf_469 eqR_469 eqI_469 lbl_469 = true := by
  decide +kernel

theorem cert_473 : checkPureCCert cf_473 eqR_473 eqI_473 lbl_473 = true := by
  decide +kernel

theorem cert_479 : checkPureCCert cf_479 eqR_479 eqI_479 lbl_479 = true := by
  decide +kernel

theorem cert_558 : checkPureCCert cf_558 eqR_558 eqI_558 lbl_558 = true := by
  decide +kernel

theorem cert_630 : checkPureDCert cf_630 = true := by
  decide +kernel

end PureCerts633
