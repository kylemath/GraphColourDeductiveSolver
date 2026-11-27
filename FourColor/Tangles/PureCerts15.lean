import PureTangleKempe
import FastTangleData633

/-! # PureCerts15 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_5 : checkPureDCert cf_5 = true := by
  decide +kernel

theorem cert_113 : checkPureCCert cf_113 eqR_113 eqI_113 lbl_113 = true := by
  decide +kernel

theorem cert_128 : checkPureCCert cf_128 eqR_128 eqI_128 lbl_128 = true := by
  decide +kernel

theorem cert_133 : checkPureDCert cf_133 = true := by
  decide +kernel

theorem cert_334 : checkPureDCert cf_334 = true := by
  decide +kernel

theorem cert_351 : checkPureDCert cf_351 = true := by
  decide +kernel

theorem cert_411 : checkPureCCert cf_411 eqR_411 eqI_411 lbl_411 = true := by
  decide +kernel

theorem cert_420 : checkPureDCert cf_420 = true := by
  decide +kernel

theorem cert_429 : checkPureCCert cf_429 eqR_429 eqI_429 lbl_429 = true := by
  decide +kernel

theorem cert_442 : checkPureCCert cf_442 eqR_442 eqI_442 lbl_442 = true := by
  decide +kernel

theorem cert_462 : checkPureCCert cf_462 eqR_462 eqI_462 lbl_462 = true := by
  decide +kernel

theorem cert_484 : checkPureDCert cf_484 = true := by
  decide +kernel

theorem cert_507 : checkPureCCert cf_507 eqR_507 eqI_507 lbl_507 = true := by
  decide +kernel

theorem cert_568 : checkPureDCert cf_568 = true := by
  decide +kernel

theorem cert_580 : checkPureDCert cf_580 = true := by
  decide +kernel

theorem cert_582 : checkPureDCert cf_582 = true := by
  decide +kernel

end PureCerts633
