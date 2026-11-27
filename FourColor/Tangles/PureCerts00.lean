import PureTangleKempe
import FastTangleData633

/-! # PureCerts00 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_20 : checkPureDCert cf_20 = true := by
  decide +kernel

theorem cert_26 : checkPureDCert cf_26 = true := by
  decide +kernel

theorem cert_61 : checkPureCCert cf_61 eqR_61 eqI_61 lbl_61 = true := by
  decide +kernel

theorem cert_117 : checkPureDCert cf_117 = true := by
  decide +kernel

theorem cert_121 : checkPureCCert cf_121 eqR_121 eqI_121 lbl_121 = true := by
  decide +kernel

theorem cert_178 : checkPureCCert cf_178 eqR_178 eqI_178 lbl_178 = true := by
  decide +kernel

theorem cert_326 : checkPureCCert cf_326 eqR_326 eqI_326 lbl_326 = true := by
  decide +kernel

theorem cert_333 : checkPureCCert cf_333 eqR_333 eqI_333 lbl_333 = true := by
  decide +kernel

theorem cert_335 : checkPureCCert cf_335 eqR_335 eqI_335 lbl_335 = true := by
  decide +kernel

theorem cert_343 : checkPureDCert cf_343 = true := by
  decide +kernel

theorem cert_353 : checkPureCCert cf_353 eqR_353 eqI_353 lbl_353 = true := by
  decide +kernel

theorem cert_357 : checkPureCCert cf_357 eqR_357 eqI_357 lbl_357 = true := by
  decide +kernel

theorem cert_363 : checkPureDCert cf_363 = true := by
  decide +kernel

theorem cert_403 : checkPureCCert cf_403 eqR_403 eqI_403 lbl_403 = true := by
  decide +kernel

theorem cert_407 : checkPureDCert cf_407 = true := by
  decide +kernel

theorem cert_425 : checkPureCCert cf_425 eqR_425 eqI_425 lbl_425 = true := by
  decide +kernel

theorem cert_610 : checkPureDCert cf_610 = true := by
  decide +kernel

end PureCerts633
