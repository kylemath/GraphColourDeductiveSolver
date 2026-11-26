import PureTangleKempe
import FastTangleData633

/-! # PureCerts00 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_20 : checkPureDCert dprog_20 cf_20 = true := by
  decide +kernel

theorem cert_26 : checkPureDCert dprog_26 cf_26 = true := by
  decide +kernel

theorem cert_61 : checkPureCCert dprog_61 cprog_61 cf_61 eqR_61 eqI_61 lbl_61 = true := by
  decide +kernel

theorem cert_117 : checkPureDCert dprog_117 cf_117 = true := by
  decide +kernel

theorem cert_121 : checkPureCCert dprog_121 cprog_121 cf_121 eqR_121 eqI_121 lbl_121 = true := by
  decide +kernel

theorem cert_178 : checkPureCCert dprog_178 cprog_178 cf_178 eqR_178 eqI_178 lbl_178 = true := by
  decide +kernel

theorem cert_326 : checkPureCCert dprog_326 cprog_326 cf_326 eqR_326 eqI_326 lbl_326 = true := by
  decide +kernel

theorem cert_333 : checkPureCCert dprog_333 cprog_333 cf_333 eqR_333 eqI_333 lbl_333 = true := by
  decide +kernel

theorem cert_335 : checkPureCCert dprog_335 cprog_335 cf_335 eqR_335 eqI_335 lbl_335 = true := by
  decide +kernel

theorem cert_343 : checkPureDCert dprog_343 cf_343 = true := by
  decide +kernel

theorem cert_353 : checkPureCCert dprog_353 cprog_353 cf_353 eqR_353 eqI_353 lbl_353 = true := by
  decide +kernel

theorem cert_357 : checkPureCCert dprog_357 cprog_357 cf_357 eqR_357 eqI_357 lbl_357 = true := by
  decide +kernel

theorem cert_363 : checkPureDCert dprog_363 cf_363 = true := by
  decide +kernel

theorem cert_403 : checkPureCCert dprog_403 cprog_403 cf_403 eqR_403 eqI_403 lbl_403 = true := by
  decide +kernel

theorem cert_407 : checkPureDCert dprog_407 cf_407 = true := by
  decide +kernel

theorem cert_425 : checkPureCCert dprog_425 cprog_425 cf_425 eqR_425 eqI_425 lbl_425 = true := by
  decide +kernel

theorem cert_610 : checkPureDCert dprog_610 cf_610 = true := by
  decide +kernel

end PureCerts633
