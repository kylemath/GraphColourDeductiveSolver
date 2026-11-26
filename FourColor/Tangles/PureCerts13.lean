import PureTangleKempe
import FastTangleData633

/-! # PureCerts13 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_1 : checkPureDCert dprog_1 cf_1 = true := by
  decide +kernel

theorem cert_9 : checkPureDCert dprog_9 cf_9 = true := by
  decide +kernel

theorem cert_19 : checkPureCCert dprog_19 cprog_19 cf_19 eqR_19 eqI_19 lbl_19 = true := by
  decide +kernel

theorem cert_49 : checkPureDCert dprog_49 cf_49 = true := by
  decide +kernel

theorem cert_123 : checkPureCCert dprog_123 cprog_123 cf_123 eqR_123 eqI_123 lbl_123 = true := by
  decide +kernel

theorem cert_124 : checkPureCCert dprog_124 cprog_124 cf_124 eqR_124 eqI_124 lbl_124 = true := by
  decide +kernel

theorem cert_130 : checkPureCCert dprog_130 cprog_130 cf_130 eqR_130 eqI_130 lbl_130 = true := by
  decide +kernel

theorem cert_137 : checkPureCCert dprog_137 cprog_137 cf_137 eqR_137 eqI_137 lbl_137 = true := by
  decide +kernel

theorem cert_140 : checkPureCCert dprog_140 cprog_140 cf_140 eqR_140 eqI_140 lbl_140 = true := by
  decide +kernel

theorem cert_156 : checkPureDCert dprog_156 cf_156 = true := by
  decide +kernel

theorem cert_235 : checkPureDCert dprog_235 cf_235 = true := by
  decide +kernel

theorem cert_244 : checkPureCCert dprog_244 cprog_244 cf_244 eqR_244 eqI_244 lbl_244 = true := by
  decide +kernel

theorem cert_324 : checkPureDCert dprog_324 cf_324 = true := by
  decide +kernel

theorem cert_348 : checkPureDCert dprog_348 cf_348 = true := by
  decide +kernel

theorem cert_483 : checkPureDCert dprog_483 cf_483 = true := by
  decide +kernel

theorem cert_527 : checkPureCCert dprog_527 cprog_527 cf_527 eqR_527 eqI_527 lbl_527 = true := by
  decide +kernel

theorem cert_560 : checkPureDCert dprog_560 cf_560 = true := by
  decide +kernel

end PureCerts633
