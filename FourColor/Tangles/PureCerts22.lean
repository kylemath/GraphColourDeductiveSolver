import PureTangleKempe
import FastTangleData633

/-! # PureCerts22 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_87 : checkPureDCert dprog_87 cf_87 = true := by
  decide +kernel

theorem cert_160 : checkPureCCert dprog_160 cprog_160 cf_160 eqR_160 eqI_160 lbl_160 = true := by
  decide +kernel

theorem cert_161 : checkPureCCert dprog_161 cprog_161 cf_161 eqR_161 eqI_161 lbl_161 = true := by
  decide +kernel

theorem cert_169 : checkPureCCert dprog_169 cprog_169 cf_169 eqR_169 eqI_169 lbl_169 = true := by
  decide +kernel

theorem cert_189 : checkPureCCert dprog_189 cprog_189 cf_189 eqR_189 eqI_189 lbl_189 = true := by
  decide +kernel

theorem cert_193 : checkPureCCert dprog_193 cprog_193 cf_193 eqR_193 eqI_193 lbl_193 = true := by
  decide +kernel

theorem cert_252 : checkPureCCert dprog_252 cprog_252 cf_252 eqR_252 eqI_252 lbl_252 = true := by
  decide +kernel

theorem cert_263 : checkPureCCert dprog_263 cprog_263 cf_263 eqR_263 eqI_263 lbl_263 = true := by
  decide +kernel

theorem cert_272 : checkPureDCert dprog_272 cf_272 = true := by
  decide +kernel

theorem cert_284 : checkPureCCert dprog_284 cprog_284 cf_284 eqR_284 eqI_284 lbl_284 = true := by
  decide +kernel

theorem cert_448 : checkPureCCert dprog_448 cprog_448 cf_448 eqR_448 eqI_448 lbl_448 = true := by
  decide +kernel

theorem cert_536 : checkPureDCert dprog_536 cf_536 = true := by
  decide +kernel

end PureCerts633
