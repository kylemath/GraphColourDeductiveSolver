import PureTangleKempe
import FastTangleData633

/-! # PureCerts26 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_166 : checkPureCCert dprog_166 cprog_166 cf_166 eqR_166 eqI_166 lbl_166 = true := by
  decide +kernel

theorem cert_167 : checkPureDCert dprog_167 cf_167 = true := by
  decide +kernel

theorem cert_183 : checkPureCCert dprog_183 cprog_183 cf_183 eqR_183 eqI_183 lbl_183 = true := by
  decide +kernel

theorem cert_192 : checkPureCCert dprog_192 cprog_192 cf_192 eqR_192 eqI_192 lbl_192 = true := by
  decide +kernel

theorem cert_209 : checkPureCCert dprog_209 cprog_209 cf_209 eqR_209 eqI_209 lbl_209 = true := by
  decide +kernel

theorem cert_211 : checkPureCCert dprog_211 cprog_211 cf_211 eqR_211 eqI_211 lbl_211 = true := by
  decide +kernel

theorem cert_258 : checkPureCCert dprog_258 cprog_258 cf_258 eqR_258 eqI_258 lbl_258 = true := by
  decide +kernel

theorem cert_262 : checkPureCCert dprog_262 cprog_262 cf_262 eqR_262 eqI_262 lbl_262 = true := by
  decide +kernel

theorem cert_511 : checkPureDCert dprog_511 cf_511 = true := by
  decide +kernel

theorem cert_587 : checkPureCCert dprog_587 cprog_587 cf_587 eqR_587 eqI_587 lbl_587 = true := by
  decide +kernel

theorem cert_595 : checkPureCCert dprog_595 cprog_595 cf_595 eqR_595 eqI_595 lbl_595 = true := by
  decide +kernel

theorem cert_615 : checkPureDCert dprog_615 cf_615 = true := by
  decide +kernel

end PureCerts633
