import PureTangleKempe
import FastTangleData633

/-! # PureCerts19 (13 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_106 : checkPureDCert dprog_106 cf_106 = true := by
  decide +kernel

theorem cert_259 : checkPureCCert dprog_259 cprog_259 cf_259 eqR_259 eqI_259 lbl_259 = true := by
  decide +kernel

theorem cert_268 : checkPureCCert dprog_268 cprog_268 cf_268 eqR_268 eqI_268 lbl_268 = true := by
  decide +kernel

theorem cert_270 : checkPureCCert dprog_270 cprog_270 cf_270 eqR_270 eqI_270 lbl_270 = true := by
  decide +kernel

theorem cert_273 : checkPureDCert dprog_273 cf_273 = true := by
  decide +kernel

theorem cert_446 : checkPureCCert dprog_446 cprog_446 cf_446 eqR_446 eqI_446 lbl_446 = true := by
  decide +kernel

theorem cert_477 : checkPureCCert dprog_477 cprog_477 cf_477 eqR_477 eqI_477 lbl_477 = true := by
  decide +kernel

theorem cert_480 : checkPureCCert dprog_480 cprog_480 cf_480 eqR_480 eqI_480 lbl_480 = true := by
  decide +kernel

theorem cert_517 : checkPureDCert dprog_517 cf_517 = true := by
  decide +kernel

theorem cert_588 : checkPureCCert dprog_588 cprog_588 cf_588 eqR_588 eqI_588 lbl_588 = true := by
  decide +kernel

theorem cert_592 : checkPureCCert dprog_592 cprog_592 cf_592 eqR_592 eqI_592 lbl_592 = true := by
  decide +kernel

theorem cert_602 : checkPureCCert dprog_602 cprog_602 cf_602 eqR_602 eqI_602 lbl_602 = true := by
  decide +kernel

theorem cert_604 : checkPureDCert dprog_604 cf_604 = true := by
  decide +kernel

end PureCerts633
