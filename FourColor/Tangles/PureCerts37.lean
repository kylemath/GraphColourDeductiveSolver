import PureTangleKempe
import FastTangleData633

/-! # PureCerts37 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_202 : checkPureCCert dprog_202 cprog_202 cf_202 eqR_202 eqI_202 lbl_202 = true := by
  decide +kernel

theorem cert_279 : checkPureDCert dprog_279 cf_279 = true := by
  decide +kernel

theorem cert_499 : checkPureCCert dprog_499 cprog_499 cf_499 eqR_499 eqI_499 lbl_499 = true := by
  decide +kernel

theorem cert_502 : checkPureCCert dprog_502 cprog_502 cf_502 eqR_502 eqI_502 lbl_502 = true := by
  decide +kernel

theorem cert_545 : checkPureDCert dprog_545 cf_545 = true := by
  decide +kernel

end PureCerts633
