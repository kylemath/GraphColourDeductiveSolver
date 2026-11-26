import PureTangleKempe
import FastTangleData633

/-! # PureCerts36 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_109 : checkPureDCert dprog_109 cf_109 = true := by
  decide +kernel

theorem cert_286 : checkPureCCert dprog_286 cprog_286 cf_286 eqR_286 eqI_286 lbl_286 = true := by
  decide +kernel

theorem cert_310 : checkPureCCert dprog_310 cprog_310 cf_310 eqR_310 eqI_310 lbl_310 = true := by
  decide +kernel

theorem cert_495 : checkPureDCert dprog_495 cf_495 = true := by
  decide +kernel

theorem cert_629 : checkPureCCert dprog_629 cprog_629 cf_629 eqR_629 eqI_629 lbl_629 = true := by
  decide +kernel

end PureCerts633
