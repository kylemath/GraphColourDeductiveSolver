import PureTangleKempe
import FastTangleData633

/-! # PureCerts43 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_503 : checkPureCCert dprog_503 cprog_503 cf_503 eqR_503 eqI_503 lbl_503 = true := by
  decide +kernel

theorem cert_518 : checkPureCCert dprog_518 cprog_518 cf_518 eqR_518 eqI_518 lbl_518 = true := by
  decide +kernel

theorem cert_532 : checkPureCCert dprog_532 cprog_532 cf_532 eqR_532 eqI_532 lbl_532 = true := by
  decide +kernel

theorem cert_542 : checkPureCCert dprog_542 cprog_542 cf_542 eqR_542 eqI_542 lbl_542 = true := by
  decide +kernel

theorem cert_548 : checkPureDCert dprog_548 cf_548 = true := by
  decide +kernel

end PureCerts633
