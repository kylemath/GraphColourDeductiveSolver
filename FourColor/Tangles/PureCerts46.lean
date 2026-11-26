import PureTangleKempe
import FastTangleData633

/-! # PureCerts46 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_224 : checkPureDCert dprog_224 cf_224 = true := by
  decide +kernel

theorem cert_228 : checkPureCCert dprog_228 cprog_228 cf_228 eqR_228 eqI_228 lbl_228 = true := by
  decide +kernel

theorem cert_299 : checkPureCCert dprog_299 cprog_299 cf_299 eqR_299 eqI_299 lbl_299 = true := by
  decide +kernel

theorem cert_533 : checkPureCCert dprog_533 cprog_533 cf_533 eqR_533 eqI_533 lbl_533 = true := by
  decide +kernel

theorem cert_549 : checkPureCCert dprog_549 cprog_549 cf_549 eqR_549 eqI_549 lbl_549 = true := by
  decide +kernel

end PureCerts633
