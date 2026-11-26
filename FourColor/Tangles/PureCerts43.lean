import PureTangleKempe
import FastTangleData633

/-! # PureCerts43 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_503 : checkPureCCert cf_503 eqR_503 eqI_503 lbl_503 = true := by
  decide +kernel

theorem cert_518 : checkPureCCert cf_518 eqR_518 eqI_518 lbl_518 = true := by
  decide +kernel

theorem cert_532 : checkPureCCert cf_532 eqR_532 eqI_532 lbl_532 = true := by
  decide +kernel

theorem cert_542 : checkPureCCert cf_542 eqR_542 eqI_542 lbl_542 = true := by
  decide +kernel

theorem cert_548 : checkPureDCert cf_548 = true := by
  decide +kernel

end PureCerts633
