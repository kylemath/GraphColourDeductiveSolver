import PureTangleKempe
import FastTangleData633

/-! # PureCerts62 (4 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_232 : checkPureCCert cf_232 eqR_232 eqI_232 lbl_232 = true := by
  decide +kernel

theorem cert_291 : checkPureCCert cf_291 eqR_291 eqI_291 lbl_291 = true := by
  decide +kernel

theorem cert_494 : checkPureDCert cf_494 = true := by
  decide +kernel

theorem cert_613 : checkPureCCert cf_613 eqR_613 eqI_613 lbl_613 = true := by
  decide +kernel

end PureCerts633
