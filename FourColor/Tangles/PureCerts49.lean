import PureTangleKempe
import FastTangleData633

/-! # PureCerts49 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_223 : checkPureDCert cf_223 = true := by
  decide +kernel

theorem cert_236 : checkPureCCert cf_236 eqR_236 eqI_236 lbl_236 = true := by
  decide +kernel

theorem cert_530 : checkPureCCert cf_530 eqR_530 eqI_530 lbl_530 = true := by
  decide +kernel

theorem cert_551 : checkPureCCert cf_551 eqR_551 eqI_551 lbl_551 = true := by
  decide +kernel

theorem cert_617 : checkPureCCert cf_617 eqR_617 eqI_617 lbl_617 = true := by
  decide +kernel

end PureCerts633
