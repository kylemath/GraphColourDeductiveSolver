import PureTangleKempe
import FastTangleData633

/-! # PureCerts56 (4 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_309 : checkPureCCert dprog_309 cprog_309 cf_309 eqR_309 eqI_309 lbl_309 = true := by
  decide +kernel

theorem cert_393 : checkPureCCert dprog_393 cprog_393 cf_393 eqR_393 eqI_393 lbl_393 = true := by
  decide +kernel

theorem cert_497 : checkPureCCert dprog_497 cprog_497 cf_497 eqR_497 eqI_497 lbl_497 = true := by
  decide +kernel

theorem cert_508 : checkPureCCert dprog_508 cprog_508 cf_508 eqR_508 eqI_508 lbl_508 = true := by
  decide +kernel

end PureCerts633
