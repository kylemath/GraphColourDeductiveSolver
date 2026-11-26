import PureTangleKempe
import FastTangleData633

/-! # PureCerts55 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_269 : checkPureCCert cf_269 eqR_269 eqI_269 lbl_269 = true := by
  decide +kernel

theorem cert_318 : checkPureCCert cf_318 eqR_318 eqI_318 lbl_318 = true := by
  decide +kernel

theorem cert_489 : checkPureCCert cf_489 eqR_489 eqI_489 lbl_489 = true := by
  decide +kernel

theorem cert_552 : checkPureDCert cf_552 = true := by
  decide +kernel

theorem cert_562 : checkPureCCert cf_562 eqR_562 eqI_562 lbl_562 = true := by
  decide +kernel

end PureCerts633
