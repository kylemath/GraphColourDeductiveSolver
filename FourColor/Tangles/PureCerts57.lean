import PureTangleKempe
import FastTangleData633

/-! # PureCerts57 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_216 : checkPureCCert dprog_216 cprog_216 cf_216 eqR_216 eqI_216 lbl_216 = true := by
  decide +kernel

theorem cert_222 : checkPureDCert dprog_222 cf_222 = true := by
  decide +kernel

theorem cert_287 : checkPureCCert dprog_287 cprog_287 cf_287 eqR_287 eqI_287 lbl_287 = true := by
  decide +kernel

theorem cert_501 : checkPureCCert dprog_501 cprog_501 cf_501 eqR_501 eqI_501 lbl_501 = true := by
  decide +kernel

theorem cert_515 : checkPureCCert dprog_515 cprog_515 cf_515 eqR_515 eqI_515 lbl_515 = true := by
  decide +kernel

end PureCerts633
