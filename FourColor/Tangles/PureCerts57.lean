import PureTangleKempe
import FastTangleData633

/-! # PureCerts57 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_216 : checkPureCCert cf_216 eqR_216 eqI_216 lbl_216 = true := by
  decide +kernel

theorem cert_222 : checkPureDCert cf_222 = true := by
  decide +kernel

theorem cert_287 : checkPureCCert cf_287 eqR_287 eqI_287 lbl_287 = true := by
  decide +kernel

theorem cert_501 : checkPureCCert cf_501 eqR_501 eqI_501 lbl_501 = true := by
  decide +kernel

theorem cert_515 : checkPureCCert cf_515 eqR_515 eqI_515 lbl_515 = true := by
  decide +kernel

end PureCerts633
