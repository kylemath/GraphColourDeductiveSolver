import PureTangleKempe
import FastTangleData633

/-! # PureCerts47 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_278 : checkPureDCert cf_278 = true := by
  decide +kernel

theorem cert_301 : checkPureCCert cf_301 eqR_301 eqI_301 lbl_301 = true := by
  decide +kernel

theorem cert_302 : checkPureCCert cf_302 eqR_302 eqI_302 lbl_302 = true := by
  decide +kernel

theorem cert_485 : checkPureCCert cf_485 eqR_485 eqI_485 lbl_485 = true := by
  decide +kernel

theorem cert_554 : checkPureCCert cf_554 eqR_554 eqI_554 lbl_554 = true := by
  decide +kernel

end PureCerts633
