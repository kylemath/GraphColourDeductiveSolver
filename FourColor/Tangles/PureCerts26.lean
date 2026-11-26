import PureTangleKempe
import FastTangleData633

/-! # PureCerts26 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_166 : checkPureCCert cf_166 eqR_166 eqI_166 lbl_166 = true := by
  decide +kernel

theorem cert_167 : checkPureDCert cf_167 = true := by
  decide +kernel

theorem cert_183 : checkPureCCert cf_183 eqR_183 eqI_183 lbl_183 = true := by
  decide +kernel

theorem cert_192 : checkPureCCert cf_192 eqR_192 eqI_192 lbl_192 = true := by
  decide +kernel

theorem cert_209 : checkPureCCert cf_209 eqR_209 eqI_209 lbl_209 = true := by
  decide +kernel

theorem cert_211 : checkPureCCert cf_211 eqR_211 eqI_211 lbl_211 = true := by
  decide +kernel

theorem cert_258 : checkPureCCert cf_258 eqR_258 eqI_258 lbl_258 = true := by
  decide +kernel

theorem cert_262 : checkPureCCert cf_262 eqR_262 eqI_262 lbl_262 = true := by
  decide +kernel

theorem cert_511 : checkPureDCert cf_511 = true := by
  decide +kernel

theorem cert_587 : checkPureCCert cf_587 eqR_587 eqI_587 lbl_587 = true := by
  decide +kernel

theorem cert_595 : checkPureCCert cf_595 eqR_595 eqI_595 lbl_595 = true := by
  decide +kernel

theorem cert_615 : checkPureDCert cf_615 = true := by
  decide +kernel

end PureCerts633
