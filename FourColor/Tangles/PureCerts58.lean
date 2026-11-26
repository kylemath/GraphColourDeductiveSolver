import PureTangleKempe
import FastTangleData633

/-! # PureCerts58 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_221 : checkPureCCert cf_221 eqR_221 eqI_221 lbl_221 = true := by
  decide +kernel

theorem cert_288 : checkPureCCert cf_288 eqR_288 eqI_288 lbl_288 = true := by
  decide +kernel

theorem cert_493 : checkPureDCert cf_493 = true := by
  decide +kernel

theorem cert_512 : checkPureCCert cf_512 eqR_512 eqI_512 lbl_512 = true := by
  decide +kernel

theorem cert_516 : checkPureCCert cf_516 eqR_516 eqI_516 lbl_516 = true := by
  decide +kernel

end PureCerts633
