import PureTangleKempe
import FastTangleData633

/-! # PureCerts58 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_221 : checkPureCCert dprog_221 cprog_221 cf_221 eqR_221 eqI_221 lbl_221 = true := by
  decide +kernel

theorem cert_288 : checkPureCCert dprog_288 cprog_288 cf_288 eqR_288 eqI_288 lbl_288 = true := by
  decide +kernel

theorem cert_493 : checkPureDCert dprog_493 cf_493 = true := by
  decide +kernel

theorem cert_512 : checkPureCCert dprog_512 cprog_512 cf_512 eqR_512 eqI_512 lbl_512 = true := by
  decide +kernel

theorem cert_516 : checkPureCCert dprog_516 cprog_516 cf_516 eqR_516 eqI_516 lbl_516 = true := by
  decide +kernel

end PureCerts633
