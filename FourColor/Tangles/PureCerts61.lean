import PureTangleKempe
import FastTangleData633

/-! # PureCerts61 (4 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_307 : checkPureCCert cf_307 eqR_307 eqI_307 lbl_307 = true := by
  decide +kernel

theorem cert_492 : checkPureCCert cf_492 eqR_492 eqI_492 lbl_492 = true := by
  decide +kernel

theorem cert_505 : checkPureCCert cf_505 eqR_505 eqI_505 lbl_505 = true := by
  decide +kernel

theorem cert_596 : checkPureCCert cf_596 eqR_596 eqI_596 lbl_596 = true := by
  decide +kernel

end PureCerts633
