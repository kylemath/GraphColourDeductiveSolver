import PureTangleKempe
import FastTangleData633

/-! # PureCerts10 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_23 : checkPureDCert dprog_23 cf_23 = true := by
  decide +kernel

theorem cert_36 : checkPureDCert dprog_36 cf_36 = true := by
  decide +kernel

theorem cert_68 : checkPureDCert dprog_68 cf_68 = true := by
  decide +kernel

theorem cert_72 : checkPureCCert dprog_72 cprog_72 cf_72 eqR_72 eqI_72 lbl_72 = true := by
  decide +kernel

theorem cert_77 : checkPureDCert dprog_77 cf_77 = true := by
  decide +kernel

theorem cert_89 : checkPureCCert dprog_89 cprog_89 cf_89 eqR_89 eqI_89 lbl_89 = true := by
  decide +kernel

theorem cert_110 : checkPureDCert dprog_110 cf_110 = true := by
  decide +kernel

theorem cert_114 : checkPureDCert dprog_114 cf_114 = true := by
  decide +kernel

theorem cert_144 : checkPureCCert dprog_144 cprog_144 cf_144 eqR_144 eqI_144 lbl_144 = true := by
  decide +kernel

theorem cert_243 : checkPureDCert dprog_243 cf_243 = true := by
  decide +kernel

theorem cert_336 : checkPureDCert dprog_336 cf_336 = true := by
  decide +kernel

theorem cert_347 : checkPureDCert dprog_347 cf_347 = true := by
  decide +kernel

theorem cert_490 : checkPureDCert dprog_490 cf_490 = true := by
  decide +kernel

theorem cert_555 : checkPureDCert dprog_555 cf_555 = true := by
  decide +kernel

theorem cert_569 : checkPureCCert dprog_569 cprog_569 cf_569 eqR_569 eqI_569 lbl_569 = true := by
  decide +kernel

theorem cert_598 : checkPureCCert dprog_598 cprog_598 cf_598 eqR_598 eqI_598 lbl_598 = true := by
  decide +kernel

theorem cert_609 : checkPureDCert dprog_609 cf_609 = true := by
  decide +kernel

end PureCerts633
