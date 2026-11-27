import PureTangleKempe
import FastTangleData633

/-! # PureCerts10 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_23 : checkPureDCert cf_23 = true := by
  decide +kernel

theorem cert_36 : checkPureDCert cf_36 = true := by
  decide +kernel

theorem cert_68 : checkPureDCert cf_68 = true := by
  decide +kernel

theorem cert_72 : checkPureCCert cf_72 eqR_72 eqI_72 lbl_72 = true := by
  decide +kernel

theorem cert_77 : checkPureDCert cf_77 = true := by
  decide +kernel

theorem cert_89 : checkPureCCert cf_89 eqR_89 eqI_89 lbl_89 = true := by
  decide +kernel

theorem cert_110 : checkPureDCert cf_110 = true := by
  decide +kernel

theorem cert_114 : checkPureDCert cf_114 = true := by
  decide +kernel

theorem cert_144 : checkPureCCert cf_144 eqR_144 eqI_144 lbl_144 = true := by
  decide +kernel

theorem cert_243 : checkPureDCert cf_243 = true := by
  decide +kernel

theorem cert_336 : checkPureDCert cf_336 = true := by
  decide +kernel

theorem cert_347 : checkPureDCert cf_347 = true := by
  decide +kernel

theorem cert_490 : checkPureDCert cf_490 = true := by
  decide +kernel

theorem cert_555 : checkPureDCert cf_555 = true := by
  decide +kernel

theorem cert_569 : checkPureCCert cf_569 eqR_569 eqI_569 lbl_569 = true := by
  decide +kernel

theorem cert_598 : checkPureCCert cf_598 eqR_598 eqI_598 lbl_598 = true := by
  decide +kernel

theorem cert_609 : checkPureDCert cf_609 = true := by
  decide +kernel

end PureCerts633
