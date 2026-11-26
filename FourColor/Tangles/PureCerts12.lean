import PureTangleKempe
import FastTangleData633

/-! # PureCerts12 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_7 : checkPureDCert cf_7 = true := by
  decide +kernel

theorem cert_8 : checkPureDCert cf_8 = true := by
  decide +kernel

theorem cert_14 : checkPureCCert cf_14 eqR_14 eqI_14 lbl_14 = true := by
  decide +kernel

theorem cert_35 : checkPureCCert cf_35 eqR_35 eqI_35 lbl_35 = true := by
  decide +kernel

theorem cert_42 : checkPureCCert cf_42 eqR_42 eqI_42 lbl_42 = true := by
  decide +kernel

theorem cert_46 : checkPureCCert cf_46 eqR_46 eqI_46 lbl_46 = true := by
  decide +kernel

theorem cert_57 : checkPureCCert cf_57 eqR_57 eqI_57 lbl_57 = true := by
  decide +kernel

theorem cert_132 : checkPureDCert cf_132 = true := by
  decide +kernel

theorem cert_241 : checkPureCCert cf_241 eqR_241 eqI_241 lbl_241 = true := by
  decide +kernel

theorem cert_361 : checkPureCCert cf_361 eqR_361 eqI_361 lbl_361 = true := by
  decide +kernel

theorem cert_441 : checkPureCCert cf_441 eqR_441 eqI_441 lbl_441 = true := by
  decide +kernel

theorem cert_464 : checkPureCCert cf_464 eqR_464 eqI_464 lbl_464 = true := by
  decide +kernel

theorem cert_481 : checkPureDCert cf_481 = true := by
  decide +kernel

theorem cert_556 : checkPureCCert cf_556 eqR_556 eqI_556 lbl_556 = true := by
  decide +kernel

theorem cert_575 : checkPureCCert cf_575 eqR_575 eqI_575 lbl_575 = true := by
  decide +kernel

theorem cert_576 : checkPureDCert cf_576 = true := by
  decide +kernel

theorem cert_597 : checkPureDCert cf_597 = true := by
  decide +kernel

end PureCerts633
