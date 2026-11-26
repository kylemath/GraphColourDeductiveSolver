import PureTangleKempe
import FastTangleData633

/-! # PureCerts28 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_199 : checkPureCCert dprog_199 cprog_199 cf_199 eqR_199 eqI_199 lbl_199 = true := by
  decide +kernel

theorem cert_399 : checkPureDCert dprog_399 cf_399 = true := by
  decide +kernel

theorem cert_457 : checkPureCCert dprog_457 cprog_457 cf_457 eqR_457 eqI_457 lbl_457 = true := by
  decide +kernel

theorem cert_458 : checkPureCCert dprog_458 cprog_458 cf_458 eqR_458 eqI_458 lbl_458 = true := by
  decide +kernel

theorem cert_459 : checkPureCCert dprog_459 cprog_459 cf_459 eqR_459 eqI_459 lbl_459 = true := by
  decide +kernel

theorem cert_491 : checkPureDCert dprog_491 cf_491 = true := by
  decide +kernel

theorem cert_520 : checkPureCCert dprog_520 cprog_520 cf_520 eqR_520 eqI_520 lbl_520 = true := by
  decide +kernel

theorem cert_525 : checkPureDCert dprog_525 cf_525 = true := by
  decide +kernel

theorem cert_608 : checkPureDCert dprog_608 cf_608 = true := by
  decide +kernel

theorem cert_624 : checkPureCCert dprog_624 cprog_624 cf_624 eqR_624 eqI_624 lbl_624 = true := by
  decide +kernel

theorem cert_628 : checkPureDCert dprog_628 cf_628 = true := by
  decide +kernel

theorem cert_631 : checkPureDCert dprog_631 cf_631 = true := by
  decide +kernel

end PureCerts633
