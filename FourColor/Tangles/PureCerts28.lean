import PureTangleKempe
import FastTangleData633

/-! # PureCerts28 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_199 : checkPureCCert cf_199 eqR_199 eqI_199 lbl_199 = true := by
  decide +kernel

theorem cert_399 : checkPureDCert cf_399 = true := by
  decide +kernel

theorem cert_457 : checkPureCCert cf_457 eqR_457 eqI_457 lbl_457 = true := by
  decide +kernel

theorem cert_458 : checkPureCCert cf_458 eqR_458 eqI_458 lbl_458 = true := by
  decide +kernel

theorem cert_459 : checkPureCCert cf_459 eqR_459 eqI_459 lbl_459 = true := by
  decide +kernel

theorem cert_491 : checkPureDCert cf_491 = true := by
  decide +kernel

theorem cert_520 : checkPureCCert cf_520 eqR_520 eqI_520 lbl_520 = true := by
  decide +kernel

theorem cert_525 : checkPureDCert cf_525 = true := by
  decide +kernel

theorem cert_608 : checkPureDCert cf_608 = true := by
  decide +kernel

theorem cert_624 : checkPureCCert cf_624 eqR_624 eqI_624 lbl_624 = true := by
  decide +kernel

theorem cert_628 : checkPureDCert cf_628 = true := by
  decide +kernel

theorem cert_631 : checkPureDCert cf_631 = true := by
  decide +kernel

end PureCerts633
