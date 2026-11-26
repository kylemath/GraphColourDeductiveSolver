import PureTangleKempe
import FastTangleData633

/-! # PureCerts32 (12 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_255 : checkPureCCert cf_255 eqR_255 eqI_255 lbl_255 = true := by
  decide +kernel

theorem cert_265 : checkPureCCert cf_265 eqR_265 eqI_265 lbl_265 = true := by
  decide +kernel

theorem cert_267 : checkPureCCert cf_267 eqR_267 eqI_267 lbl_267 = true := by
  decide +kernel

theorem cert_271 : checkPureDCert cf_271 = true := by
  decide +kernel

theorem cert_378 : checkPureCCert cf_378 eqR_378 eqI_378 lbl_378 = true := by
  decide +kernel

theorem cert_436 : checkPureCCert cf_436 eqR_436 eqI_436 lbl_436 = true := by
  decide +kernel

theorem cert_439 : checkPureCCert cf_439 eqR_439 eqI_439 lbl_439 = true := by
  decide +kernel

theorem cert_466 : checkPureCCert cf_466 eqR_466 eqI_466 lbl_466 = true := by
  decide +kernel

theorem cert_467 : checkPureCCert cf_467 eqR_467 eqI_467 lbl_467 = true := by
  decide +kernel

theorem cert_565 : checkPureDCert cf_565 = true := by
  decide +kernel

theorem cert_586 : checkPureCCert cf_586 eqR_586 eqI_586 lbl_586 = true := by
  decide +kernel

theorem cert_593 : checkPureDCert cf_593 = true := by
  decide +kernel

end PureCerts633
