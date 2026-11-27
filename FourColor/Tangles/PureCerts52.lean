import PureTangleKempe
import FastTangleData633

/-! # PureCerts52 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_229 : checkPureCCert cf_229 eqR_229 eqI_229 lbl_229 = true := by
  decide +kernel

theorem cert_239 : checkPureDCert cf_239 = true := by
  decide +kernel

theorem cert_281 : checkPureCCert cf_281 eqR_281 eqI_281 lbl_281 = true := by
  decide +kernel

theorem cert_300 : checkPureCCert cf_300 eqR_300 eqI_300 lbl_300 = true := by
  decide +kernel

theorem cert_618 : checkPureCCert cf_618 eqR_618 eqI_618 lbl_618 = true := by
  decide +kernel

end PureCerts633
