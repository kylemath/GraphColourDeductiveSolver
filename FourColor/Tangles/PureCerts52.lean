import PureTangleKempe
import FastTangleData633

/-! # PureCerts52 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_229 : checkPureCCert dprog_229 cprog_229 cf_229 eqR_229 eqI_229 lbl_229 = true := by
  decide +kernel

theorem cert_239 : checkPureDCert dprog_239 cf_239 = true := by
  decide +kernel

theorem cert_281 : checkPureCCert dprog_281 cprog_281 cf_281 eqR_281 eqI_281 lbl_281 = true := by
  decide +kernel

theorem cert_300 : checkPureCCert dprog_300 cprog_300 cf_300 eqR_300 eqI_300 lbl_300 = true := by
  decide +kernel

theorem cert_618 : checkPureCCert dprog_618 cprog_618 cf_618 eqR_618 eqI_618 lbl_618 = true := by
  decide +kernel

end PureCerts633
