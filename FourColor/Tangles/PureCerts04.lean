import PureTangleKempe
import FastTangleData633

/-! # PureCerts04 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_67 : checkPureDCert dprog_67 cf_67 = true := by
  decide +kernel

theorem cert_69 : checkPureDCert dprog_69 cf_69 = true := by
  decide +kernel

theorem cert_71 : checkPureDCert dprog_71 cf_71 = true := by
  decide +kernel

theorem cert_88 : checkPureCCert dprog_88 cprog_88 cf_88 eqR_88 eqI_88 lbl_88 = true := by
  decide +kernel

theorem cert_111 : checkPureCCert dprog_111 cprog_111 cf_111 eqR_111 eqI_111 lbl_111 = true := by
  decide +kernel

theorem cert_112 : checkPureDCert dprog_112 cf_112 = true := by
  decide +kernel

theorem cert_141 : checkPureCCert dprog_141 cprog_141 cf_141 eqR_141 eqI_141 lbl_141 = true := by
  decide +kernel

theorem cert_154 : checkPureDCert dprog_154 cf_154 = true := by
  decide +kernel

theorem cert_242 : checkPureDCert dprog_242 cf_242 = true := by
  decide +kernel

theorem cert_323 : checkPureDCert dprog_323 cf_323 = true := by
  decide +kernel

theorem cert_331 : checkPureCCert dprog_331 cprog_331 cf_331 eqR_331 eqI_331 lbl_331 = true := by
  decide +kernel

theorem cert_342 : checkPureCCert dprog_342 cprog_342 cf_342 eqR_342 eqI_342 lbl_342 = true := by
  decide +kernel

theorem cert_389 : checkPureDCert dprog_389 cf_389 = true := by
  decide +kernel

theorem cert_424 : checkPureDCert dprog_424 cf_424 = true := by
  decide +kernel

theorem cert_431 : checkPureCCert dprog_431 cprog_431 cf_431 eqR_431 eqI_431 lbl_431 = true := by
  decide +kernel

theorem cert_578 : checkPureCCert dprog_578 cprog_578 cf_578 eqR_578 eqI_578 lbl_578 = true := by
  decide +kernel

theorem cert_590 : checkPureDCert dprog_590 cf_590 = true := by
  decide +kernel

end PureCerts633
