import PureTangleKempe
import FastTangleData633

/-! # PureCerts17 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_16 : checkPureDCert dprog_16 cf_16 = true := by
  decide +kernel

theorem cert_44 : checkPureDCert dprog_44 cf_44 = true := by
  decide +kernel

theorem cert_53 : checkPureCCert dprog_53 cprog_53 cf_53 eqR_53 eqI_53 lbl_53 = true := by
  decide +kernel

theorem cert_70 : checkPureDCert dprog_70 cf_70 = true := by
  decide +kernel

theorem cert_73 : checkPureCCert dprog_73 cprog_73 cf_73 eqR_73 eqI_73 lbl_73 = true := by
  decide +kernel

theorem cert_78 : checkPureDCert dprog_78 cf_78 = true := by
  decide +kernel

theorem cert_91 : checkPureDCert dprog_91 cf_91 = true := by
  decide +kernel

theorem cert_115 : checkPureCCert dprog_115 cprog_115 cf_115 eqR_115 eqI_115 lbl_115 = true := by
  decide +kernel

theorem cert_201 : checkPureDCert dprog_201 cf_201 = true := by
  decide +kernel

theorem cert_350 : checkPureDCert dprog_350 cf_350 = true := by
  decide +kernel

theorem cert_352 : checkPureCCert dprog_352 cprog_352 cf_352 eqR_352 eqI_352 lbl_352 = true := by
  decide +kernel

theorem cert_355 : checkPureCCert dprog_355 cprog_355 cf_355 eqR_355 eqI_355 lbl_355 = true := by
  decide +kernel

theorem cert_401 : checkPureDCert dprog_401 cf_401 = true := by
  decide +kernel

theorem cert_599 : checkPureDCert dprog_599 cf_599 = true := by
  decide +kernel

theorem cert_605 : checkPureDCert dprog_605 cf_605 = true := by
  decide +kernel

theorem cert_632 : checkPureDCert dprog_632 cf_632 = true := by
  decide +kernel

end PureCerts633
