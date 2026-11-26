import PureTangleKempe
import FastTangleData633

/-! # PureCerts09 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_2 : checkPureDCert dprog_2 cf_2 = true := by
  decide +kernel

theorem cert_13 : checkPureDCert dprog_13 cf_13 = true := by
  decide +kernel

theorem cert_59 : checkPureCCert dprog_59 cprog_59 cf_59 eqR_59 eqI_59 lbl_59 = true := by
  decide +kernel

theorem cert_79 : checkPureCCert dprog_79 cprog_79 cf_79 eqR_79 eqI_79 lbl_79 = true := by
  decide +kernel

theorem cert_83 : checkPureDCert dprog_83 cf_83 = true := by
  decide +kernel

theorem cert_116 : checkPureCCert dprog_116 cprog_116 cf_116 eqR_116 eqI_116 lbl_116 = true := by
  decide +kernel

theorem cert_125 : checkPureCCert dprog_125 cprog_125 cf_125 eqR_125 eqI_125 lbl_125 = true := by
  decide +kernel

theorem cert_127 : checkPureCCert dprog_127 cprog_127 cf_127 eqR_127 eqI_127 lbl_127 = true := by
  decide +kernel

theorem cert_148 : checkPureCCert dprog_148 cprog_148 cf_148 eqR_148 eqI_148 lbl_148 = true := by
  decide +kernel

theorem cert_340 : checkPureCCert dprog_340 cprog_340 cf_340 eqR_340 eqI_340 lbl_340 = true := by
  decide +kernel

theorem cert_345 : checkPureCCert dprog_345 cprog_345 cf_345 eqR_345 eqI_345 lbl_345 = true := by
  decide +kernel

theorem cert_356 : checkPureCCert dprog_356 cprog_356 cf_356 eqR_356 eqI_356 lbl_356 = true := by
  decide +kernel

theorem cert_366 : checkPureDCert dprog_366 cf_366 = true := by
  decide +kernel

theorem cert_371 : checkPureCCert dprog_371 cprog_371 cf_371 eqR_371 eqI_371 lbl_371 = true := by
  decide +kernel

theorem cert_387 : checkPureDCert dprog_387 cf_387 = true := by
  decide +kernel

theorem cert_434 : checkPureCCert dprog_434 cprog_434 cf_434 eqR_434 eqI_434 lbl_434 = true := by
  decide +kernel

theorem cert_571 : checkPureDCert dprog_571 cf_571 = true := by
  decide +kernel

end PureCerts633
