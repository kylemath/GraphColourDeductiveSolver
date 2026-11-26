import PureTangleKempe
import FastTangleData633

/-! # PureCerts09 (17 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_2 : checkPureDCert cf_2 = true := by
  decide +kernel

theorem cert_13 : checkPureDCert cf_13 = true := by
  decide +kernel

theorem cert_59 : checkPureCCert cf_59 eqR_59 eqI_59 lbl_59 = true := by
  decide +kernel

theorem cert_79 : checkPureCCert cf_79 eqR_79 eqI_79 lbl_79 = true := by
  decide +kernel

theorem cert_83 : checkPureDCert cf_83 = true := by
  decide +kernel

theorem cert_116 : checkPureCCert cf_116 eqR_116 eqI_116 lbl_116 = true := by
  decide +kernel

theorem cert_125 : checkPureCCert cf_125 eqR_125 eqI_125 lbl_125 = true := by
  decide +kernel

theorem cert_127 : checkPureCCert cf_127 eqR_127 eqI_127 lbl_127 = true := by
  decide +kernel

theorem cert_148 : checkPureCCert cf_148 eqR_148 eqI_148 lbl_148 = true := by
  decide +kernel

theorem cert_340 : checkPureCCert cf_340 eqR_340 eqI_340 lbl_340 = true := by
  decide +kernel

theorem cert_345 : checkPureCCert cf_345 eqR_345 eqI_345 lbl_345 = true := by
  decide +kernel

theorem cert_356 : checkPureCCert cf_356 eqR_356 eqI_356 lbl_356 = true := by
  decide +kernel

theorem cert_366 : checkPureDCert cf_366 = true := by
  decide +kernel

theorem cert_371 : checkPureCCert cf_371 eqR_371 eqI_371 lbl_371 = true := by
  decide +kernel

theorem cert_387 : checkPureDCert cf_387 = true := by
  decide +kernel

theorem cert_434 : checkPureCCert cf_434 eqR_434 eqI_434 lbl_434 = true := by
  decide +kernel

theorem cert_571 : checkPureDCert cf_571 = true := by
  decide +kernel

end PureCerts633
