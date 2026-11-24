import PureTangleKempe
import FastTangleData633

/-!
# PureCerts09 (Tier A, 17 configs, 171 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_2 : checkPureLinearDCert dict79Exec word_2 cf_2 = true := by
  decide +kernel

theorem cert_13 : checkPureLinearDCert dict79Exec word_13 cf_13 = true := by
  decide +kernel

theorem cert_59 : checkPureLinearCFCert dict79Exec word_59 ms_59 cf_59 eqR_59 eqI_59 lbl_59 = true := by
  decide +kernel

theorem cert_79 : checkPureLinearCFCert dict79Exec word_79 ms_79 cf_79 eqR_79 eqI_79 lbl_79 = true := by
  decide +kernel

theorem cert_83 : checkPureLinearDCert dict79Exec word_83 cf_83 = true := by
  decide +kernel

theorem cert_116 : checkPureLinearCFCert dict79Exec word_116 ms_116 cf_116 eqR_116 eqI_116 lbl_116 = true := by
  decide +kernel

theorem cert_125 : checkPureLinearCFCert dict79Exec word_125 ms_125 cf_125 eqR_125 eqI_125 lbl_125 = true := by
  decide +kernel

theorem cert_127 : checkPureLinearCMCert dict79Exec word_127 ms_127 cf_127 eqR_127 eqI_127 lbl_127 = true := by
  decide +kernel

theorem cert_148 : checkPureLinearCFCert dict79Exec word_148 ms_148 cf_148 eqR_148 eqI_148 lbl_148 = true := by
  decide +kernel

theorem cert_340 : checkPureLinearCFCert dict79Exec word_340 ms_340 cf_340 eqR_340 eqI_340 lbl_340 = true := by
  decide +kernel

theorem cert_345 : checkPureLinearCFCert dict79Exec word_345 ms_345 cf_345 eqR_345 eqI_345 lbl_345 = true := by
  decide +kernel

theorem cert_356 : checkPureLinearCMCert dict79Exec word_356 ms_356 cf_356 eqR_356 eqI_356 lbl_356 = true := by
  decide +kernel

theorem cert_366 : checkPureLinearDCert dict79Exec word_366 cf_366 = true := by
  decide +kernel

theorem cert_371 : checkPureLinearCMCert dict79Exec word_371 ms_371 cf_371 eqR_371 eqI_371 lbl_371 = true := by
  decide +kernel

theorem cert_387 : checkPureLinearDCert dict79Exec word_387 cf_387 = true := by
  decide +kernel

theorem cert_434 : checkPureLinearCFCert dict79Exec word_434 ms_434 cf_434 eqR_434 eqI_434 lbl_434 = true := by
  decide +kernel

theorem cert_571 : checkPureLinearDCert dict79Exec word_571 cf_571 = true := by
  decide +kernel

end PureCerts633
