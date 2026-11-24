import PureTangleKempe
import FastTangleData633

/-!
# PureCerts12 (Tier A, 17 configs, 182 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_7 : checkPureBowtieDCert dict79Exec bword_7 cf_7 = true := by
  decide +kernel

theorem cert_8 : checkPureLinearDCert dict79Exec word_8 cf_8 = true := by
  decide +kernel

theorem cert_14 : checkPureLinearCMCert dict79Exec word_14 ms_14 cf_14 eqR_14 eqI_14 lbl_14 = true := by
  decide +kernel

theorem cert_35 : checkPureLinearCFCert dict79Exec word_35 ms_35 cf_35 eqR_35 eqI_35 lbl_35 = true := by
  decide +kernel

theorem cert_42 : checkPureLinearCFCert dict79Exec word_42 ms_42 cf_42 eqR_42 eqI_42 lbl_42 = true := by
  decide +kernel

theorem cert_46 : checkPureLinearCFCert dict79Exec word_46 ms_46 cf_46 eqR_46 eqI_46 lbl_46 = true := by
  decide +kernel

theorem cert_57 : checkPureLinearCFCert dict79Exec word_57 ms_57 cf_57 eqR_57 eqI_57 lbl_57 = true := by
  decide +kernel

theorem cert_132 : checkPureLinearDCert dict79Exec word_132 cf_132 = true := by
  decide +kernel

theorem cert_241 : checkPureLinearCFCert dict79Exec word_241 ms_241 cf_241 eqR_241 eqI_241 lbl_241 = true := by
  decide +kernel

theorem cert_361 : checkPureLinearCFCert dict79Exec word_361 ms_361 cf_361 eqR_361 eqI_361 lbl_361 = true := by
  decide +kernel

theorem cert_441 : checkPureLinearCFCert dict79Exec word_441 ms_441 cf_441 eqR_441 eqI_441 lbl_441 = true := by
  decide +kernel

theorem cert_464 : checkPureLinearCFCert dict79Exec word_464 ms_464 cf_464 eqR_464 eqI_464 lbl_464 = true := by
  decide +kernel

theorem cert_481 : checkPureLinearDCert dict79Exec word_481 cf_481 = true := by
  decide +kernel

theorem cert_556 : checkPureLinearCFCert dict79Exec word_556 ms_556 cf_556 eqR_556 eqI_556 lbl_556 = true := by
  decide +kernel

theorem cert_575 : checkPureLinearCFCert dict79Exec word_575 ms_575 cf_575 eqR_575 eqI_575 lbl_575 = true := by
  decide +kernel

theorem cert_576 : checkPureLinearDCert dict79Exec word_576 cf_576 = true := by
  decide +kernel

theorem cert_597 : checkPureLinearDCert dict79Exec word_597 cf_597 = true := by
  decide +kernel

end PureCerts633
