import PureTangleKempe
import FastTangleData633

/-!
# PureCerts52 (Tier C, 5 configs, 82 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_229 : checkPureLinearCFCert dict79Exec word_229 ms_229 cf_229 eqR_229 eqI_229 lbl_229 = true := by
  decide +kernel

theorem cert_239 : checkPureLinearDCert dict79Exec word_239 cf_239 = true := by
  decide +kernel

theorem cert_281 : checkPureLinearCFCert dict79Exec word_281 ms_281 cf_281 eqR_281 eqI_281 lbl_281 = true := by
  decide +kernel

theorem cert_300 : checkPureLinearCFCert dict79Exec word_300 ms_300 cf_300 eqR_300 eqI_300 lbl_300 = true := by
  decide +kernel

theorem cert_618 : checkPureLinearCFCert dict79Exec word_618 ms_618 cf_618 eqR_618 eqI_618 lbl_618 = true := by
  decide +kernel

end PureCerts633
