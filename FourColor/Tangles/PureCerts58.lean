import PureTangleKempe
import FastTangleData633

/-!
# PureCerts58 (Tier C, 5 configs, 81 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_221 : checkPureLinearCFCert dict79Exec word_221 ms_221 cf_221 eqR_221 eqI_221 lbl_221 = true := by
  decide +kernel

theorem cert_288 : checkPureLinearCFCert dict79Exec word_288 ms_288 cf_288 eqR_288 eqI_288 lbl_288 = true := by
  decide +kernel

theorem cert_493 : checkPureLinearDCert dict79Exec word_493 cf_493 = true := by
  decide +kernel

theorem cert_512 : checkPureLinearCFCert dict79Exec word_512 ms_512 cf_512 eqR_512 eqI_512 lbl_512 = true := by
  decide +kernel

theorem cert_516 : checkPureLinearCFCert dict79Exec word_516 ms_516 cf_516 eqR_516 eqI_516 lbl_516 = true := by
  decide +kernel

end PureCerts633
