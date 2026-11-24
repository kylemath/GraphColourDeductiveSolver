import PureTangleKempe
import FastTangleData633

/-!
# PureCerts51 (Tier C, 5 configs, 82 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_227 : checkPureLinearCFCert dict79Exec word_227 ms_227 cf_227 eqR_227 eqI_227 lbl_227 = true := by
  decide +kernel

theorem cert_234 : checkPureLinearCFCert dict79Exec word_234 ms_234 cf_234 eqR_234 eqI_234 lbl_234 = true := by
  decide +kernel

theorem cert_238 : checkPureLinearDCert dict79Exec word_238 cf_238 = true := by
  decide +kernel

theorem cert_296 : checkPureLinearCFCert dict79Exec word_296 ms_296 cf_296 eqR_296 eqI_296 lbl_296 = true := by
  decide +kernel

theorem cert_614 : checkPureLinearCMCert dict79Exec word_614 ms_614 cf_614 eqR_614 eqI_614 lbl_614 = true := by
  decide +kernel

end PureCerts633
