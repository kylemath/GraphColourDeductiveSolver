import PureTangleKempe
import FastTangleData633

/-!
# PureCerts61 (Tier C, 4 configs, 73 total Kempe rounds, zero-snapshot)
-/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_307 : checkPureLinearCFCert dict79Exec word_307 ms_307 cf_307 eqR_307 eqI_307 lbl_307 = true := by
  decide +kernel

theorem cert_492 : checkPureLinearCFCert dict79Exec word_492 ms_492 cf_492 eqR_492 eqI_492 lbl_492 = true := by
  decide +kernel

theorem cert_505 : checkPureLinearCFCert dict79Exec word_505 ms_505 cf_505 eqR_505 eqI_505 lbl_505 = true := by
  decide +kernel

theorem cert_596 : checkPureLinearCFCert dict79Exec word_596 ms_596 cf_596 eqR_596 eqI_596 lbl_596 = true := by
  decide +kernel

end PureCerts633
