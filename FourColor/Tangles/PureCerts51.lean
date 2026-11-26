import PureTangleKempe
import FastTangleData633

/-! # PureCerts51 (5 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_227 : checkPureCCert dprog_227 cprog_227 cf_227 eqR_227 eqI_227 lbl_227 = true := by
  decide +kernel

theorem cert_234 : checkPureCCert dprog_234 cprog_234 cf_234 eqR_234 eqI_234 lbl_234 = true := by
  decide +kernel

theorem cert_238 : checkPureDCert dprog_238 cf_238 = true := by
  decide +kernel

theorem cert_296 : checkPureCCert dprog_296 cprog_296 cf_296 eqR_296 eqI_296 lbl_296 = true := by
  decide +kernel

theorem cert_614 : checkPureCCert dprog_614 cprog_614 cf_614 eqR_614 eqI_614 lbl_614 = true := by
  decide +kernel

end PureCerts633
