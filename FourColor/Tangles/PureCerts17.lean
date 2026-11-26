import PureTangleKempe
import FastTangleData633

/-! # PureCerts17 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_16 : checkPureDCert cf_16 = true := by
  decide +kernel

theorem cert_44 : checkPureDCert cf_44 = true := by
  decide +kernel

theorem cert_53 : checkPureCCert cf_53 eqR_53 eqI_53 lbl_53 = true := by
  decide +kernel

theorem cert_70 : checkPureDCert cf_70 = true := by
  decide +kernel

theorem cert_73 : checkPureCCert cf_73 eqR_73 eqI_73 lbl_73 = true := by
  decide +kernel

theorem cert_78 : checkPureDCert cf_78 = true := by
  decide +kernel

theorem cert_91 : checkPureDCert cf_91 = true := by
  decide +kernel

theorem cert_115 : checkPureCCert cf_115 eqR_115 eqI_115 lbl_115 = true := by
  decide +kernel

theorem cert_201 : checkPureDCert cf_201 = true := by
  decide +kernel

theorem cert_350 : checkPureDCert cf_350 = true := by
  decide +kernel

theorem cert_352 : checkPureCCert cf_352 eqR_352 eqI_352 lbl_352 = true := by
  decide +kernel

theorem cert_355 : checkPureCCert cf_355 eqR_355 eqI_355 lbl_355 = true := by
  decide +kernel

theorem cert_401 : checkPureDCert cf_401 = true := by
  decide +kernel

theorem cert_599 : checkPureDCert cf_599 = true := by
  decide +kernel

theorem cert_605 : checkPureDCert cf_605 = true := by
  decide +kernel

theorem cert_632 : checkPureDCert cf_632 = true := by
  decide +kernel

end PureCerts633
