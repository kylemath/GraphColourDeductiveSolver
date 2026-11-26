import PureTangleKempe
import FastTangleData633

/-! # PureCerts16 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_10 : checkPureCCert cf_10 eqR_10 eqI_10 lbl_10 = true := by
  decide +kernel

theorem cert_48 : checkPureCCert cf_48 eqR_48 eqI_48 lbl_48 = true := by
  decide +kernel

theorem cert_65 : checkPureCCert cf_65 eqR_65 eqI_65 lbl_65 = true := by
  decide +kernel

theorem cert_74 : checkPureCCert cf_74 eqR_74 eqI_74 lbl_74 = true := by
  decide +kernel

theorem cert_75 : checkPureDCert cf_75 = true := by
  decide +kernel

theorem cert_93 : checkPureDCert cf_93 = true := by
  decide +kernel

theorem cert_119 : checkPureDCert cf_119 = true := by
  decide +kernel

theorem cert_135 : checkPureCCert cf_135 eqR_135 eqI_135 lbl_135 = true := by
  decide +kernel

theorem cert_146 : checkPureDCert cf_146 = true := by
  decide +kernel

theorem cert_173 : checkPureDCert cf_173 = true := by
  decide +kernel

theorem cert_175 : checkPureDCert cf_175 = true := by
  decide +kernel

theorem cert_247 : checkPureDCert cf_247 = true := by
  decide +kernel

theorem cert_337 : checkPureDCert cf_337 = true := by
  decide +kernel

theorem cert_359 : checkPureDCert cf_359 = true := by
  decide +kernel

theorem cert_566 : checkPureDCert cf_566 = true := by
  decide +kernel

theorem cert_622 : checkPureCCert cf_622 eqR_622 eqI_622 lbl_622 = true := by
  decide +kernel

end PureCerts633
