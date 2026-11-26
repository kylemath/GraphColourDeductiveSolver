import PureTangleKempe
import FastTangleData633

/-! # PureCerts16 (16 configs, unified `SingleRuleK3.K3Prog` + Kempe, zero-snapshot) -/

namespace PureCerts633
open PureTangleKempe FastTangleData633

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem cert_10 : checkPureCCert dprog_10 cprog_10 cf_10 eqR_10 eqI_10 lbl_10 = true := by
  decide +kernel

theorem cert_48 : checkPureCCert dprog_48 cprog_48 cf_48 eqR_48 eqI_48 lbl_48 = true := by
  decide +kernel

theorem cert_65 : checkPureCCert dprog_65 cprog_65 cf_65 eqR_65 eqI_65 lbl_65 = true := by
  decide +kernel

theorem cert_74 : checkPureCCert dprog_74 cprog_74 cf_74 eqR_74 eqI_74 lbl_74 = true := by
  decide +kernel

theorem cert_75 : checkPureDCert dprog_75 cf_75 = true := by
  decide +kernel

theorem cert_93 : checkPureDCert dprog_93 cf_93 = true := by
  decide +kernel

theorem cert_119 : checkPureDCert dprog_119 cf_119 = true := by
  decide +kernel

theorem cert_135 : checkPureCCert dprog_135 cprog_135 cf_135 eqR_135 eqI_135 lbl_135 = true := by
  decide +kernel

theorem cert_146 : checkPureDCert dprog_146 cf_146 = true := by
  decide +kernel

theorem cert_173 : checkPureDCert dprog_173 cf_173 = true := by
  decide +kernel

theorem cert_175 : checkPureDCert dprog_175 cf_175 = true := by
  decide +kernel

theorem cert_247 : checkPureDCert dprog_247 cf_247 = true := by
  decide +kernel

theorem cert_337 : checkPureDCert dprog_337 cf_337 = true := by
  decide +kernel

theorem cert_359 : checkPureDCert dprog_359 cf_359 = true := by
  decide +kernel

theorem cert_566 : checkPureDCert dprog_566 cf_566 = true := by
  decide +kernel

theorem cert_622 : checkPureCCert dprog_622 cprog_622 cf_622 eqR_622 eqI_622 lbl_622 = true := by
  decide +kernel

end PureCerts633
