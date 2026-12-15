import FastTangleData633
import Active583Data

/-! # PureCerts583_633: Pure-Kernel `checkPureCCert` Verification of `dcSuper270Cfg` (`cid = 633`, `r = 14, m = 9`) -/

namespace PureCerts583
open FastTangleData633 Route2Sub583

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def dcSuperSpec : SpecEntry :=
  let cf := confOfSpec dcSuper270Cfg
  (633, cf, some ([], [(0, 1)], buildLbl 14 9 [] [(0, 1)]))

theorem dcSuper_ccert_ok : checkSpec dcSuperSpec = true := by
  decide +kernel

end PureCerts583
