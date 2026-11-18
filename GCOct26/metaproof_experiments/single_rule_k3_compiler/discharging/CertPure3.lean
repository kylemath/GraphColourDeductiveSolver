import DischargingPure
import CertD07
import CertD08
import CertD13

namespace DischargingPure
open DischargingExec

theorem certPure_d07_ok : verifyShardPure 7 certHexD07 = true := by native_decide
theorem certPure_d08_ok : verifyShardPure 8 certHexD08 = true := by native_decide
theorem certPure_d13_ok : verifyShardPure 13 certHexD13 = true := by native_decide

end DischargingPure
