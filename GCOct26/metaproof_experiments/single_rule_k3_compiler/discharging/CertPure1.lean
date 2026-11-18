import DischargingPure
import CertD09
import CertD14
import CertD15

namespace DischargingPure
open DischargingExec

theorem certPure_d09_ok : verifyShardPure 9 certHexD09 = true := by native_decide
theorem certPure_d14_ok : verifyShardPure 14 certHexD14 = true := by native_decide
theorem certPure_d15_ok : verifyShardPure 15 certHexD15 = true := by native_decide

end DischargingPure
