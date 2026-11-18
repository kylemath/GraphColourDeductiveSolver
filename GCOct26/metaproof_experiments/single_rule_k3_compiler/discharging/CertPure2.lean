import DischargingPure
import CertD11
import CertD12

namespace DischargingPure
open DischargingExec

theorem certPure_d11_ok : verifyShardPure 11 certHexD11 = true := by native_decide
theorem certPure_d12_ok : verifyShardPure 12 certHexD12 = true := by native_decide

end DischargingPure
