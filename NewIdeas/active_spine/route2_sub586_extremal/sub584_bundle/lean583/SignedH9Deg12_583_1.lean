import SignedH9Deg12_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D12_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_555555555556 : enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by decide +kernel
theorem ok_555555555557 : enumTryValSigned 12 120 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] 108 7 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 0) = true := by decide +kernel
theorem ok_5555555556 : enumTryValSigned 12 120 2 [5, 5, 5, 5, 5, 5, 5, 5, 5] 84 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 2) = true := by decide +kernel
theorem ok_5556 : enumTryValSigned 12 120 8 [5, 5, 5] 12 6 (enumDegSignedDPAux 12 outPos outNegClq posTbl negTbl embEntries 120 8) = true := by decide +kernel

end SignedH9D12_583
