import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555569 : enumTryValSigned 8 40 2 [5, 5, 5, 5, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55657669 : enumTryValSigned 8 40 0 [5, 5, 6, 5, 7, 6, 6] 48 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5565859 : enumTryValSigned 8 40 1 [5, 5, 6, 5, 8, 5] 38 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566675 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 7] 38 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5575668 : enumTryValSigned 8 40 1 [5, 5, 7, 5, 6, 6] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55775 : enumTryValSigned 8 40 3 [5, 5, 7, 7] 16 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5668 : enumTryValSigned 8 40 4 [5, 6, 6] 12 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_5757577 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 5, 7] 36 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_6666668 : enumTryValSigned 8 40 1 [6, 6, 6, 6, 6, 6] 40 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel

end SignedH9D08
