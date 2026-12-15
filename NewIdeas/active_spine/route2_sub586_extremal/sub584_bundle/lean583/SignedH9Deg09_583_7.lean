import SignedH9Deg09_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55558 : enumTryValSigned 9 60 4 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_555659 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 5] 34 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555666668 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_555667 : enumTryValSigned 9 60 3 [5, 5, 5, 6, 6] 32 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_555755 : enumTryValSigned 9 60 3 [5, 5, 5, 7, 5] 32 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_55579 : enumTryValSigned 9 60 4 [5, 5, 5, 7] 20 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_5565569 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 6] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5565759 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 5] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566558 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 5, 5] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55666657 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 6, 6, 5] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_55679 : enumTryValSigned 9 60 4 [5, 5, 6, 7] 16 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56566665 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5656667 : enumTryValSigned 9 60 2 [5, 6, 5, 6, 6, 6] 38 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56575 : enumTryValSigned 9 60 4 [5, 6, 5, 7] 18 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_56656667 : enumTryValSigned 9 60 1 [5, 6, 6, 5, 6, 6, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09_583
