import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555666 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55586 : enumTryValSigned 8 40 3 [5, 5, 5, 8] 20 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_556575 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55757669 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5576578 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 5, 7] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56579 : enumTryValSigned 8 40 3 [5, 6, 5, 7] 20 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_567657 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 5] 26 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567757 : enumTryValSigned 8 40 2 [5, 6, 7, 7, 5] 24 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_57575759 : enumTryValSigned 8 40 0 [5, 7, 5, 7, 5, 7, 5] 50 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_667 : enumTryValSigned 8 40 5 [6, 6] 0 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel

end SignedH9D08
