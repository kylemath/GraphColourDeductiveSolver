import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555665 : enumTryValSigned 8 40 1 [5, 5, 5, 5, 6, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_5566666 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55776 : enumTryValSigned 8 40 3 [5, 5, 7, 7] 16 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_55777 : enumTryValSigned 8 40 3 [5, 5, 7, 7] 16 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56565 : enumTryValSigned 8 40 3 [5, 6, 5, 6] 22 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_565669 : enumTryValSigned 8 40 2 [5, 6, 5, 6, 6] 34 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5667568 : enumTryValSigned 8 40 1 [5, 6, 6, 7, 5, 6] 36 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_575767 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_59 : enumTryValSigned 8 40 6 [5] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel
theorem ok_66667 : enumTryValSigned 8 40 3 [6, 6, 6, 6] 20 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel

end SignedH9D08
