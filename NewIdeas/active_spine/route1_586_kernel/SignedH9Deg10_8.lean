import SignedH9Deg10Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D10
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555556669 : enumTryValSigned 10 80 0 [5, 5, 5, 5, 5, 5, 6, 6, 6] 76 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 0) = true := by decide +kernel
theorem ok_55556667 : enumTryValSigned 10 80 2 [5, 5, 5, 5, 6, 6, 6] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566557 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 5] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55566567 : enumTryValSigned 10 80 2 [5, 5, 5, 6, 6, 5, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5556657 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 5] 42 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_5556668 : enumTryValSigned 10 80 3 [5, 5, 5, 6, 6, 6] 40 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55655667 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 5, 6, 6] 52 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_55656567 : enumTryValSigned 10 80 2 [5, 5, 6, 5, 6, 5, 6] 50 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5565666 : enumTryValSigned 10 80 3 [5, 5, 6, 5, 6, 6] 40 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55659 : enumTryValSigned 10 80 5 [5, 5, 6, 5] 22 9 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 5) = true := by decide +kernel
theorem ok_5566565 : enumTryValSigned 10 80 3 [5, 5, 6, 6, 5, 6] 38 5 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 3) = true := by decide +kernel
theorem ok_55665666 : enumTryValSigned 10 80 2 [5, 5, 6, 6, 5, 6, 6] 48 6 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 2) = true := by decide +kernel
theorem ok_5568 : enumTryValSigned 10 80 6 [5, 5, 6] 10 8 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6) = true := by decide +kernel

end SignedH9D10
