import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555557668 : enumTryValSigned 9 60 0 [5, 5, 5, 5, 5, 7, 6, 6] 58 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_555559 : enumTryValSigned 9 60 3 [5, 5, 5, 5, 5] 36 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5556668 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55568 : enumTryValSigned 9 60 4 [5, 5, 5, 6] 22 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_556656666 : enumTryValSigned 9 60 0 [5, 5, 6, 6, 5, 6, 6, 6] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55665755 : enumTryValSigned 9 60 1 [5, 5, 6, 6, 5, 7, 5] 48 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_556669 : enumTryValSigned 9 60 3 [5, 5, 6, 6, 6] 28 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_556755 : enumTryValSigned 9 60 3 [5, 5, 6, 7, 5] 26 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575658 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 5] 38 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575665 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557569 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 6] 26 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5578 : enumTryValSigned 9 60 5 [5, 5, 7] 8 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel

end SignedH9D09
