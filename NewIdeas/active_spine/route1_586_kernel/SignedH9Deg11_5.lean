import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5555555659 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 5, 6, 5] 82 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556557 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555557 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 5] 48 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5555568 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 6] 46 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555558 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 5] 36 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_5555657 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556555 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5556558 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555656 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_55656 : enumTryValSigned 11 100 6 [5, 5, 6, 5] 22 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 6) = true := by decide +kernel

end SignedH9D11
