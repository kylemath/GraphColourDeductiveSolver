import SignedH9Deg11_583Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_55555556557 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555565558 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_55555565559 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 6, 5, 5, 5] 92 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_5555556559 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 5] 80 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556565 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555556566 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_5555565558 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_555556557 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 6, 5, 5] 68 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_55556565 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 6] 54 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555658 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 6, 5] 46 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_555568 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_555657 : enumTryValSigned 11 100 5 [5, 5, 5, 6, 5] 34 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel

end SignedH9D11_583
