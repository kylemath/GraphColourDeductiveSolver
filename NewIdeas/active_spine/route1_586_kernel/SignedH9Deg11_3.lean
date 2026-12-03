import SignedH9Deg11Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D11
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55555556557 : enumTryValSigned 11 100 0 [5, 5, 5, 5, 5, 5, 5, 6, 5, 5] 92 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 0) = true := by decide +kernel
theorem ok_555555568 : enumTryValSigned 11 100 2 [5, 5, 5, 5, 5, 5, 5, 6] 70 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 2) = true := by decide +kernel
theorem ok_5555556566 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 5, 6, 5, 6] 78 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55555566 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 6 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_55555567 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 5, 5, 6] 58 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_5555558 : enumTryValSigned 11 100 4 [5, 5, 5, 5, 5, 5] 48 8 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel
theorem ok_5555565555 : enumTryValSigned 11 100 1 [5, 5, 5, 5, 5, 6, 5, 5, 5] 80 5 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 1) = true := by decide +kernel
theorem ok_55556559 : enumTryValSigned 11 100 3 [5, 5, 5, 5, 6, 5, 5] 56 9 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 3) = true := by decide +kernel
theorem ok_555567 : enumTryValSigned 11 100 5 [5, 5, 5, 5, 6] 34 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 5) = true := by decide +kernel
theorem ok_5556557 : enumTryValSigned 11 100 4 [5, 5, 5, 6, 5, 5] 44 7 (enumDegSignedDPAux 11 outPos outNegClq posTbl negTbl embEntries 100 4) = true := by decide +kernel

end SignedH9D11
