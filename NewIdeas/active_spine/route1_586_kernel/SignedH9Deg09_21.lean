import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555557669 : enumTryValSigned 9 60 0 [5, 5, 5, 5, 5, 7, 6, 6] 58 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_55565768 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 7, 6] 50 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5556577 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 7] 40 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_55569 : enumTryValSigned 9 60 4 [5, 5, 5, 6] 22 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55657565 : enumTryValSigned 9 60 1 [5, 5, 6, 5, 7, 5, 6] 46 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5565765 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 7, 6] 38 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5566656 : enumTryValSigned 9 60 2 [5, 5, 6, 6, 6, 5] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_557558 : enumTryValSigned 9 60 3 [5, 5, 7, 5, 5] 28 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 3) = true := by decide +kernel
theorem ok_5575668 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 6] 36 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56566668 : enumTryValSigned 9 60 1 [5, 6, 5, 6, 6, 6, 6] 46 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5666667 : enumTryValSigned 9 60 2 [5, 6, 6, 6, 6, 6] 34 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel

end SignedH9D09
