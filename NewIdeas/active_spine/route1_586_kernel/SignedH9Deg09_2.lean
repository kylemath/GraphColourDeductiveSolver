import SignedH9Deg09Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D09
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_55558 : enumTryValSigned 9 60 4 [5, 5, 5, 5] 24 8 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 4) = true := by decide +kernel
theorem ok_55565669 : enumTryValSigned 9 60 1 [5, 5, 5, 6, 5, 6, 6] 52 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel
theorem ok_5556569 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 5, 6] 42 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_555666667 : enumTryValSigned 9 60 0 [5, 5, 5, 6, 6, 6, 6, 6] 56 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5556669 : enumTryValSigned 9 60 2 [5, 5, 5, 6, 6, 6] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5559 : enumTryValSigned 9 60 5 [5, 5, 5] 12 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 5) = true := by decide +kernel
theorem ok_5565579 : enumTryValSigned 9 60 2 [5, 5, 6, 5, 5, 7] 40 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_556566666 : enumTryValSigned 9 60 0 [5, 5, 6, 5, 6, 6, 6, 6] 56 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_557557559 : enumTryValSigned 9 60 0 [5, 5, 7, 5, 5, 7, 5, 5] 56 9 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 0) = true := by decide +kernel
theorem ok_5575656 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 6, 5] 38 6 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_5575755 : enumTryValSigned 9 60 2 [5, 5, 7, 5, 7, 5] 36 5 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 2) = true := by decide +kernel
theorem ok_56665667 : enumTryValSigned 9 60 1 [5, 6, 6, 6, 5, 6, 6] 46 7 (enumDegSignedDPAux 9 outPos outNegClq posTbl negTbl embEntries 60 1) = true := by decide +kernel

end SignedH9D09
