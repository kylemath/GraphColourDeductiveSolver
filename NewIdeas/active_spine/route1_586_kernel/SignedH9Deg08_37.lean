import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_5559 : enumTryValSigned 8 40 4 [5, 5, 5] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_55657665 : enumTryValSigned 8 40 0 [5, 5, 6, 5, 7, 6, 6] 48 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_556655 : enumTryValSigned 8 40 2 [5, 5, 6, 6, 5] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5566668 : enumTryValSigned 8 40 1 [5, 5, 6, 6, 6, 6] 42 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_55667565 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55667566 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55667575 : enumTryValSigned 8 40 0 [5, 5, 6, 6, 7, 5, 7] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55757665 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55757666 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55757755 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55757756 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 7, 5] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_557655 : enumTryValSigned 8 40 2 [5, 5, 7, 6, 5] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55766665 : enumTryValSigned 8 40 0 [5, 5, 7, 6, 6, 6, 6] 46 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_55766666 : enumTryValSigned 8 40 0 [5, 5, 7, 6, 6, 6, 6] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_565765 : enumTryValSigned 8 40 2 [5, 6, 5, 7, 6] 32 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56659 : enumTryValSigned 8 40 3 [5, 6, 6, 5] 24 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_56667656 : enumTryValSigned 8 40 0 [5, 6, 6, 6, 7, 6, 5] 46 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56675756 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5669 : enumTryValSigned 8 40 4 [5, 6, 6] 12 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_56757656 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 5] 44 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_56757666 : enumTryValSigned 8 40 0 [5, 6, 7, 5, 7, 6, 6] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567665 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 6] 24 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5676665 : enumTryValSigned 8 40 1 [5, 6, 7, 6, 6, 6] 34 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56766756 : enumTryValSigned 8 40 0 [5, 6, 7, 6, 6, 7, 5] 42 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567668 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 6] 24 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_56777 : enumTryValSigned 8 40 3 [5, 6, 7, 7] 16 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_575765 : enumTryValSigned 8 40 2 [5, 7, 5, 7, 6] 30 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_5757665 : enumTryValSigned 8 40 1 [5, 7, 5, 7, 6, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_57579 : enumTryValSigned 8 40 3 [5, 7, 5, 7] 18 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_5765 : enumTryValSigned 8 40 4 [5, 7, 6] 12 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4) = true := by decide +kernel
theorem ok_57665 : enumTryValSigned 8 40 3 [5, 7, 6, 6] 18 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3) = true := by decide +kernel
theorem ok_576665 : enumTryValSigned 8 40 2 [5, 7, 6, 6, 6] 28 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_576666 : enumTryValSigned 8 40 2 [5, 7, 6, 6, 6] 28 6 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_668 : enumTryValSigned 8 40 5 [6, 6] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_669 : enumTryValSigned 8 40 5 [6, 6] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5) = true := by decide +kernel
theorem ok_68 : enumTryValSigned 8 40 6 [6] 0 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel
theorem ok_69 : enumTryValSigned 8 40 6 [6] 0 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6) = true := by decide +kernel

end SignedH9D08
