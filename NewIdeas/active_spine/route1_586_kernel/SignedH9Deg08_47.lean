import SignedH9Deg08Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D08
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

theorem ok_555668 : enumTryValSigned 8 40 2 [5, 5, 5, 6, 6] 34 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_555859 : enumTryValSigned 8 40 2 [5, 5, 5, 8, 5] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556579 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 7] 30 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_556588 : enumTryValSigned 8 40 2 [5, 5, 6, 5, 8] 30 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_557569 : enumTryValSigned 8 40 2 [5, 5, 7, 5, 6] 28 9 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_55757668 : enumTryValSigned 8 40 0 [5, 5, 7, 5, 7, 6, 6] 44 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_5576665 : enumTryValSigned 8 40 1 [5, 5, 7, 6, 6, 6] 36 5 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1) = true := by decide +kernel
theorem ok_56675758 : enumTryValSigned 8 40 0 [5, 6, 6, 7, 5, 7, 5] 48 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 0) = true := by decide +kernel
theorem ok_567577 : enumTryValSigned 8 40 2 [5, 6, 7, 5, 7] 24 7 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel
theorem ok_567678 : enumTryValSigned 8 40 2 [5, 6, 7, 6, 7] 20 8 (enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2) = true := by decide +kernel

end SignedH9D08
