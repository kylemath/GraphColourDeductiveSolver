import SignedH9Deg07_585Base

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace SignedH9D07_585
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub585

theorem ok_55757 : enumTryValSigned 7 20 2 [5, 5, 7, 5] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_55758 : enumTryValSigned 7 20 2 [5, 5, 7, 5] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_55769 : enumTryValSigned 7 20 2 [5, 5, 7, 6] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_566768 : enumTryValSigned 7 20 1 [5, 6, 6, 7, 6] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_566777 : enumTryValSigned 7 20 1 [5, 6, 6, 7, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_56678 : enumTryValSigned 7 20 2 [5, 6, 6, 7] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel
theorem ok_5757677 : enumTryValSigned 7 20 0 [5, 7, 5, 7, 6, 7] 0 7 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 0) = true := by decide +kernel
theorem ok_575776 : enumTryValSigned 7 20 1 [5, 7, 5, 7, 7] 0 6 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_577588 : enumTryValSigned 7 20 1 [5, 7, 7, 5, 8] 0 8 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1) = true := by decide +kernel
theorem ok_57759 : enumTryValSigned 7 20 2 [5, 7, 7, 5] 0 9 (enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2) = true := by decide +kernel

end SignedH9D07_585
