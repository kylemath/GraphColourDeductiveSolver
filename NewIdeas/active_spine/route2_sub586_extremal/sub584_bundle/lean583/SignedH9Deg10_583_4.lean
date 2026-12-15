import SignedH9Deg10_583_4a
import SignedH9Deg10_583_4b
import SignedH9Deg10_583_4c
import SignedH9Deg10_583_4d

namespace SignedH9D10_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_557 : enumTryValSigned 10 80 7 [5, 5] 0 7 (enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7) = true := by
  have h_5575 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 5] 20 = true :=
    enumDegSignedDPAux_of_vals ok_55755 ok_55756 ok_55757 ok_55758 ok_55759
  have h_5576 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 6] 18 = true :=
    enumDegSignedDPAux_of_vals ok_55765 ok_55766 ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 7] 14 = true :=
    enumDegSignedDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_5578 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 8] 12 = true :=
    enumDegSignedDPAux_of_vals ok_55785 ok_55786 ok_55787 ok_55788 ok_55789
  have h_5579 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 6 [5, 5, 7, 9] 12 = true :=
    enumDegSignedDPAux_of_vals ok_55795 ok_55796 ok_55797 ok_55798 ok_55799
  have h_557 : enumDegSignedDPAux 10 outPos outNegClq posTbl negTbl embEntries 80 7 [5, 5, 7] 8 = true :=
    enumDegSignedDPAux_of_vals
      (enumTryValSigned_of_cont h_5575)
      (enumTryValSigned_of_cont h_5576)
      (enumTryValSigned_of_cont h_5577)
      (enumTryValSigned_of_cont h_5578)
      (enumTryValSigned_of_cont h_5579)
  exact enumTryValSigned_of_cont h_557

end SignedH9D10_583
