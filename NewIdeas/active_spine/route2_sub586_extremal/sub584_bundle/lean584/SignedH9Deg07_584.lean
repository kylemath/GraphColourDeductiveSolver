import SignedH9Deg07_584_0
import SignedH9Deg07_584_1
import SignedH9Deg07_584_2
import SignedH9Deg07_584_3
import SignedH9Deg07_584_4
import SignedH9Deg07_584_5
import SignedH9Deg07_584_6
import SignedH9Deg07_584_7
import SignedH9Deg07_584_8
import SignedH9Deg07_584_9
import SignedH9Deg07_584_10
import SignedH9Deg07_584_11
import SignedH9Deg07_584_12
import SignedH9Deg07_584_13
import SignedH9Deg07_584_14
import SignedH9Deg07_584_15
import SignedH9Deg07_584_16
import SignedH9Deg07_584_17
import SignedH9Deg07_584_18
import SignedH9Deg07_584_19
import SignedH9Deg07_584_20
import SignedH9Deg07_584_21
import SignedH9Deg07_584_22
import SignedH9Deg07_584_23
import SignedH9Deg07_584_24
import SignedH9Deg07_584_25
import SignedH9Deg07_584_26
import SignedH9Deg07_584_27
import SignedH9Deg07_584_28
import SignedH9Deg07_584_29
import SignedH9Deg07_584_30
import SignedH9Deg07_584_31

namespace SignedH9D07_584
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub584

theorem ok_dp : checkDegSignedDP 7 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 7 [] 0 = true
  have h_55567 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 5, 5, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_555675 ok_555676 ok_555677 ok_555678 ok_555679
  have h_5556 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55565 ok_55566 (enumTryValSigned_of_cont h_55567) ok_55568 ok_55569
  have h_5557 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55575 ok_55576 ok_55577 ok_55578 ok_55579
  have h_555 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5555 (enumTryValSigned_of_cont h_5556) (enumTryValSigned_of_cont h_5557) ok_5558 ok_5559
  have h_5566 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55665 ok_55666 ok_55667 ok_55668 ok_55669
  have h_55676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 5, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_556765 ok_556766 ok_556767 ok_556768 ok_556769
  have h_5567 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55675 (enumTryValSigned_of_cont h_55676) ok_55677 ok_55678 ok_55679
  have h_556 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5565 (enumTryValSigned_of_cont h_5566) (enumTryValSigned_of_cont h_5567) ok_5568 ok_5569
  have h_5575 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55755 ok_55756 ok_55757 ok_55758 ok_55759
  have h_55766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 5, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_557665 ok_557666 ok_557667 ok_557668 ok_557669
  have h_5576 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55765 (enumTryValSigned_of_cont h_55766) ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 5, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_557 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5575) (enumTryValSigned_of_cont h_5576) (enumTryValSigned_of_cont h_5577) ok_5578 ok_5579
  have h_558 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 5, 8] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5585 ok_5586 ok_5587 ok_5588 ok_5589
  have h_55 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) (enumTryValSigned_of_cont h_556) (enumTryValSigned_of_cont h_557) (enumTryValSigned_of_cont h_558) ok_559
  have h_5656 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56565 ok_56566 ok_56567 ok_56568 ok_56569
  have h_5657 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56575 ok_56576 ok_56577 ok_56578 ok_56579
  have h_565 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 6, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5655 (enumTryValSigned_of_cont h_5656) (enumTryValSigned_of_cont h_5657) ok_5658 ok_5659
  have h_5665 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 6, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56655 ok_56656 ok_56657 ok_56658 ok_56659
  have h_56666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_566665 ok_566666 ok_566667 ok_566668 ok_566669
  have h_56667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_566675 ok_566676 ok_566677 ok_566678 ok_566679
  have h_5666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56665 (enumTryValSigned_of_cont h_56666) (enumTryValSigned_of_cont h_56667) ok_56668 ok_56669
  have h_566766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 6, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5667665 ok_5667666 ok_5667667 ok_5667668 ok_5667669
  have h_56676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_566765 (enumTryValSigned_of_cont h_566766) ok_566767 ok_566768 ok_566769
  have h_566775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 6, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5667755 ok_5667756 ok_5667757 ok_5667758 ok_5667759
  have h_56677 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 6, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_566775) ok_566776 ok_566777 ok_566778 ok_566779
  have h_5667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56675 (enumTryValSigned_of_cont h_56676) (enumTryValSigned_of_cont h_56677) ok_56678 ok_56679
  have h_5668 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 6, 8] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56685 ok_56686 ok_56687 ok_56688 ok_56689
  have h_5669 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 6, 9] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56695 ok_56696 ok_56697 ok_56698 ok_56699
  have h_566 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5665) (enumTryValSigned_of_cont h_5666) (enumTryValSigned_of_cont h_5667) (enumTryValSigned_of_cont h_5668) (enumTryValSigned_of_cont h_5669)
  have h_56757 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_567575 ok_567576 ok_567577 ok_567578 ok_567579
  have h_5675 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56755 ok_56756 (enumTryValSigned_of_cont h_56757) ok_56758 ok_56759
  have h_567666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5676665 ok_5676666 ok_5676667 ok_5676668 ok_5676669
  have h_567667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5676675 ok_5676676 ok_5676677 ok_5676678 ok_5676679
  have h_56766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_567665 (enumTryValSigned_of_cont h_567666) (enumTryValSigned_of_cont h_567667) ok_567668 ok_567669
  have h_567675 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 6, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5676755 ok_5676756 ok_5676757 ok_5676758 ok_5676759
  have h_56767 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_567675) ok_567676 ok_567677 ok_567678 ok_567679
  have h_5676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56765 (enumTryValSigned_of_cont h_56766) (enumTryValSigned_of_cont h_56767) ok_56768 ok_56769
  have h_56775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_567755 ok_567756 ok_567757 ok_567758 ok_567759
  have h_567765 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 7, 6, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5677655 ok_5677656 ok_5677657 ok_5677658 ok_5677659
  have h_567766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5677665 ok_5677666 ok_5677667 ok_5677668 ok_5677669
  have h_56776 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_567765) (enumTryValSigned_of_cont h_567766) ok_567767 ok_567768 ok_567769
  have h_567775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 6, 7, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5677755 ok_5677756 ok_5677757 ok_5677758 ok_5677759
  have h_56777 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 6, 7, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_567775) ok_567776 ok_567777 ok_567778 ok_567779
  have h_5677 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56775) (enumTryValSigned_of_cont h_56776) (enumTryValSigned_of_cont h_56777) ok_56778 ok_56779
  have h_5678 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 6, 7, 8] 0 = true :=
    enumDegSignedDPAux_of_vals ok_56785 ok_56786 ok_56787 ok_56788 ok_56789
  have h_567 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5675) (enumTryValSigned_of_cont h_5676) (enumTryValSigned_of_cont h_5677) (enumTryValSigned_of_cont h_5678) ok_5679
  have h_568 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 6, 8] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5685 ok_5686 ok_5687 ok_5688 ok_5689
  have h_56 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5 [5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_565) (enumTryValSigned_of_cont h_566) (enumTryValSigned_of_cont h_567) (enumTryValSigned_of_cont h_568) ok_569
  have h_575757 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 5, 7, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5757575 ok_5757576 ok_5757577 ok_5757578 ok_5757579
  have h_57575 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 5, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_575755 ok_575756 (enumTryValSigned_of_cont h_575757) ok_575758 ok_575759
  have h_575766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 5, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5757665 ok_5757666 ok_5757667 ok_5757668 ok_5757669
  have h_575767 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 5, 7, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5757675 ok_5757676 ok_5757677 ok_5757678 ok_5757679
  have h_57576 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 5, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_575765 (enumTryValSigned_of_cont h_575766) (enumTryValSigned_of_cont h_575767) ok_575768 ok_575769
  have h_575775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 5, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5757755 ok_5757756 ok_5757757 ok_5757758 ok_5757759
  have h_57577 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 5, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_575775) ok_575776 ok_575777 ok_575778 ok_575779
  have h_5757 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 7, 5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_57575) (enumTryValSigned_of_cont h_57576) (enumTryValSigned_of_cont h_57577) ok_57578 ok_57579
  have h_575 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5755 ok_5756 (enumTryValSigned_of_cont h_5757) ok_5758 ok_5759
  have h_576666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 6, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5766665 ok_5766666 ok_5766667 ok_5766668 ok_5766669
  have h_57666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_576665 (enumTryValSigned_of_cont h_576666) ok_576667 ok_576668 ok_576669
  have h_576676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 6, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5766765 ok_5766766 ok_5766767 ok_5766768 ok_5766769
  have h_57667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_576675 (enumTryValSigned_of_cont h_576676) ok_576677 ok_576678 ok_576679
  have h_5766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_57665 (enumTryValSigned_of_cont h_57666) (enumTryValSigned_of_cont h_57667) ok_57668 ok_57669
  have h_576775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 6, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5767755 ok_5767756 ok_5767757 ok_5767758 ok_5767759
  have h_57677 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 6, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_576775) ok_576776 ok_576777 ok_576778 ok_576779
  have h_5767 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 7, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_57675 ok_57676 (enumTryValSigned_of_cont h_57677) ok_57678 ok_57679
  have h_576 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5765 (enumTryValSigned_of_cont h_5766) (enumTryValSigned_of_cont h_5767) ok_5768 ok_5769
  have h_577585 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 7, 5, 8, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5775855 ok_5775856 ok_5775857 ok_5775858 ok_5775859
  have h_57758 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 7, 5, 8] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_577585) ok_577586 ok_577587 ok_577588 ok_577589
  have h_5775 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 7, 7, 5] 0 = true :=
    enumDegSignedDPAux_of_vals ok_57755 ok_57756 ok_57757 (enumTryValSigned_of_cont h_57758) ok_57759
  have h_577667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [5, 7, 7, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_5776675 ok_5776676 ok_5776677 ok_5776678 ok_5776679
  have h_57766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [5, 7, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_577665 ok_577666 (enumTryValSigned_of_cont h_577667) ok_577668 ok_577669
  have h_5776 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [5, 7, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_57765 (enumTryValSigned_of_cont h_57766) ok_57767 ok_57768 ok_57769
  have h_577 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [5, 7, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5775) (enumTryValSigned_of_cont h_5776) ok_5777 ok_5778 ok_5779
  have h_57 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5 [5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_575) (enumTryValSigned_of_cont h_576) (enumTryValSigned_of_cont h_577) ok_578 ok_579
  have h_5 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 6 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) (enumTryValSigned_of_cont h_56) (enumTryValSigned_of_cont h_57) ok_58 ok_59
  have h_666666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [6, 6, 6, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_6666665 ok_6666666 ok_6666667 ok_6666668 ok_6666669
  have h_66666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [6, 6, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_666665 (enumTryValSigned_of_cont h_666666) ok_666667 ok_666668 ok_666669
  have h_66667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [6, 6, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_666675 ok_666676 ok_666677 ok_666678 ok_666679
  have h_6666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [6, 6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_66665 (enumTryValSigned_of_cont h_66666) (enumTryValSigned_of_cont h_66667) ok_66668 ok_66669
  have h_666766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [6, 6, 6, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_6667665 ok_6667666 ok_6667667 ok_6667668 ok_6667669
  have h_66676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [6, 6, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_666765 (enumTryValSigned_of_cont h_666766) ok_666767 ok_666768 ok_666769
  have h_6667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [6, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_66675 (enumTryValSigned_of_cont h_66676) ok_66677 ok_66678 ok_66679
  have h_666 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [6, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_6665 (enumTryValSigned_of_cont h_6666) (enumTryValSigned_of_cont h_6667) ok_6668 ok_6669
  have h_667667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 1 [6, 6, 7, 6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_6676675 ok_6676676 ok_6676677 ok_6676678 ok_6676679
  have h_66766 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [6, 6, 7, 6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_667665 ok_667666 (enumTryValSigned_of_cont h_667667) ok_667668 ok_667669
  have h_66767 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 2 [6, 6, 7, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_667675 ok_667676 ok_667677 ok_667678 ok_667679
  have h_6676 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 3 [6, 6, 7, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_66765 (enumTryValSigned_of_cont h_66766) (enumTryValSigned_of_cont h_66767) ok_66768 ok_66769
  have h_667 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 4 [6, 6, 7] 0 = true :=
    enumDegSignedDPAux_of_vals ok_6675 (enumTryValSigned_of_cont h_6676) ok_6677 ok_6678 ok_6679
  have h_66 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 5 [6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_665 (enumTryValSigned_of_cont h_666) (enumTryValSigned_of_cont h_667) ok_668 ok_669
  have h_6 : enumDegSignedDPAux 7 outPos outNegClq posTbl negTbl embEntries 20 6 [6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_65 (enumTryValSigned_of_cont h_66) ok_67 ok_68 ok_69
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) (enumTryValSigned_of_cont h_6) ok_7 ok_8 ok_9

end SignedH9D07_584
