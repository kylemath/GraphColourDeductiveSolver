import SignedH9Deg08_583_0
import SignedH9Deg08_583_1
import SignedH9Deg08_583_2
import SignedH9Deg08_583_3
import SignedH9Deg08_583_4
import SignedH9Deg08_583_5
import SignedH9Deg08_583_6
import SignedH9Deg08_583_7
import SignedH9Deg08_583_8
import SignedH9Deg08_583_9
import SignedH9Deg08_583_10
import SignedH9Deg08_583_11
import SignedH9Deg08_583_12
import SignedH9Deg08_583_13
import SignedH9Deg08_583_14
import SignedH9Deg08_583_15
import SignedH9Deg08_583_16
import SignedH9Deg08_583_17
import SignedH9Deg08_583_18
import SignedH9Deg08_583_19
import SignedH9Deg08_583_20
import SignedH9Deg08_583_21
import SignedH9Deg08_583_22
import SignedH9Deg08_583_23
import SignedH9Deg08_583_24
import SignedH9Deg08_583_25
import SignedH9Deg08_583_26
import SignedH9Deg08_583_27
import SignedH9Deg08_583_28
import SignedH9Deg08_583_29
import SignedH9Deg08_583_30
import SignedH9Deg08_583_31

namespace SignedH9D08_583
open DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586 Route2Sub583

theorem ok_dp : checkDegSignedDP 8 outPos outNegClq posTbl negTbl embs = true := by
  change enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 8 [] 0 = true
  have h_555566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 5, 5, 6, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_5555665 ok_5555666 ok_5555667 ok_5555668 ok_5555669
  have h_55556 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 5, 5, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_555565 (enumTryValSigned_of_cont h_555566) ok_555567 ok_555568 ok_555569
  have h_55557 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 5, 5, 7] 32 = true :=
    enumDegSignedDPAux_of_vals ok_555575 ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 5, 5] 24 = true :=
    enumDegSignedDPAux_of_vals ok_55555 (enumTryValSigned_of_cont h_55556) (enumTryValSigned_of_cont h_55557) ok_55558 ok_55559
  have h_555666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 5, 6, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_5556665 ok_5556666 ok_5556667 ok_5556668 ok_5556669
  have h_55566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 5, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_555665 (enumTryValSigned_of_cont h_555666) ok_555667 ok_555668 ok_555669
  have h_55567 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 5, 6, 7] 30 = true :=
    enumDegSignedDPAux_of_vals ok_555675 ok_555676 ok_555677 ok_555678 ok_555679
  have h_5556 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 5, 6] 22 = true :=
    enumDegSignedDPAux_of_vals ok_55565 (enumTryValSigned_of_cont h_55566) (enumTryValSigned_of_cont h_55567) ok_55568 ok_55569
  have h_55576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 5, 7, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_555765 ok_555766 ok_555767 ok_555768 ok_555769
  have h_5557 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 5, 7] 20 = true :=
    enumDegSignedDPAux_of_vals ok_55575 (enumTryValSigned_of_cont h_55576) ok_55577 ok_55578 ok_55579
  have h_555 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 5, 5] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5555) (enumTryValSigned_of_cont h_5556) (enumTryValSigned_of_cont h_5557) ok_5558 ok_5559
  have h_55656 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 5, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_556565 ok_556566 ok_556567 ok_556568 ok_556569
  have h_556576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 5, 7, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5565765 ok_5565766 ok_5565767 ok_5565768 ok_5565769
  have h_55657 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 5, 7] 30 = true :=
    enumDegSignedDPAux_of_vals ok_556575 (enumTryValSigned_of_cont h_556576) ok_556577 ok_556578 ok_556579
  have h_55658 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 5, 8] 30 = true :=
    enumDegSignedDPAux_of_vals ok_556585 ok_556586 ok_556587 ok_556588 ok_556589
  have h_5565 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 6, 5] 24 = true :=
    enumDegSignedDPAux_of_vals ok_55655 (enumTryValSigned_of_cont h_55656) (enumTryValSigned_of_cont h_55657) (enumTryValSigned_of_cont h_55658) ok_55659
  have h_55665 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 6, 5] 34 = true :=
    enumDegSignedDPAux_of_vals ok_556655 ok_556656 ok_556657 ok_556658 ok_556659
  have h_556666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 6, 6, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5566665 ok_5566666 ok_5566667 ok_5566668 ok_5566669
  have h_556667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 6, 6, 7] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5566675 ok_5566676 ok_5566677 ok_5566678 ok_5566679
  have h_55666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 6, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_556665 (enumTryValSigned_of_cont h_556666) (enumTryValSigned_of_cont h_556667) ok_556668 ok_556669
  have h_556675 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 6, 7, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5566755 ok_5566756 ok_5566757 ok_5566758 ok_5566759
  have h_556676 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 6, 7, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5566765 ok_5566766 ok_5566767 ok_5566768 ok_5566769
  have h_55667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 6, 7] 28 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556675) (enumTryValSigned_of_cont h_556676) ok_556677 ok_556678 ok_556679
  have h_5566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 6, 6] 22 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55665) (enumTryValSigned_of_cont h_55666) (enumTryValSigned_of_cont h_55667) ok_55668 ok_55669
  have h_556755 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 7, 5, 5] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5567555 ok_5567556 ok_5567557 ok_5567558 ok_5567559
  have h_556757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 7, 5, 7] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5567575 ok_5567576 ok_5567577 ok_5567578 ok_5567579
  have h_55675 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 7, 5] 30 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_556755) ok_556756 (enumTryValSigned_of_cont h_556757) ok_556758 ok_556759
  have h_556766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 6, 7, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5567665 ok_5567666 ok_5567667 ok_5567668 ok_5567669
  have h_55676 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 6, 7, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_556765 (enumTryValSigned_of_cont h_556766) ok_556767 ok_556768 ok_556769
  have h_5567 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 6, 7] 18 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55675) (enumTryValSigned_of_cont h_55676) ok_55677 ok_55678 ok_55679
  have h_556 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 5, 6] 10 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5565) (enumTryValSigned_of_cont h_5566) (enumTryValSigned_of_cont h_5567) ok_5568 ok_5569
  have h_557566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 5, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5575665 ok_5575666 ok_5575667 ok_5575668 ok_5575669
  have h_55756 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 7, 5, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_557565 (enumTryValSigned_of_cont h_557566) ok_557567 ok_557568 ok_557569
  have h_557575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 5, 7, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5575755 ok_5575756 ok_5575757 ok_5575758 ok_5575759
  have h_5575766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 5, 7, 5, 7, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_55757665 ok_55757666 ok_55757667 ok_55757668 ok_55757669
  have h_557576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 5, 7, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5575765 (enumTryValSigned_of_cont h_5575766) ok_5575767 ok_5575768 ok_5575769
  have h_5575775 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 5, 7, 5, 7, 7, 5] 42 = true :=
    enumDegSignedDPAux_of_vals ok_55757755 ok_55757756 ok_55757757 ok_55757758 ok_55757759
  have h_557577 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 5, 7, 7] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5575775) ok_5575776 ok_5575777 ok_5575778 ok_5575779
  have h_55757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 7, 5, 7] 26 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_557575) (enumTryValSigned_of_cont h_557576) (enumTryValSigned_of_cont h_557577) ok_557578 ok_557579
  have h_557585 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 5, 8, 5] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5575855 ok_5575856 ok_5575857 ok_5575858 ok_5575859
  have h_55758 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 7, 5, 8] 26 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_557585) ok_557586 ok_557587 ok_557588 ok_557589
  have h_5575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 7, 5] 22 = true :=
    enumDegSignedDPAux_of_vals ok_55755 (enumTryValSigned_of_cont h_55756) (enumTryValSigned_of_cont h_55757) (enumTryValSigned_of_cont h_55758) ok_55759
  have h_55765 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 7, 6, 5] 28 = true :=
    enumDegSignedDPAux_of_vals ok_557655 ok_557656 ok_557657 ok_557658 ok_557659
  have h_557666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 5, 7, 6, 6, 6] 36 = true :=
    enumDegSignedDPAux_of_vals ok_5576665 ok_5576666 ok_5576667 ok_5576668 ok_5576669
  have h_55766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 5, 7, 6, 6] 26 = true :=
    enumDegSignedDPAux_of_vals ok_557665 (enumTryValSigned_of_cont h_557666) ok_557667 ok_557668 ok_557669
  have h_5576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 5, 7, 6] 20 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55765) (enumTryValSigned_of_cont h_55766) ok_55767 ok_55768 ok_55769
  have h_557 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 5, 7] 8 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5575) (enumTryValSigned_of_cont h_5576) ok_5577 ok_5578 ok_5579
  have h_55 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6 [5, 5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_555) (enumTryValSigned_of_cont h_556) (enumTryValSigned_of_cont h_557) ok_558 ok_559
  have h_56566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 5, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_565665 ok_565666 ok_565667 ok_565668 ok_565669
  have h_56567 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 5, 6, 7] 30 = true :=
    enumDegSignedDPAux_of_vals ok_565675 ok_565676 ok_565677 ok_565678 ok_565679
  have h_5656 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 5, 6] 22 = true :=
    enumDegSignedDPAux_of_vals ok_56565 (enumTryValSigned_of_cont h_56566) (enumTryValSigned_of_cont h_56567) ok_56568 ok_56569
  have h_56576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 5, 7, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_565765 ok_565766 ok_565767 ok_565768 ok_565769
  have h_5657 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 5, 7] 20 = true :=
    enumDegSignedDPAux_of_vals ok_56575 (enumTryValSigned_of_cont h_56576) ok_56577 ok_56578 ok_56579
  have h_565 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 6, 5] 14 = true :=
    enumDegSignedDPAux_of_vals ok_5655 (enumTryValSigned_of_cont h_5656) (enumTryValSigned_of_cont h_5657) ok_5658 ok_5659
  have h_566566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 5, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_5665665 ok_5665666 ok_5665667 ok_5665668 ok_5665669
  have h_56656 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 5, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_566565 (enumTryValSigned_of_cont h_566566) ok_566567 ok_566568 ok_566569
  have h_566576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 5, 7, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5665765 ok_5665766 ok_5665767 ok_5665768 ok_5665769
  have h_56657 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 5, 7] 30 = true :=
    enumDegSignedDPAux_of_vals ok_566575 (enumTryValSigned_of_cont h_566576) ok_566577 ok_566578 ok_566579
  have h_5665 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 6, 5] 24 = true :=
    enumDegSignedDPAux_of_vals ok_56655 (enumTryValSigned_of_cont h_56656) (enumTryValSigned_of_cont h_56657) ok_56658 ok_56659
  have h_5666666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 6, 6, 6, 6, 6, 6] 52 = true :=
    enumDegSignedDPAux_of_vals ok_56666665 ok_56666666 ok_56666667 ok_56666668 ok_56666669
  have h_566666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 6, 6, 6] 42 = true :=
    enumDegSignedDPAux_of_vals ok_5666665 (enumTryValSigned_of_cont h_5666666) ok_5666667 ok_5666668 ok_5666669
  have h_566667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 6, 6, 7] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5666675 ok_5666676 ok_5666677 ok_5666678 ok_5666679
  have h_56666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 6, 6] 32 = true :=
    enumDegSignedDPAux_of_vals ok_566665 (enumTryValSigned_of_cont h_566666) (enumTryValSigned_of_cont h_566667) ok_566668 ok_566669
  have h_566675 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 6, 7, 5] 40 = true :=
    enumDegSignedDPAux_of_vals ok_5666755 ok_5666756 ok_5666757 ok_5666758 ok_5666759
  have h_5666766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 6, 6, 6, 7, 6, 6] 44 = true :=
    enumDegSignedDPAux_of_vals ok_56667665 ok_56667666 ok_56667667 ok_56667668 ok_56667669
  have h_566676 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 6, 7, 6] 38 = true :=
    enumDegSignedDPAux_of_vals ok_5666765 (enumTryValSigned_of_cont h_5666766) ok_5666767 ok_5666768 ok_5666769
  have h_56667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 6, 7] 28 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_566675) (enumTryValSigned_of_cont h_566676) ok_566677 ok_566678 ok_566679
  have h_5666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 6, 6] 22 = true :=
    enumDegSignedDPAux_of_vals ok_56665 (enumTryValSigned_of_cont h_56666) (enumTryValSigned_of_cont h_56667) ok_56668 ok_56669
  have h_5667575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 6, 6, 7, 5, 7, 5] 48 = true :=
    enumDegSignedDPAux_of_vals ok_56675755 ok_56675756 ok_56675757 ok_56675758 ok_56675759
  have h_566757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 7, 5, 7] 34 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5667575) ok_5667576 ok_5667577 ok_5667578 ok_5667579
  have h_56675 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 7, 5] 30 = true :=
    enumDegSignedDPAux_of_vals ok_566755 ok_566756 (enumTryValSigned_of_cont h_566757) ok_566758 ok_566759
  have h_566766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 6, 7, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5667665 ok_5667666 ok_5667667 ok_5667668 ok_5667669
  have h_56676 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 6, 7, 6] 28 = true :=
    enumDegSignedDPAux_of_vals ok_566765 (enumTryValSigned_of_cont h_566766) ok_566767 ok_566768 ok_566769
  have h_5667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 6, 7] 18 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_56675) (enumTryValSigned_of_cont h_56676) ok_56677 ok_56678 ok_56679
  have h_566 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 6, 6] 12 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5665) (enumTryValSigned_of_cont h_5666) (enumTryValSigned_of_cont h_5667) ok_5668 ok_5669
  have h_567576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 7, 5, 7, 6] 36 = true :=
    enumDegSignedDPAux_of_vals ok_5675765 ok_5675766 ok_5675767 ok_5675768 ok_5675769
  have h_56757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 7, 5, 7] 24 = true :=
    enumDegSignedDPAux_of_vals ok_567575 (enumTryValSigned_of_cont h_567576) ok_567577 ok_567578 ok_567579
  have h_5675 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 7, 5] 20 = true :=
    enumDegSignedDPAux_of_vals ok_56755 ok_56756 (enumTryValSigned_of_cont h_56757) ok_56758 ok_56759
  have h_567666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 7, 6, 6, 6] 34 = true :=
    enumDegSignedDPAux_of_vals ok_5676665 ok_5676666 ok_5676667 ok_5676668 ok_5676669
  have h_567667 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 6, 7, 6, 6, 7] 30 = true :=
    enumDegSignedDPAux_of_vals ok_5676675 ok_5676676 ok_5676677 ok_5676678 ok_5676679
  have h_56766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 6, 7, 6, 6] 24 = true :=
    enumDegSignedDPAux_of_vals ok_567665 (enumTryValSigned_of_cont h_567666) (enumTryValSigned_of_cont h_567667) ok_567668 ok_567669
  have h_5676 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 7, 6] 18 = true :=
    enumDegSignedDPAux_of_vals ok_56765 (enumTryValSigned_of_cont h_56766) ok_56767 ok_56768 ok_56769
  have h_5677 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 6, 7, 7] 16 = true :=
    enumDegSignedDPAux_of_vals ok_56775 ok_56776 ok_56777 ok_56778 ok_56779
  have h_567 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 6, 7] 8 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5675) (enumTryValSigned_of_cont h_5676) (enumTryValSigned_of_cont h_5677) ok_5678 ok_5679
  have h_56 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6 [5, 6] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_565) (enumTryValSigned_of_cont h_566) (enumTryValSigned_of_cont h_567) ok_568 ok_569
  have h_5757575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 7, 5, 7, 5, 7, 5] 50 = true :=
    enumDegSignedDPAux_of_vals ok_57575755 ok_57575756 ok_57575757 ok_57575758 ok_57575759
  have h_575757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 7, 5, 7, 5, 7] 36 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5757575) ok_5757576 ok_5757577 ok_5757578 ok_5757579
  have h_57575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 7, 5, 7, 5] 32 = true :=
    enumDegSignedDPAux_of_vals ok_575755 ok_575756 (enumTryValSigned_of_cont h_575757) ok_575758 ok_575759
  have h_5757666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [5, 7, 5, 7, 6, 6, 6] 46 = true :=
    enumDegSignedDPAux_of_vals ok_57576665 ok_57576666 ok_57576667 ok_57576668 ok_57576669
  have h_575766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [5, 7, 5, 7, 6, 6] 36 = true :=
    enumDegSignedDPAux_of_vals ok_5757665 (enumTryValSigned_of_cont h_5757666) ok_5757667 ok_5757668 ok_5757669
  have h_57576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [5, 7, 5, 7, 6] 30 = true :=
    enumDegSignedDPAux_of_vals ok_575765 (enumTryValSigned_of_cont h_575766) ok_575767 ok_575768 ok_575769
  have h_5757 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 7, 5, 7] 18 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_57575) (enumTryValSigned_of_cont h_57576) ok_57577 ok_57578 ok_57579
  have h_575 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 7, 5] 14 = true :=
    enumDegSignedDPAux_of_vals ok_5755 ok_5756 (enumTryValSigned_of_cont h_5757) ok_5758 ok_5759
  have h_5766 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [5, 7, 6, 6] 18 = true :=
    enumDegSignedDPAux_of_vals ok_57665 ok_57666 ok_57667 ok_57668 ok_57669
  have h_576 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [5, 7, 6] 12 = true :=
    enumDegSignedDPAux_of_vals ok_5765 (enumTryValSigned_of_cont h_5766) ok_5767 ok_5768 ok_5769
  have h_57 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6 [5, 7] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_575) (enumTryValSigned_of_cont h_576) ok_577 ok_578 ok_579
  have h_5 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7 [5] 0 = true :=
    enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_55) (enumTryValSigned_of_cont h_56) (enumTryValSigned_of_cont h_57) ok_58 ok_59
  have h_6666666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 1 [6, 6, 6, 6, 6, 6, 6] 50 = true :=
    enumDegSignedDPAux_of_vals ok_66666665 ok_66666666 ok_66666667 ok_66666668 ok_66666669
  have h_666666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 2 [6, 6, 6, 6, 6, 6] 40 = true :=
    enumDegSignedDPAux_of_vals ok_6666665 (enumTryValSigned_of_cont h_6666666) ok_6666667 ok_6666668 ok_6666669
  have h_66666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 3 [6, 6, 6, 6, 6] 30 = true :=
    enumDegSignedDPAux_of_vals ok_666665 (enumTryValSigned_of_cont h_666666) ok_666667 ok_666668 ok_666669
  have h_6666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 4 [6, 6, 6, 6] 20 = true :=
    enumDegSignedDPAux_of_vals ok_66665 (enumTryValSigned_of_cont h_66666) ok_66667 ok_66668 ok_66669
  have h_666 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 5 [6, 6, 6] 10 = true :=
    enumDegSignedDPAux_of_vals ok_6665 (enumTryValSigned_of_cont h_6666) ok_6667 ok_6668 ok_6669
  have h_66 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 6 [6, 6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_665 (enumTryValSigned_of_cont h_666) ok_667 ok_668 ok_669
  have h_6 : enumDegSignedDPAux 8 outPos outNegClq posTbl negTbl embEntries 40 7 [6] 0 = true :=
    enumDegSignedDPAux_of_vals ok_65 (enumTryValSigned_of_cont h_66) ok_67 ok_68 ok_69
  exact enumDegSignedDPAux_of_vals (enumTryValSigned_of_cont h_5) (enumTryValSigned_of_cont h_6) ok_7 ok_8 ok_9

end SignedH9D08_583
