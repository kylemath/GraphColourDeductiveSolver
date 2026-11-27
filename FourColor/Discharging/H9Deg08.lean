import H9Deg08_0
import H9Deg08_1
import H9Deg08_2
import H9Deg08_3
import H9Deg08_4
import H9Deg08_5
import H9Deg08_6
import H9Deg08_7
import H9Deg08_8
import H9Deg08_9
import H9Deg08_10
import H9Deg08_11
import H9Deg08_12
import H9Deg08_13
import H9Deg08_14
import H9Deg08_15
import H9Deg08_16
import H9Deg08_17
import H9Deg08_18
import H9Deg08_19
import H9Deg08_20
import H9Deg08_21
import H9Deg08_22
import H9Deg08_23
import H9Deg08_24
import H9Deg08_25
import H9Deg08_26
import H9Deg08_27
import H9Deg08_28
import H9Deg08_29

/-!
# H9Deg08: Witness-Free Circular FST DP Discharging Shard for Degree `8`

Combines `30` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg08_0..29`)
covering all `25395` canonical link words (`316514` B&B nodes) using `275` topological
embedding patterns (`expandTopoEmbs` -> `386` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D08
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 8 outR inB embs = true := by
  change enumDegDPAux 8 outR inBClq embReqs 20 8 [] 0 = true
  have h_55556 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_555565 ok_555566 ok_555567 ok_555568 ok_555569
  have h_55557 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_555575 ok_555576 ok_555577 ok_555578 ok_555579
  have h_5555 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 5] 0 = true :=
    enumDegDPAux_of_vals ok_55555 (enumTryVal_of_cont h_55556) (enumTryVal_of_cont h_55557) ok_55558 ok_55559
  have h_55566 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_555665 ok_555666 ok_555667 ok_555668 ok_555669
  have h_55567 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_555675 ok_555676 ok_555677 ok_555678 ok_555679
  have h_5556 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_55565 (enumTryVal_of_cont h_55566) (enumTryVal_of_cont h_55567) ok_55568 ok_55569
  have h_55575 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_555755 ok_555756 ok_555757 ok_555758 ok_555759
  have h_55576 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_555765 ok_555766 ok_555767 ok_555768 ok_555769
  have h_5557 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55575) (enumTryVal_of_cont h_55576) ok_55577 ok_55578 ok_55579
  have h_555 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5555) (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) ok_5558 ok_5559
  have h_55656 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_556565 ok_556566 ok_556567 ok_556568 ok_556569
  have h_55657 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_556575 ok_556576 ok_556577 ok_556578 ok_556579
  have h_5565 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_55655 (enumTryVal_of_cont h_55656) (enumTryVal_of_cont h_55657) ok_55658 ok_55659
  have h_55665 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_556655 ok_556656 ok_556657 ok_556658 ok_556659
  have h_55666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_556665 ok_556666 ok_556667 ok_556668 ok_556669
  have h_556675 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 5, 6, 6, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5566755 ok_5566756 ok_5566757 ok_5566758 ok_5566759
  have h_55667 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_556675) ok_556676 ok_556677 ok_556678 ok_556679
  have h_5566 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55665) (enumTryVal_of_cont h_55666) (enumTryVal_of_cont h_55667) ok_55668 ok_55669
  have h_55675 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_556755 ok_556756 ok_556757 ok_556758 ok_556759
  have h_55676 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_556765 ok_556766 ok_556767 ok_556768 ok_556769
  have h_5567 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55675) (enumTryVal_of_cont h_55676) ok_55677 ok_55678 ok_55679
  have h_5568 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_55685 ok_55686 ok_55687 ok_55688 ok_55689
  have h_5569 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 6, 9] 0 = true :=
    enumDegDPAux_of_vals ok_55695 ok_55696 ok_55697 ok_55698 ok_55699
  have h_556 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5565) (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) (enumTryVal_of_cont h_5568) (enumTryVal_of_cont h_5569)
  have h_55756 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_557565 ok_557566 ok_557567 ok_557568 ok_557569
  have h_55757 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_557575 ok_557576 ok_557577 ok_557578 ok_557579
  have h_5575 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_55755 (enumTryVal_of_cont h_55756) (enumTryVal_of_cont h_55757) ok_55758 ok_55759
  have h_55765 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_557655 ok_557656 ok_557657 ok_557658 ok_557659
  have h_55766 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 5, 7, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_557665 ok_557666 ok_557667 ok_557668 ok_557669
  have h_5576 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55765) (enumTryVal_of_cont h_55766) ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_5578 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 5, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_55785 ok_55786 ok_55787 ok_55788 ok_55789
  have h_557 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) (enumTryVal_of_cont h_5577) (enumTryVal_of_cont h_5578) ok_5579
  have h_558 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5585 ok_5586 ok_5587 ok_5588 ok_5589
  have h_559 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 5, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5595 ok_5596 ok_5597 ok_5598 ok_5599
  have h_55 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) (enumTryVal_of_cont h_558) (enumTryVal_of_cont h_559)
  have h_56566 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_565665 ok_565666 ok_565667 ok_565668 ok_565669
  have h_56567 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_565675 ok_565676 ok_565677 ok_565678 ok_565679
  have h_5656 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56565 (enumTryVal_of_cont h_56566) (enumTryVal_of_cont h_56567) ok_56568 ok_56569
  have h_56576 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_565765 ok_565766 ok_565767 ok_565768 ok_565769
  have h_5657 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56575 (enumTryVal_of_cont h_56576) ok_56577 ok_56578 ok_56579
  have h_565 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) ok_5658 ok_5659
  have h_56656 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_566565 ok_566566 ok_566567 ok_566568 ok_566569
  have h_56657 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_566575 ok_566576 ok_566577 ok_566578 ok_566579
  have h_5665 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_56655 (enumTryVal_of_cont h_56656) (enumTryVal_of_cont h_56657) ok_56658 ok_56659
  have h_5666666 : enumDegDPAux 8 outR inBClq embReqs 20 1 [5, 6, 6, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56666665 ok_56666666 ok_56666667 ok_56666668 ok_56666669
  have h_566666 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5666665 (enumTryVal_of_cont h_5666666) ok_5666667 ok_5666668 ok_5666669
  have h_56666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_566665 (enumTryVal_of_cont h_566666) ok_566667 ok_566668 ok_566669
  have h_566676 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5666765 ok_5666766 ok_5666767 ok_5666768 ok_5666769
  have h_56667 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_566675 (enumTryVal_of_cont h_566676) ok_566677 ok_566678 ok_566679
  have h_5666 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56665 (enumTryVal_of_cont h_56666) (enumTryVal_of_cont h_56667) ok_56668 ok_56669
  have h_566757 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_5667575 ok_5667576 ok_5667577 ok_5667578 ok_5667579
  have h_56675 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_566755 ok_566756 (enumTryVal_of_cont h_566757) ok_566758 ok_566759
  have h_566766 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 6, 7, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5667665 ok_5667666 ok_5667667 ok_5667668 ok_5667669
  have h_56676 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_566765 (enumTryVal_of_cont h_566766) ok_566767 ok_566768 ok_566769
  have h_5667 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_56675) (enumTryVal_of_cont h_56676) ok_56677 ok_56678 ok_56679
  have h_5668 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_56685 ok_56686 ok_56687 ok_56688 ok_56689
  have h_5669 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 6, 9] 0 = true :=
    enumDegDPAux_of_vals ok_56695 ok_56696 ok_56697 ok_56698 ok_56699
  have h_566 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5665) (enumTryVal_of_cont h_5666) (enumTryVal_of_cont h_5667) (enumTryVal_of_cont h_5668) (enumTryVal_of_cont h_5669)
  have h_567576 : enumDegDPAux 8 outR inBClq embReqs 20 2 [5, 6, 7, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5675765 ok_5675766 ok_5675767 ok_5675768 ok_5675769
  have h_56757 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_567575 (enumTryVal_of_cont h_567576) ok_567577 ok_567578 ok_567579
  have h_5675 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_56755 ok_56756 (enumTryVal_of_cont h_56757) ok_56758 ok_56759
  have h_56766 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 6, 7, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_567665 ok_567666 ok_567667 ok_567668 ok_567669
  have h_5676 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56765 (enumTryVal_of_cont h_56766) ok_56767 ok_56768 ok_56769
  have h_5677 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56775 ok_56776 ok_56777 ok_56778 ok_56779
  have h_5678 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_56785 ok_56786 ok_56787 ok_56788 ok_56789
  have h_5679 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 7, 9] 0 = true :=
    enumDegDPAux_of_vals ok_56795 ok_56796 ok_56797 ok_56798 ok_56799
  have h_567 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5675) (enumTryVal_of_cont h_5676) (enumTryVal_of_cont h_5677) (enumTryVal_of_cont h_5678) (enumTryVal_of_cont h_5679)
  have h_5686 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 8, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56865 ok_56866 ok_56867 ok_56868 ok_56869
  have h_5687 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 8, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56875 ok_56876 ok_56877 ok_56878 ok_56879
  have h_5688 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 8, 8] 0 = true :=
    enumDegDPAux_of_vals ok_56885 ok_56886 ok_56887 ok_56888 ok_56889
  have h_5689 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 8, 9] 0 = true :=
    enumDegDPAux_of_vals ok_56895 ok_56896 ok_56897 ok_56898 ok_56899
  have h_568 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5685 (enumTryVal_of_cont h_5686) (enumTryVal_of_cont h_5687) (enumTryVal_of_cont h_5688) (enumTryVal_of_cont h_5689)
  have h_5696 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 9, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56965 ok_56966 ok_56967 ok_56968 ok_56969
  have h_5697 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 9, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56975 ok_56976 ok_56977 ok_56978 ok_56979
  have h_5698 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 9, 8] 0 = true :=
    enumDegDPAux_of_vals ok_56985 ok_56986 ok_56987 ok_56988 ok_56989
  have h_5699 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 6, 9, 9] 0 = true :=
    enumDegDPAux_of_vals ok_56995 ok_56996 ok_56997 ok_56998 ok_56999
  have h_569 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 6, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5695 (enumTryVal_of_cont h_5696) (enumTryVal_of_cont h_5697) (enumTryVal_of_cont h_5698) (enumTryVal_of_cont h_5699)
  have h_56 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) (enumTryVal_of_cont h_567) (enumTryVal_of_cont h_568) (enumTryVal_of_cont h_569)
  have h_57576 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_575765 ok_575766 ok_575767 ok_575768 ok_575769
  have h_5757 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_57575 (enumTryVal_of_cont h_57576) ok_57577 ok_57578 ok_57579
  have h_575 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5755 ok_5756 (enumTryVal_of_cont h_5757) ok_5758 ok_5759
  have h_57666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [5, 7, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_576665 ok_576666 ok_576667 ok_576668 ok_576669
  have h_5766 : enumDegDPAux 8 outR inBClq embReqs 20 4 [5, 7, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_57665 (enumTryVal_of_cont h_57666) ok_57667 ok_57668 ok_57669
  have h_576 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5765 (enumTryVal_of_cont h_5766) ok_5767 ok_5768 ok_5769
  have h_577 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_5775 ok_5776 ok_5777 ok_5778 ok_5779
  have h_578 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5785 ok_5786 ok_5787 ok_5788 ok_5789
  have h_579 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 7, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5795 ok_5796 ok_5797 ok_5798 ok_5799
  have h_57 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_575) (enumTryVal_of_cont h_576) (enumTryVal_of_cont h_577) (enumTryVal_of_cont h_578) (enumTryVal_of_cont h_579)
  have h_586 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 8, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5865 ok_5866 ok_5867 ok_5868 ok_5869
  have h_587 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 8, 7] 0 = true :=
    enumDegDPAux_of_vals ok_5875 ok_5876 ok_5877 ok_5878 ok_5879
  have h_588 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 8, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5885 ok_5886 ok_5887 ok_5888 ok_5889
  have h_589 : enumDegDPAux 8 outR inBClq embReqs 20 5 [5, 8, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5895 ok_5896 ok_5897 ok_5898 ok_5899
  have h_58 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 8] 0 = true :=
    enumDegDPAux_of_vals ok_585 (enumTryVal_of_cont h_586) (enumTryVal_of_cont h_587) (enumTryVal_of_cont h_588) (enumTryVal_of_cont h_589)
  have h_59 : enumDegDPAux 8 outR inBClq embReqs 20 6 [5, 9] 0 = true :=
    enumDegDPAux_of_vals ok_595 ok_596 ok_597 ok_598 ok_599
  have h_5 : enumDegDPAux 8 outR inBClq embReqs 20 7 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) (enumTryVal_of_cont h_57) (enumTryVal_of_cont h_58) (enumTryVal_of_cont h_59)
  have h_6666666 : enumDegDPAux 8 outR inBClq embReqs 20 1 [6, 6, 6, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_66666665 ok_66666666 ok_66666667 ok_66666668 ok_66666669
  have h_666666 : enumDegDPAux 8 outR inBClq embReqs 20 2 [6, 6, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_6666665 (enumTryVal_of_cont h_6666666) ok_6666667 ok_6666668 ok_6666669
  have h_66666 : enumDegDPAux 8 outR inBClq embReqs 20 3 [6, 6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_666665 (enumTryVal_of_cont h_666666) ok_666667 ok_666668 ok_666669
  have h_6666 : enumDegDPAux 8 outR inBClq embReqs 20 4 [6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_66665 (enumTryVal_of_cont h_66666) ok_66667 ok_66668 ok_66669
  have h_666 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_6665 (enumTryVal_of_cont h_6666) ok_6667 ok_6668 ok_6669
  have h_667 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_6675 ok_6676 ok_6677 ok_6678 ok_6679
  have h_668 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_6685 ok_6686 ok_6687 ok_6688 ok_6689
  have h_66 : enumDegDPAux 8 outR inBClq embReqs 20 6 [6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_665 (enumTryVal_of_cont h_666) (enumTryVal_of_cont h_667) (enumTryVal_of_cont h_668) ok_669
  have h_677 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_6775 ok_6776 ok_6777 ok_6778 ok_6779
  have h_678 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_6785 ok_6786 ok_6787 ok_6788 ok_6789
  have h_679 : enumDegDPAux 8 outR inBClq embReqs 20 5 [6, 7, 9] 0 = true :=
    enumDegDPAux_of_vals ok_6795 ok_6796 ok_6797 ok_6798 ok_6799
  have h_67 : enumDegDPAux 8 outR inBClq embReqs 20 6 [6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_675 ok_676 (enumTryVal_of_cont h_677) (enumTryVal_of_cont h_678) (enumTryVal_of_cont h_679)
  have h_68 : enumDegDPAux 8 outR inBClq embReqs 20 6 [6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_685 ok_686 ok_687 ok_688 ok_689
  have h_6 : enumDegDPAux 8 outR inBClq embReqs 20 7 [6] 0 = true :=
    enumDegDPAux_of_vals ok_65 (enumTryVal_of_cont h_66) (enumTryVal_of_cont h_67) (enumTryVal_of_cont h_68) ok_69
  have h_7 : enumDegDPAux 8 outR inBClq embReqs 20 7 [7] 0 = true :=
    enumDegDPAux_of_vals ok_75 ok_76 ok_77 ok_78 ok_79
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) (enumTryVal_of_cont h_6) (enumTryVal_of_cont h_7) ok_8 ok_9

end H9D08
