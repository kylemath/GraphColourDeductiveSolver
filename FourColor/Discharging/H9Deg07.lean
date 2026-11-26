import H9Deg07_0
import H9Deg07_1
import H9Deg07_2
import H9Deg07_3
import H9Deg07_4
import H9Deg07_5
import H9Deg07_6
import H9Deg07_7
import H9Deg07_8
import H9Deg07_9
import H9Deg07_10
import H9Deg07_11
import H9Deg07_12
import H9Deg07_13
import H9Deg07_14
import H9Deg07_15
import H9Deg07_16
import H9Deg07_17

/-!
# H9Deg07: Witness-Free Circular FST DP Discharging Shard for Degree `7`

Combines `18` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg07_0..17`)
covering all `5895` canonical link words (`185018` B&B nodes) using `391` topological
embedding patterns (`expandTopoEmbs` -> `509` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D07
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 7 outR inB embs = true := by
  change enumDegDPAux 7 outR inBClq embReqs 10 7 [] 0 = true
  have h_5556 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_55565 ok_55566 ok_55567 ok_55568 ok_55569
  have h_5557 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_55575 ok_55576 ok_55577 ok_55578 ok_55579
  have h_555 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5555 (enumTryVal_of_cont h_5556) (enumTryVal_of_cont h_5557) ok_5558 ok_5559
  have h_5566 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_55665 ok_55666 ok_55667 ok_55668 ok_55669
  have h_5567 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_55675 ok_55676 ok_55677 ok_55678 ok_55679
  have h_556 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5565 (enumTryVal_of_cont h_5566) (enumTryVal_of_cont h_5567) ok_5568 ok_5569
  have h_5575 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_55755 ok_55756 ok_55757 ok_55758 ok_55759
  have h_5576 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_55765 ok_55766 ok_55767 ok_55768 ok_55769
  have h_5577 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 5, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_55775 ok_55776 ok_55777 ok_55778 ok_55779
  have h_557 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5575) (enumTryVal_of_cont h_5576) (enumTryVal_of_cont h_5577) ok_5578 ok_5579
  have h_558 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 5, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5585 ok_5586 ok_5587 ok_5588 ok_5589
  have h_55 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_555) (enumTryVal_of_cont h_556) (enumTryVal_of_cont h_557) (enumTryVal_of_cont h_558) ok_559
  have h_5656 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56565 ok_56566 ok_56567 ok_56568 ok_56569
  have h_5657 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56575 ok_56576 ok_56577 ok_56578 ok_56579
  have h_565 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5655 (enumTryVal_of_cont h_5656) (enumTryVal_of_cont h_5657) ok_5658 ok_5659
  have h_5666 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56665 ok_56666 ok_56667 ok_56668 ok_56669
  have h_5667 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56675 ok_56676 ok_56677 ok_56678 ok_56679
  have h_5668 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_56685 ok_56686 ok_56687 ok_56688 ok_56689
  have h_5669 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 6, 9] 0 = true :=
    enumDegDPAux_of_vals ok_56695 ok_56696 ok_56697 ok_56698 ok_56699
  have h_566 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5665 (enumTryVal_of_cont h_5666) (enumTryVal_of_cont h_5667) (enumTryVal_of_cont h_5668) (enumTryVal_of_cont h_5669)
  have h_5675 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_56755 ok_56756 ok_56757 ok_56758 ok_56759
  have h_5676 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_56765 ok_56766 ok_56767 ok_56768 ok_56769
  have h_5677 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 6, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_56775 ok_56776 ok_56777 ok_56778 ok_56779
  have h_567 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_5675) (enumTryVal_of_cont h_5676) (enumTryVal_of_cont h_5677) ok_5678 ok_5679
  have h_568 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5685 ok_5686 ok_5687 ok_5688 ok_5689
  have h_569 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 6, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5695 ok_5696 ok_5697 ok_5698 ok_5699
  have h_56 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 6] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_565) (enumTryVal_of_cont h_566) (enumTryVal_of_cont h_567) (enumTryVal_of_cont h_568) (enumTryVal_of_cont h_569)
  have h_5757 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 5, 7] 0 = true :=
    enumDegDPAux_of_vals ok_57575 ok_57576 ok_57577 ok_57578 ok_57579
  have h_575 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 5] 0 = true :=
    enumDegDPAux_of_vals ok_5755 ok_5756 (enumTryVal_of_cont h_5757) ok_5758 ok_5759
  have h_5766 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_57665 ok_57666 ok_57667 ok_57668 ok_57669
  have h_5767 : enumDegDPAux 7 outR inBClq embReqs 10 3 [5, 7, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_57675 ok_57676 ok_57677 ok_57678 ok_57679
  have h_576 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5765 (enumTryVal_of_cont h_5766) (enumTryVal_of_cont h_5767) ok_5768 ok_5769
  have h_577 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_5775 ok_5776 ok_5777 ok_5778 ok_5779
  have h_578 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5785 ok_5786 ok_5787 ok_5788 ok_5789
  have h_579 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 7, 9] 0 = true :=
    enumDegDPAux_of_vals ok_5795 ok_5796 ok_5797 ok_5798 ok_5799
  have h_57 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 7] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_575) (enumTryVal_of_cont h_576) (enumTryVal_of_cont h_577) (enumTryVal_of_cont h_578) (enumTryVal_of_cont h_579)
  have h_586 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 8, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5865 ok_5866 ok_5867 ok_5868 ok_5869
  have h_587 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 8, 7] 0 = true :=
    enumDegDPAux_of_vals ok_5875 ok_5876 ok_5877 ok_5878 ok_5879
  have h_588 : enumDegDPAux 7 outR inBClq embReqs 10 4 [5, 8, 8] 0 = true :=
    enumDegDPAux_of_vals ok_5885 ok_5886 ok_5887 ok_5888 ok_5889
  have h_58 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 8] 0 = true :=
    enumDegDPAux_of_vals ok_585 (enumTryVal_of_cont h_586) (enumTryVal_of_cont h_587) (enumTryVal_of_cont h_588) ok_589
  have h_59 : enumDegDPAux 7 outR inBClq embReqs 10 5 [5, 9] 0 = true :=
    enumDegDPAux_of_vals ok_595 ok_596 ok_597 ok_598 ok_599
  have h_5 : enumDegDPAux 7 outR inBClq embReqs 10 6 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) (enumTryVal_of_cont h_57) (enumTryVal_of_cont h_58) (enumTryVal_of_cont h_59)
  have h_6666 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_66665 ok_66666 ok_66667 ok_66668 ok_66669
  have h_6667 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_66675 ok_66676 ok_66677 ok_66678 ok_66679
  have h_666 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_6665 (enumTryVal_of_cont h_6666) (enumTryVal_of_cont h_6667) ok_6668 ok_6669
  have h_6676 : enumDegDPAux 7 outR inBClq embReqs 10 3 [6, 6, 7, 6] 0 = true :=
    enumDegDPAux_of_vals ok_66765 ok_66766 ok_66767 ok_66768 ok_66769
  have h_667 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_6675 (enumTryVal_of_cont h_6676) ok_6677 ok_6678 ok_6679
  have h_66 : enumDegDPAux 7 outR inBClq embReqs 10 5 [6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_665 (enumTryVal_of_cont h_666) (enumTryVal_of_cont h_667) ok_668 ok_669
  have h_677 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 7, 7] 0 = true :=
    enumDegDPAux_of_vals ok_6775 ok_6776 ok_6777 ok_6778 ok_6779
  have h_678 : enumDegDPAux 7 outR inBClq embReqs 10 4 [6, 7, 8] 0 = true :=
    enumDegDPAux_of_vals ok_6785 ok_6786 ok_6787 ok_6788 ok_6789
  have h_67 : enumDegDPAux 7 outR inBClq embReqs 10 5 [6, 7] 0 = true :=
    enumDegDPAux_of_vals ok_675 ok_676 (enumTryVal_of_cont h_677) (enumTryVal_of_cont h_678) ok_679
  have h_68 : enumDegDPAux 7 outR inBClq embReqs 10 5 [6, 8] 0 = true :=
    enumDegDPAux_of_vals ok_685 ok_686 ok_687 ok_688 ok_689
  have h_6 : enumDegDPAux 7 outR inBClq embReqs 10 6 [6] 0 = true :=
    enumDegDPAux_of_vals ok_65 (enumTryVal_of_cont h_66) (enumTryVal_of_cont h_67) (enumTryVal_of_cont h_68) ok_69
  have h_7 : enumDegDPAux 7 outR inBClq embReqs 10 6 [7] 0 = true :=
    enumDegDPAux_of_vals ok_75 ok_76 ok_77 ok_78 ok_79
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) (enumTryVal_of_cont h_6) (enumTryVal_of_cont h_7) ok_8 ok_9

end H9D07
