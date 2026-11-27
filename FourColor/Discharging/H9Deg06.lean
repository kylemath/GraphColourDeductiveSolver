import H9Deg06_0
import H9Deg06_1

/-!
# H9Deg06: Witness-Free Circular FST DP Discharging Shard for Degree `6`

Combines `2` cost-balanced prefix-parallel Circular FST DP shards (`H9Deg06_0..1`)
covering all `1505` canonical link words (`4793` B&B nodes) using `11` topological
embedding patterns (`expandTopoEmbs` -> `11` concrete). Zero `B2Node` trees, zero gauges,
zero `native_decide`, zero `sorry`.
-/

namespace H9D06
open DampedB2Core H9CircularDP

theorem ok_dp : checkDegDP 6 outR inB embs = true := by
  change enumDegDPAux 6 outR inBClq embReqs 0 6 [] 0 = true
  have h_55 : enumDegDPAux 6 outR inBClq embReqs 0 4 [5, 5] 0 = true :=
    enumDegDPAux_of_vals ok_555 ok_556 ok_557 ok_558 ok_559
  have h_566 : enumDegDPAux 6 outR inBClq embReqs 0 3 [5, 6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_5665 ok_5666 ok_5667 ok_5668 ok_5669
  have h_56 : enumDegDPAux 6 outR inBClq embReqs 0 4 [5, 6] 0 = true :=
    enumDegDPAux_of_vals ok_565 (enumTryVal_of_cont h_566) ok_567 ok_568 ok_569
  have h_5 : enumDegDPAux 6 outR inBClq embReqs 0 5 [5] 0 = true :=
    enumDegDPAux_of_vals (enumTryVal_of_cont h_55) (enumTryVal_of_cont h_56) ok_57 ok_58 ok_59
  have h_66 : enumDegDPAux 6 outR inBClq embReqs 0 4 [6, 6] 0 = true :=
    enumDegDPAux_of_vals ok_665 ok_666 ok_667 ok_668 ok_669
  have h_6 : enumDegDPAux 6 outR inBClq embReqs 0 5 [6] 0 = true :=
    enumDegDPAux_of_vals ok_65 (enumTryVal_of_cont h_66) ok_67 ok_68 ok_69
  exact enumDegDPAux_of_vals (enumTryVal_of_cont h_5) (enumTryVal_of_cont h_6) ok_7 ok_8 ok_9

end H9D06
