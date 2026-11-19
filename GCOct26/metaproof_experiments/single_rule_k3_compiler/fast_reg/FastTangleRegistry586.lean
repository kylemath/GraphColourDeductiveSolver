import TangleCore
import TangleTables74
import FastTangleCerts586
import K3SynthDict74
import FastTangleBridge

/-!
# FastTangleRegistry586: Concrete Unconditional 586- and 585-Configuration `TangleRegistry`
  & End-to-End `SphericalMap` / `PlaneMap` Four-Colorability Theorems
-/

namespace FastTangleRegistry586
open SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleData586 FastTangleCerts586 FastTangleBridge

theorem dict74Exec_toTE_valid : TangleEngine.checkPrimeDictValid dict74Exec.toTE = true := by
  rw [checkPrimeDictValid_eq]; exact K3SynthDict74.dict74Exec_valid_from_seedK3

def fastEntry_0 : TangleDEntry :=
  mkFastLinearDEntry 0 dict74Exec word_0 cf_0 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_0
def fastEntry_1 : TangleDEntry :=
  mkFastLinearDEntry 1 dict74Exec word_1 cf_1 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_1
def fastEntry_2 : TangleDEntry :=
  mkFastLinearDEntry 2 dict74Exec word_2 cf_2 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_2
def fastEntry_3 : TangleCEntryM :=
  mkFastLinearCEntryM 3 dict74Exec word_3 ms_3 cf_3 eqR_3 eqI_3 lbl_3 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_3
def fastEntry_4 : TangleDEntry :=
  mkFastLinearDEntry 4 dict74Exec word_4 cf_4 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_4
def fastEntry_5 : TangleDEntry :=
  mkFastLinearDEntry 5 dict74Exec word_5 cf_5 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_5
def fastEntry_6 : TangleDEntry :=
  mkFastLinearDEntry 6 dict74Exec word_6 cf_6 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_6
def fastEntry_7 : TangleDEntry :=
  mkFastBowtieDEntry 7 dict74Exec bword_7 cf_7 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_7
def fastEntry_8 : TangleDEntry :=
  mkFastLinearDEntry 8 dict74Exec word_8 cf_8 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_8
def fastEntry_9 : TangleDEntry :=
  mkFastLinearDEntry 9 dict74Exec word_9 cf_9 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_9
def fastEntry_10 : TangleCEntryM :=
  mkFastLinearCEntryM 10 dict74Exec word_10 ms_10 cf_10 eqR_10 eqI_10 lbl_10 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_10
def fastEntry_11 : TangleDEntry :=
  mkFastWheelDEntry 11 cf_11 cert_11
def fastEntry_12 : TangleDEntry :=
  mkFastLinearDEntry 12 dict74Exec word_12 cf_12 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_12
def fastEntry_13 : TangleDEntry :=
  mkFastLinearDEntry 13 dict74Exec word_13 cf_13 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_13
def fastEntry_14 : TangleCEntryM :=
  mkFastLinearCEntryM 14 dict74Exec word_14 ms_14 cf_14 eqR_14 eqI_14 lbl_14 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_14
def fastEntry_15 : TangleDEntry :=
  mkFastLinearDEntry 15 dict74Exec word_15 cf_15 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_15
def fastEntry_16 : TangleDEntry :=
  mkFastLinearDEntry 16 dict74Exec word_16 cf_16 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_16
def fastEntry_17 : TangleDEntry :=
  mkFastLinearDEntry 17 dict74Exec word_17 cf_17 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_17
def fastEntry_18 : TangleDEntry :=
  mkFastBowtieDEntry 18 dict74Exec bword_18 cf_18 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_18
def fastEntry_20 : TangleDEntry :=
  mkFastWheelDEntry 20 cf_20 cert_20
def fastEntry_21 : TangleDEntry :=
  mkFastLinearDEntry 21 dict74Exec word_21 cf_21 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_21
def fastEntry_22 : TangleCEntryM :=
  mkFastLinearCEntryM 22 dict74Exec word_22 ms_22 cf_22 eqR_22 eqI_22 lbl_22 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_22
def fastEntry_23 : TangleDEntry :=
  mkFastLinearDEntry 23 dict74Exec word_23 cf_23 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_23
def fastEntry_24 : TangleDEntry :=
  mkFastLinearDEntry 24 dict74Exec word_24 cf_24 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_24
def fastEntry_25 : TangleCEntryF :=
  mkFastLinearCEntryF 25 dict74Exec word_25 ms_25 cf_25 eqR_25 eqI_25 lbl_25 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_25
def fastEntry_26 : TangleDEntry :=
  mkFastLinearDEntry 26 dict74Exec word_26 cf_26 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_26
def fastEntry_27 : TangleDEntry :=
  mkFastLinearDEntry 27 dict74Exec word_27 cf_27 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_27
def fastEntry_28 : TangleCEntryM :=
  mkFastLinearCEntryM 28 dict74Exec word_28 ms_28 cf_28 eqR_28 eqI_28 lbl_28 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_28
def fastEntry_29 : TangleDEntry :=
  mkFastLinearDEntry 29 dict74Exec word_29 cf_29 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_29
def fastEntry_30 : TangleDEntry :=
  mkFastLinearDEntry 30 dict74Exec word_30 cf_30 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_30
def fastEntry_31 : TangleCEntryF :=
  mkFastLinearCEntryF 31 dict74Exec word_31 ms_31 cf_31 eqR_31 eqI_31 lbl_31 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_31
def fastEntry_32 : TangleDEntry :=
  mkFastLinearDEntry 32 dict74Exec word_32 cf_32 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_32
def fastEntry_33 : TangleCEntryF :=
  mkFastLinearCEntryF 33 dict74Exec word_33 ms_33 cf_33 eqR_33 eqI_33 lbl_33 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_33
def fastEntry_34 : TangleCEntryF :=
  mkFastLinearCEntryF 34 dict74Exec word_34 ms_34 cf_34 eqR_34 eqI_34 lbl_34 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_34
def fastEntry_35 : TangleCEntryF :=
  mkFastLinearCEntryF 35 dict74Exec word_35 ms_35 cf_35 eqR_35 eqI_35 lbl_35 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_35
def fastEntry_36 : TangleDEntry :=
  mkFastLinearDEntry 36 dict74Exec word_36 cf_36 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_36
def fastEntry_37 : TangleDEntry :=
  mkFastLinearDEntry 37 dict74Exec word_37 cf_37 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_37
def fastEntry_38 : TangleCEntryM :=
  mkFastLinearCEntryM 38 dict74Exec word_38 ms_38 cf_38 eqR_38 eqI_38 lbl_38 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_38
def fastEntry_39 : TangleCEntryM :=
  mkFastLinearCEntryM 39 dict74Exec word_39 ms_39 cf_39 eqR_39 eqI_39 lbl_39 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_39
def fastEntry_40 : TangleDEntry :=
  mkFastLinearDEntry 40 dict74Exec word_40 cf_40 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_40
def fastEntry_41 : TangleCEntryF :=
  mkFastLinearCEntryF 41 dict74Exec word_41 ms_41 cf_41 eqR_41 eqI_41 lbl_41 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_41
def fastEntry_42 : TangleCEntryF :=
  mkFastLinearCEntryF 42 dict74Exec word_42 ms_42 cf_42 eqR_42 eqI_42 lbl_42 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_42
def fastEntry_43 : TangleDEntry :=
  mkFastLinearDEntry 43 dict74Exec word_43 cf_43 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_43
def fastEntry_44 : TangleDEntry :=
  mkFastLinearDEntry 44 dict74Exec word_44 cf_44 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_44
def fastEntry_45 : TangleDEntry :=
  mkFastLinearDEntry 45 dict74Exec word_45 cf_45 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_45
def fastEntry_46 : TangleCEntryF :=
  mkFastLinearCEntryF 46 dict74Exec word_46 ms_46 cf_46 eqR_46 eqI_46 lbl_46 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_46
def fastEntry_47 : TangleDEntry :=
  mkFastLinearDEntry 47 dict74Exec word_47 cf_47 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_47
def fastEntry_48 : TangleCEntryF :=
  mkFastLinearCEntryF 48 dict74Exec word_48 ms_48 cf_48 eqR_48 eqI_48 lbl_48 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_48
def fastEntry_49 : TangleDEntry :=
  mkFastLinearDEntry 49 dict74Exec word_49 cf_49 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_49
def fastEntry_50 : TangleDEntry :=
  mkFastLinearDEntry 50 dict74Exec word_50 cf_50 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_50
def fastEntry_51 : TangleCEntryF :=
  mkFastLinearCEntryF 51 dict74Exec word_51 ms_51 cf_51 eqR_51 eqI_51 lbl_51 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_51
def fastEntry_52 : TangleDEntry :=
  mkFastLinearDEntry 52 dict74Exec word_52 cf_52 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_52
def fastEntry_53 : TangleCEntryF :=
  mkFastLinearCEntryF 53 dict74Exec word_53 ms_53 cf_53 eqR_53 eqI_53 lbl_53 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_53
def fastEntry_54 : TangleCEntryF :=
  mkFastLinearCEntryF 54 dict74Exec word_54 ms_54 cf_54 eqR_54 eqI_54 lbl_54 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_54
def fastEntry_55 : TangleCEntryF :=
  mkFastLinearCEntryF 55 dict74Exec word_55 ms_55 cf_55 eqR_55 eqI_55 lbl_55 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_55
def fastEntry_56 : TangleDEntry :=
  mkFastLinearDEntry 56 dict74Exec word_56 cf_56 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_56
def fastEntry_57 : TangleCEntryF :=
  mkFastLinearCEntryF 57 dict74Exec word_57 ms_57 cf_57 eqR_57 eqI_57 lbl_57 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_57
def fastEntry_58 : TangleDEntry :=
  mkFastLinearDEntry 58 dict74Exec word_58 cf_58 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_58
def fastEntry_59 : TangleCEntryF :=
  mkFastLinearCEntryF 59 dict74Exec word_59 ms_59 cf_59 eqR_59 eqI_59 lbl_59 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_59
def fastEntry_60 : TangleDEntry :=
  mkFastLinearDEntry 60 dict74Exec word_60 cf_60 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_60
def fastEntry_61 : TangleCEntryM :=
  mkFastLinearCEntryM 61 dict74Exec word_61 ms_61 cf_61 eqR_61 eqI_61 lbl_61 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_61
def fastEntry_62 : TangleCEntryF :=
  mkFastLinearCEntryF 62 dict74Exec word_62 ms_62 cf_62 eqR_62 eqI_62 lbl_62 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_62
def fastEntry_63 : TangleCEntryM :=
  mkFastLinearCEntryM 63 dict74Exec word_63 ms_63 cf_63 eqR_63 eqI_63 lbl_63 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_63
def fastEntry_64 : TangleDEntry :=
  mkFastLinearDEntry 64 dict74Exec word_64 cf_64 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_64
def fastEntry_65 : TangleCEntryM :=
  mkFastLinearCEntryM 65 dict74Exec word_65 ms_65 cf_65 eqR_65 eqI_65 lbl_65 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_65
def fastEntry_66 : TangleDEntry :=
  mkFastLinearDEntry 66 dict74Exec word_66 cf_66 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_66
def fastEntry_67 : TangleDEntry :=
  mkFastLinearDEntry 67 dict74Exec word_67 cf_67 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_67
def fastEntry_68 : TangleDEntry :=
  mkFastLinearDEntry 68 dict74Exec word_68 cf_68 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_68
def fastEntry_69 : TangleDEntry :=
  mkFastLinearDEntry 69 dict74Exec word_69 cf_69 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_69
def fastEntry_70 : TangleDEntry :=
  mkFastLinearDEntry 70 dict74Exec word_70 cf_70 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_70
def fastEntry_71 : TangleDEntry :=
  mkFastLinearDEntry 71 dict74Exec word_71 cf_71 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_71
def fastEntry_72 : TangleCEntryF :=
  mkFastLinearCEntryF 72 dict74Exec word_72 ms_72 cf_72 eqR_72 eqI_72 lbl_72 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_72
def fastEntry_73 : TangleCEntryF :=
  mkFastLinearCEntryF 73 dict74Exec word_73 ms_73 cf_73 eqR_73 eqI_73 lbl_73 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_73
def fastEntry_74 : TangleCEntryF :=
  mkFastLinearCEntryF 74 dict74Exec word_74 ms_74 cf_74 eqR_74 eqI_74 lbl_74 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_74
def fastEntry_75 : TangleDEntry :=
  mkFastLinearDEntry 75 dict74Exec word_75 cf_75 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_75
def fastEntry_76 : TangleDEntry :=
  mkFastBowtieDEntry 76 dict74Exec bword_76 cf_76 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_76
def fastEntry_78 : TangleDEntry :=
  mkFastLinearDEntry 78 dict74Exec word_78 cf_78 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_78
def fastEntry_79 : TangleCEntryF :=
  mkFastLinearCEntryF 79 dict74Exec word_79 ms_79 cf_79 eqR_79 eqI_79 lbl_79 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_79
def fastEntry_80 : TangleDEntry :=
  mkFastLinearDEntry 80 dict74Exec word_80 cf_80 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_80
def fastEntry_81 : TangleDEntry :=
  mkFastLinearDEntry 81 dict74Exec word_81 cf_81 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_81
def fastEntry_82 : TangleCEntryM :=
  mkFastLinearCEntryM 82 dict74Exec word_82 ms_82 cf_82 eqR_82 eqI_82 lbl_82 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_82
def fastEntry_83 : TangleDEntry :=
  mkFastLinearDEntry 83 dict74Exec word_83 cf_83 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_83
def fastEntry_84 : TangleDEntry :=
  mkFastLinearDEntry 84 dict74Exec word_84 cf_84 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_84
def fastEntry_85 : TangleDEntry :=
  mkFastLinearDEntry 85 dict74Exec word_85 cf_85 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_85
def fastEntry_86 : TangleDEntry :=
  mkFastLinearDEntry 86 dict74Exec word_86 cf_86 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_86
def fastEntry_87 : TangleDEntry :=
  mkFastLinearDEntry 87 dict74Exec word_87 cf_87 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_87
def fastEntry_88 : TangleCEntryM :=
  mkFastLinearCEntryM 88 dict74Exec word_88 ms_88 cf_88 eqR_88 eqI_88 lbl_88 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_88
def fastEntry_89 : TangleCEntryM :=
  mkFastLinearCEntryM 89 dict74Exec word_89 ms_89 cf_89 eqR_89 eqI_89 lbl_89 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_89
def fastEntry_90 : TangleDEntry :=
  mkFastLinearDEntry 90 dict74Exec word_90 cf_90 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_90
def fastEntry_91 : TangleDEntry :=
  mkFastLinearDEntry 91 dict74Exec word_91 cf_91 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_91
def fastEntry_92 : TangleDEntry :=
  mkFastLinearDEntry 92 dict74Exec word_92 cf_92 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_92
def fastEntry_94 : TangleCEntryF :=
  mkFastLinearCEntryF 94 dict74Exec word_94 ms_94 cf_94 eqR_94 eqI_94 lbl_94 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_94
def fastEntry_95 : TangleCEntryF :=
  mkFastLinearCEntryF 95 dict74Exec word_95 ms_95 cf_95 eqR_95 eqI_95 lbl_95 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_95
def fastEntry_96 : TangleDEntry :=
  mkFastLinearDEntry 96 dict74Exec word_96 cf_96 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_96
def fastEntry_97 : TangleDEntry :=
  mkFastLinearDEntry 97 dict74Exec word_97 cf_97 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_97
def fastEntry_98 : TangleDEntry :=
  mkFastLinearDEntry 98 dict74Exec word_98 cf_98 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_98
def fastEntry_99 : TangleDEntry :=
  mkFastWheelDEntry 99 cf_99 cert_99
def fastEntry_100 : TangleCEntryF :=
  mkFastLinearCEntryF 100 dict74Exec word_100 ms_100 cf_100 eqR_100 eqI_100 lbl_100 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_100
def fastEntry_101 : TangleCEntryF :=
  mkFastLinearCEntryF 101 dict74Exec word_101 ms_101 cf_101 eqR_101 eqI_101 lbl_101 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_101
def fastEntry_102 : TangleCEntryF :=
  mkFastLinearCEntryF 102 dict74Exec word_102 ms_102 cf_102 eqR_102 eqI_102 lbl_102 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_102
def fastEntry_103 : TangleCEntryF :=
  mkFastLinearCEntryF 103 dict74Exec word_103 ms_103 cf_103 eqR_103 eqI_103 lbl_103 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_103
def fastEntry_104 : TangleDEntry :=
  mkFastWheelDEntry 104 cf_104 cert_104
def fastEntry_105 : TangleDEntry :=
  mkFastLinearDEntry 105 dict74Exec word_105 cf_105 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_105
def fastEntry_106 : TangleDEntry :=
  mkFastLinearDEntry 106 dict74Exec word_106 cf_106 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_106
def fastEntry_108 : TangleDEntry :=
  mkFastWheelDEntry 108 cf_108 cert_108
def fastEntry_109 : TangleDEntry :=
  mkFastLinearDEntry 109 dict74Exec word_109 cf_109 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_109
def fastEntry_110 : TangleDEntry :=
  mkFastLinearDEntry 110 dict74Exec word_110 cf_110 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_110
def fastEntry_111 : TangleCEntryF :=
  mkFastLinearCEntryF 111 dict74Exec word_111 ms_111 cf_111 eqR_111 eqI_111 lbl_111 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_111
def fastEntry_112 : TangleDEntry :=
  mkFastLinearDEntry 112 dict74Exec word_112 cf_112 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_112
def fastEntry_113 : TangleCEntryF :=
  mkFastLinearCEntryF 113 dict74Exec word_113 ms_113 cf_113 eqR_113 eqI_113 lbl_113 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_113
def fastEntry_115 : TangleCEntryM :=
  mkFastLinearCEntryM 115 dict74Exec word_115 ms_115 cf_115 eqR_115 eqI_115 lbl_115 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_115
def fastEntry_116 : TangleCEntryF :=
  mkFastLinearCEntryF 116 dict74Exec word_116 ms_116 cf_116 eqR_116 eqI_116 lbl_116 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_116
def fastEntry_117 : TangleDEntry :=
  mkFastLinearDEntry 117 dict74Exec word_117 cf_117 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_117
def fastEntry_118 : TangleCEntryF :=
  mkFastLinearCEntryF 118 dict74Exec word_118 ms_118 cf_118 eqR_118 eqI_118 lbl_118 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_118
def fastEntry_119 : TangleDEntry :=
  mkFastLinearDEntry 119 dict74Exec word_119 cf_119 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_119
def fastEntry_120 : TangleDEntry :=
  mkFastLinearDEntry 120 dict74Exec word_120 cf_120 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_120
def fastEntry_121 : TangleCEntryF :=
  mkFastLinearCEntryF 121 dict74Exec word_121 ms_121 cf_121 eqR_121 eqI_121 lbl_121 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_121
def fastEntry_122 : TangleCEntryF :=
  mkFastLinearCEntryF 122 dict74Exec word_122 ms_122 cf_122 eqR_122 eqI_122 lbl_122 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_122
def fastEntry_123 : TangleCEntryF :=
  mkFastLinearCEntryF 123 dict74Exec word_123 ms_123 cf_123 eqR_123 eqI_123 lbl_123 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_123
def fastEntry_124 : TangleCEntryF :=
  mkFastLinearCEntryF 124 dict74Exec word_124 ms_124 cf_124 eqR_124 eqI_124 lbl_124 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_124
def fastEntry_125 : TangleCEntryF :=
  mkFastLinearCEntryF 125 dict74Exec word_125 ms_125 cf_125 eqR_125 eqI_125 lbl_125 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_125
def fastEntry_126 : TangleCEntryF :=
  mkFastLinearCEntryF 126 dict74Exec word_126 ms_126 cf_126 eqR_126 eqI_126 lbl_126 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_126
def fastEntry_127 : TangleCEntryM :=
  mkFastLinearCEntryM 127 dict74Exec word_127 ms_127 cf_127 eqR_127 eqI_127 lbl_127 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_127
def fastEntry_128 : TangleCEntryF :=
  mkFastLinearCEntryF 128 dict74Exec word_128 ms_128 cf_128 eqR_128 eqI_128 lbl_128 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_128
def fastEntry_129 : TangleDEntry :=
  mkFastLinearDEntry 129 dict74Exec word_129 cf_129 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_129
def fastEntry_130 : TangleCEntryF :=
  mkFastLinearCEntryF 130 dict74Exec word_130 ms_130 cf_130 eqR_130 eqI_130 lbl_130 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_130
def fastEntry_131 : TangleCEntryF :=
  mkFastLinearCEntryF 131 dict74Exec word_131 ms_131 cf_131 eqR_131 eqI_131 lbl_131 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_131
def fastEntry_132 : TangleDEntry :=
  mkFastLinearDEntry 132 dict74Exec word_132 cf_132 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_132
def fastEntry_133 : TangleDEntry :=
  mkFastLinearDEntry 133 dict74Exec word_133 cf_133 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_133
def fastEntry_134 : TangleCEntryF :=
  mkFastLinearCEntryF 134 dict74Exec word_134 ms_134 cf_134 eqR_134 eqI_134 lbl_134 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_134
def fastEntry_135 : TangleCEntryF :=
  mkFastLinearCEntryF 135 dict74Exec word_135 ms_135 cf_135 eqR_135 eqI_135 lbl_135 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_135
def fastEntry_136 : TangleCEntryF :=
  mkFastLinearCEntryF 136 dict74Exec word_136 ms_136 cf_136 eqR_136 eqI_136 lbl_136 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_136
def fastEntry_137 : TangleCEntryF :=
  mkFastLinearCEntryF 137 dict74Exec word_137 ms_137 cf_137 eqR_137 eqI_137 lbl_137 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_137
def fastEntry_138 : TangleCEntryF :=
  mkFastLinearCEntryF 138 dict74Exec word_138 ms_138 cf_138 eqR_138 eqI_138 lbl_138 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_138
def fastEntry_139 : TangleCEntryF :=
  mkFastLinearCEntryF 139 dict74Exec word_139 ms_139 cf_139 eqR_139 eqI_139 lbl_139 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_139
def fastEntry_140 : TangleCEntryF :=
  mkFastLinearCEntryF 140 dict74Exec word_140 ms_140 cf_140 eqR_140 eqI_140 lbl_140 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_140
def fastEntry_141 : TangleCEntryF :=
  mkFastLinearCEntryF 141 dict74Exec word_141 ms_141 cf_141 eqR_141 eqI_141 lbl_141 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_141
def fastEntry_142 : TangleCEntryM :=
  mkFastLinearCEntryM 142 dict74Exec word_142 ms_142 cf_142 eqR_142 eqI_142 lbl_142 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_142
def fastEntry_143 : TangleCEntryF :=
  mkFastLinearCEntryF 143 dict74Exec word_143 ms_143 cf_143 eqR_143 eqI_143 lbl_143 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_143
def fastEntry_144 : TangleCEntryF :=
  mkFastLinearCEntryF 144 dict74Exec word_144 ms_144 cf_144 eqR_144 eqI_144 lbl_144 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_144
def fastEntry_145 : TangleCEntryF :=
  mkFastLinearCEntryF 145 dict74Exec word_145 ms_145 cf_145 eqR_145 eqI_145 lbl_145 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_145
def fastEntry_146 : TangleDEntry :=
  mkFastLinearDEntry 146 dict74Exec word_146 cf_146 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_146
def fastEntry_147 : TangleCEntryF :=
  mkFastLinearCEntryF 147 dict74Exec word_147 ms_147 cf_147 eqR_147 eqI_147 lbl_147 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_147
def fastEntry_148 : TangleCEntryF :=
  mkFastLinearCEntryF 148 dict74Exec word_148 ms_148 cf_148 eqR_148 eqI_148 lbl_148 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_148
def fastEntry_149 : TangleDEntry :=
  mkFastLinearDEntry 149 dict74Exec word_149 cf_149 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_149
def fastEntry_150 : TangleDEntry :=
  mkFastLinearDEntry 150 dict74Exec word_150 cf_150 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_150
def fastEntry_151 : TangleCEntryM :=
  mkFastLinearCEntryM 151 dict74Exec word_151 ms_151 cf_151 eqR_151 eqI_151 lbl_151 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_151
def fastEntry_152 : TangleCEntryF :=
  mkFastLinearCEntryF 152 dict74Exec word_152 ms_152 cf_152 eqR_152 eqI_152 lbl_152 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_152
def fastEntry_153 : TangleDEntry :=
  mkFastLinearDEntry 153 dict74Exec word_153 cf_153 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_153
def fastEntry_154 : TangleDEntry :=
  mkFastLinearDEntry 154 dict74Exec word_154 cf_154 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_154
def fastEntry_155 : TangleDEntry :=
  mkFastLinearDEntry 155 dict74Exec word_155 cf_155 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_155
def fastEntry_156 : TangleDEntry :=
  mkFastLinearDEntry 156 dict74Exec word_156 cf_156 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_156
def fastEntry_157 : TangleDEntry :=
  mkFastLinearDEntry 157 dict74Exec word_157 cf_157 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_157
def fastEntry_158 : TangleCEntryF :=
  mkFastLinearCEntryF 158 dict74Exec word_158 ms_158 cf_158 eqR_158 eqI_158 lbl_158 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_158
def fastEntry_159 : TangleCEntryF :=
  mkFastLinearCEntryF 159 dict74Exec word_159 ms_159 cf_159 eqR_159 eqI_159 lbl_159 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_159
def fastEntry_160 : TangleCEntryF :=
  mkFastLinearCEntryF 160 dict74Exec word_160 ms_160 cf_160 eqR_160 eqI_160 lbl_160 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_160
def fastEntry_162 : TangleCEntryF :=
  mkFastLinearCEntryF 162 dict74Exec word_162 ms_162 cf_162 eqR_162 eqI_162 lbl_162 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_162
def fastEntry_163 : TangleCEntryF :=
  mkFastLinearCEntryF 163 dict74Exec word_163 ms_163 cf_163 eqR_163 eqI_163 lbl_163 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_163
def fastEntry_164 : TangleCEntryF :=
  mkFastLinearCEntryF 164 dict74Exec word_164 ms_164 cf_164 eqR_164 eqI_164 lbl_164 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_164
def fastEntry_165 : TangleCEntryM :=
  mkFastLinearCEntryM 165 dict74Exec word_165 ms_165 cf_165 eqR_165 eqI_165 lbl_165 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_165
def fastEntry_167 : TangleDEntry :=
  mkFastLinearDEntry 167 dict74Exec word_167 cf_167 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_167
def fastEntry_168 : TangleCEntryM :=
  mkFastLinearCEntryM 168 dict74Exec word_168 ms_168 cf_168 eqR_168 eqI_168 lbl_168 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_168
def fastEntry_169 : TangleCEntryF :=
  mkFastLinearCEntryF 169 dict74Exec word_169 ms_169 cf_169 eqR_169 eqI_169 lbl_169 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_169
def fastEntry_170 : TangleDEntry :=
  mkFastLinearDEntry 170 dict74Exec word_170 cf_170 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_170
def fastEntry_171 : TangleCEntryF :=
  mkFastLinearCEntryF 171 dict74Exec word_171 ms_171 cf_171 eqR_171 eqI_171 lbl_171 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_171
def fastEntry_172 : TangleDEntry :=
  mkFastLinearDEntry 172 dict74Exec word_172 cf_172 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_172
def fastEntry_173 : TangleDEntry :=
  mkFastLinearDEntry 173 dict74Exec word_173 cf_173 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_173
def fastEntry_174 : TangleDEntry :=
  mkFastLinearDEntry 174 dict74Exec word_174 cf_174 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_174
def fastEntry_175 : TangleDEntry :=
  mkFastLinearDEntry 175 dict74Exec word_175 cf_175 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_175
def fastEntry_176 : TangleDEntry :=
  mkFastLinearDEntry 176 dict74Exec word_176 cf_176 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_176
def fastEntry_177 : TangleCEntryF :=
  mkFastLinearCEntryF 177 dict74Exec word_177 ms_177 cf_177 eqR_177 eqI_177 lbl_177 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_177
def fastEntry_178 : TangleCEntryF :=
  mkFastLinearCEntryF 178 dict74Exec word_178 ms_178 cf_178 eqR_178 eqI_178 lbl_178 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_178
def fastEntry_179 : TangleCEntryF :=
  mkFastLinearCEntryF 179 dict74Exec word_179 ms_179 cf_179 eqR_179 eqI_179 lbl_179 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_179
def fastEntry_180 : TangleCEntryF :=
  mkFastLinearCEntryF 180 dict74Exec word_180 ms_180 cf_180 eqR_180 eqI_180 lbl_180 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_180
def fastEntry_181 : TangleCEntryF :=
  mkFastLinearCEntryF 181 dict74Exec word_181 ms_181 cf_181 eqR_181 eqI_181 lbl_181 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_181
def fastEntry_183 : TangleCEntryF :=
  mkFastLinearCEntryF 183 dict74Exec word_183 ms_183 cf_183 eqR_183 eqI_183 lbl_183 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_183
def fastEntry_184 : TangleCEntryF :=
  mkFastLinearCEntryF 184 dict74Exec word_184 ms_184 cf_184 eqR_184 eqI_184 lbl_184 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_184
def fastEntry_185 : TangleCEntryF :=
  mkFastLinearCEntryF 185 dict74Exec word_185 ms_185 cf_185 eqR_185 eqI_185 lbl_185 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_185
def fastEntry_186 : TangleCEntryF :=
  mkFastLinearCEntryF 186 dict74Exec word_186 ms_186 cf_186 eqR_186 eqI_186 lbl_186 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_186
def fastEntry_187 : TangleCEntryF :=
  mkFastLinearCEntryF 187 dict74Exec word_187 ms_187 cf_187 eqR_187 eqI_187 lbl_187 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_187
def fastEntry_188 : TangleCEntryF :=
  mkFastLinearCEntryF 188 dict74Exec word_188 ms_188 cf_188 eqR_188 eqI_188 lbl_188 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_188
def fastEntry_189 : TangleCEntryF :=
  mkFastLinearCEntryF 189 dict74Exec word_189 ms_189 cf_189 eqR_189 eqI_189 lbl_189 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_189
def fastEntry_190 : TangleDEntry :=
  mkFastLinearDEntry 190 dict74Exec word_190 cf_190 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_190
def fastEntry_191 : TangleCEntryF :=
  mkFastLinearCEntryF 191 dict74Exec word_191 ms_191 cf_191 eqR_191 eqI_191 lbl_191 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_191
def fastEntry_192 : TangleCEntryF :=
  mkFastLinearCEntryF 192 dict74Exec word_192 ms_192 cf_192 eqR_192 eqI_192 lbl_192 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_192
def fastEntry_193 : TangleCEntryF :=
  mkFastLinearCEntryF 193 dict74Exec word_193 ms_193 cf_193 eqR_193 eqI_193 lbl_193 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_193
def fastEntry_194 : TangleCEntryF :=
  mkFastLinearCEntryF 194 dict74Exec word_194 ms_194 cf_194 eqR_194 eqI_194 lbl_194 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_194
def fastEntry_195 : TangleCEntryF :=
  mkFastLinearCEntryF 195 dict74Exec word_195 ms_195 cf_195 eqR_195 eqI_195 lbl_195 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_195
def fastEntry_196 : TangleCEntryF :=
  mkFastLinearCEntryF 196 dict74Exec word_196 ms_196 cf_196 eqR_196 eqI_196 lbl_196 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_196
def fastEntry_198 : TangleCEntryF :=
  mkFastLinearCEntryF 198 dict74Exec word_198 ms_198 cf_198 eqR_198 eqI_198 lbl_198 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_198
def fastEntry_199 : TangleCEntryF :=
  mkFastLinearCEntryF 199 dict74Exec word_199 ms_199 cf_199 eqR_199 eqI_199 lbl_199 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_199
def fastEntry_200 : TangleCEntryF :=
  mkFastLinearCEntryF 200 dict74Exec word_200 ms_200 cf_200 eqR_200 eqI_200 lbl_200 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_200
def fastEntry_201 : TangleDEntry :=
  mkFastLinearDEntry 201 dict74Exec word_201 cf_201 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_201
def fastEntry_202 : TangleCEntryM :=
  mkFastLinearCEntryM 202 dict74Exec word_202 ms_202 cf_202 eqR_202 eqI_202 lbl_202 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_202
def fastEntry_203 : TangleCEntryF :=
  mkFastLinearCEntryF 203 dict74Exec word_203 ms_203 cf_203 eqR_203 eqI_203 lbl_203 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_203
def fastEntry_204 : TangleCEntryF :=
  mkFastLinearCEntryF 204 dict74Exec word_204 ms_204 cf_204 eqR_204 eqI_204 lbl_204 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_204
def fastEntry_205 : TangleCEntryF :=
  mkFastLinearCEntryF 205 dict74Exec word_205 ms_205 cf_205 eqR_205 eqI_205 lbl_205 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_205
def fastEntry_206 : TangleCEntryM :=
  mkFastLinearCEntryM 206 dict74Exec word_206 ms_206 cf_206 eqR_206 eqI_206 lbl_206 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_206
def fastEntry_207 : TangleDEntry :=
  mkFastLinearDEntry 207 dict74Exec word_207 cf_207 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_207
def fastEntry_209 : TangleCEntryF :=
  mkFastLinearCEntryF 209 dict74Exec word_209 ms_209 cf_209 eqR_209 eqI_209 lbl_209 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_209
def fastEntry_211 : TangleCEntryF :=
  mkFastLinearCEntryF 211 dict74Exec word_211 ms_211 cf_211 eqR_211 eqI_211 lbl_211 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_211
def fastEntry_212 : TangleCEntryF :=
  mkFastLinearCEntryF 212 dict74Exec word_212 ms_212 cf_212 eqR_212 eqI_212 lbl_212 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_212
def fastEntry_213 : TangleCEntryF :=
  mkFastLinearCEntryF 213 dict74Exec word_213 ms_213 cf_213 eqR_213 eqI_213 lbl_213 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_213
def fastEntry_215 : TangleCEntryM :=
  mkFastLinearCEntryM 215 dict74Exec word_215 ms_215 cf_215 eqR_215 eqI_215 lbl_215 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_215
def fastEntry_216 : TangleCEntryM :=
  mkFastLinearCEntryM 216 dict74Exec word_216 ms_216 cf_216 eqR_216 eqI_216 lbl_216 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_216
def fastEntry_217 : TangleCEntryF :=
  mkFastLinearCEntryF 217 dict74Exec word_217 ms_217 cf_217 eqR_217 eqI_217 lbl_217 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_217
def fastEntry_218 : TangleCEntryF :=
  mkFastLinearCEntryF 218 dict74Exec word_218 ms_218 cf_218 eqR_218 eqI_218 lbl_218 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_218
def fastEntry_219 : TangleDEntry :=
  mkFastLinearDEntry 219 dict74Exec word_219 cf_219 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_219
def fastEntry_220 : TangleCEntryF :=
  mkFastLinearCEntryF 220 dict74Exec word_220 ms_220 cf_220 eqR_220 eqI_220 lbl_220 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_220
def fastEntry_221 : TangleCEntryF :=
  mkFastLinearCEntryF 221 dict74Exec word_221 ms_221 cf_221 eqR_221 eqI_221 lbl_221 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_221
def fastEntry_222 : TangleDEntry :=
  mkFastLinearDEntry 222 dict74Exec word_222 cf_222 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_222
def fastEntry_223 : TangleDEntry :=
  mkFastLinearDEntry 223 dict74Exec word_223 cf_223 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_223
def fastEntry_224 : TangleDEntry :=
  mkFastLinearDEntry 224 dict74Exec word_224 cf_224 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_224
def fastEntry_227 : TangleCEntryF :=
  mkFastLinearCEntryF 227 dict74Exec word_227 ms_227 cf_227 eqR_227 eqI_227 lbl_227 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_227
def fastEntry_228 : TangleCEntryF :=
  mkFastLinearCEntryF 228 dict74Exec word_228 ms_228 cf_228 eqR_228 eqI_228 lbl_228 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_228
def fastEntry_229 : TangleCEntryF :=
  mkFastLinearCEntryF 229 dict74Exec word_229 ms_229 cf_229 eqR_229 eqI_229 lbl_229 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_229
def fastEntry_230 : TangleCEntryF :=
  mkFastLinearCEntryF 230 dict74Exec word_230 ms_230 cf_230 eqR_230 eqI_230 lbl_230 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_230
def fastEntry_231 : TangleCEntryF :=
  mkFastLinearCEntryF 231 dict74Exec word_231 ms_231 cf_231 eqR_231 eqI_231 lbl_231 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_231
def fastEntry_232 : TangleCEntryF :=
  mkFastLinearCEntryF 232 dict74Exec word_232 ms_232 cf_232 eqR_232 eqI_232 lbl_232 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_232
def fastEntry_233 : TangleCEntryF :=
  mkFastLinearCEntryF 233 dict74Exec word_233 ms_233 cf_233 eqR_233 eqI_233 lbl_233 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_233
def fastEntry_234 : TangleCEntryF :=
  mkFastLinearCEntryF 234 dict74Exec word_234 ms_234 cf_234 eqR_234 eqI_234 lbl_234 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_234
def fastEntry_235 : TangleDEntry :=
  mkFastLinearDEntry 235 dict74Exec word_235 cf_235 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_235
def fastEntry_236 : TangleCEntryF :=
  mkFastLinearCEntryF 236 dict74Exec word_236 ms_236 cf_236 eqR_236 eqI_236 lbl_236 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_236
def fastEntry_237 : TangleDEntry :=
  mkFastLinearDEntry 237 dict74Exec word_237 cf_237 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_237
def fastEntry_239 : TangleDEntry :=
  mkFastLinearDEntry 239 dict74Exec word_239 cf_239 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_239
def fastEntry_240 : TangleDEntry :=
  mkFastWheelDEntry 240 cf_240 cert_240
def fastEntry_241 : TangleCEntryF :=
  mkFastLinearCEntryF 241 dict74Exec word_241 ms_241 cf_241 eqR_241 eqI_241 lbl_241 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_241
def fastEntry_242 : TangleDEntry :=
  mkFastLinearDEntry 242 dict74Exec word_242 cf_242 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_242
def fastEntry_243 : TangleDEntry :=
  mkFastLinearDEntry 243 dict74Exec word_243 cf_243 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_243
def fastEntry_244 : TangleCEntryF :=
  mkFastLinearCEntryF 244 dict74Exec word_244 ms_244 cf_244 eqR_244 eqI_244 lbl_244 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_244
def fastEntry_245 : TangleCEntryF :=
  mkFastLinearCEntryF 245 dict74Exec word_245 ms_245 cf_245 eqR_245 eqI_245 lbl_245 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_245
def fastEntry_246 : TangleDEntry :=
  mkFastLinearDEntry 246 dict74Exec word_246 cf_246 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_246
def fastEntry_247 : TangleDEntry :=
  mkFastLinearDEntry 247 dict74Exec word_247 cf_247 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_247
def fastEntry_248 : TangleCEntryF :=
  mkFastLinearCEntryF 248 dict74Exec word_248 ms_248 cf_248 eqR_248 eqI_248 lbl_248 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_248
def fastEntry_249 : TangleCEntryF :=
  mkFastLinearCEntryF 249 dict74Exec word_249 ms_249 cf_249 eqR_249 eqI_249 lbl_249 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_249
def fastEntry_250 : TangleCEntryF :=
  mkFastLinearCEntryF 250 dict74Exec word_250 ms_250 cf_250 eqR_250 eqI_250 lbl_250 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_250
def fastEntry_251 : TangleCEntryF :=
  mkFastLinearCEntryF 251 dict74Exec word_251 ms_251 cf_251 eqR_251 eqI_251 lbl_251 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_251
def fastEntry_252 : TangleCEntryF :=
  mkFastLinearCEntryF 252 dict74Exec word_252 ms_252 cf_252 eqR_252 eqI_252 lbl_252 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_252
def fastEntry_253 : TangleCEntryF :=
  mkFastLinearCEntryF 253 dict74Exec word_253 ms_253 cf_253 eqR_253 eqI_253 lbl_253 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_253
def fastEntry_254 : TangleCEntryF :=
  mkFastLinearCEntryF 254 dict74Exec word_254 ms_254 cf_254 eqR_254 eqI_254 lbl_254 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_254
def fastEntry_255 : TangleCEntryF :=
  mkFastLinearCEntryF 255 dict74Exec word_255 ms_255 cf_255 eqR_255 eqI_255 lbl_255 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_255
def fastEntry_256 : TangleCEntryF :=
  mkFastLinearCEntryF 256 dict74Exec word_256 ms_256 cf_256 eqR_256 eqI_256 lbl_256 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_256
def fastEntry_257 : TangleCEntryF :=
  mkFastLinearCEntryF 257 dict74Exec word_257 ms_257 cf_257 eqR_257 eqI_257 lbl_257 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_257
def fastEntry_258 : TangleCEntryM :=
  mkFastLinearCEntryM 258 dict74Exec word_258 ms_258 cf_258 eqR_258 eqI_258 lbl_258 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_258
def fastEntry_259 : TangleCEntryF :=
  mkFastLinearCEntryF 259 dict74Exec word_259 ms_259 cf_259 eqR_259 eqI_259 lbl_259 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_259
def fastEntry_260 : TangleCEntryF :=
  mkFastLinearCEntryF 260 dict74Exec word_260 ms_260 cf_260 eqR_260 eqI_260 lbl_260 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_260
def fastEntry_261 : TangleCEntryF :=
  mkFastLinearCEntryF 261 dict74Exec word_261 ms_261 cf_261 eqR_261 eqI_261 lbl_261 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_261
def fastEntry_262 : TangleCEntryF :=
  mkFastLinearCEntryF 262 dict74Exec word_262 ms_262 cf_262 eqR_262 eqI_262 lbl_262 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_262
def fastEntry_263 : TangleCEntryF :=
  mkFastLinearCEntryF 263 dict74Exec word_263 ms_263 cf_263 eqR_263 eqI_263 lbl_263 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_263
def fastEntry_264 : TangleCEntryF :=
  mkFastLinearCEntryF 264 dict74Exec word_264 ms_264 cf_264 eqR_264 eqI_264 lbl_264 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_264
def fastEntry_267 : TangleCEntryF :=
  mkFastLinearCEntryF 267 dict74Exec word_267 ms_267 cf_267 eqR_267 eqI_267 lbl_267 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_267
def fastEntry_268 : TangleCEntryF :=
  mkFastLinearCEntryF 268 dict74Exec word_268 ms_268 cf_268 eqR_268 eqI_268 lbl_268 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_268
def fastEntry_269 : TangleCEntryF :=
  mkFastLinearCEntryF 269 dict74Exec word_269 ms_269 cf_269 eqR_269 eqI_269 lbl_269 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_269
def fastEntry_270 : TangleCEntryF :=
  mkFastLinearCEntryF 270 dict74Exec word_270 ms_270 cf_270 eqR_270 eqI_270 lbl_270 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_270
def fastEntry_271 : TangleDEntry :=
  mkFastLinearDEntry 271 dict74Exec word_271 cf_271 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_271
def fastEntry_272 : TangleDEntry :=
  mkFastLinearDEntry 272 dict74Exec word_272 cf_272 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_272
def fastEntry_273 : TangleDEntry :=
  mkFastLinearDEntry 273 dict74Exec word_273 cf_273 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_273
def fastEntry_274 : TangleCEntryF :=
  mkFastLinearCEntryF 274 dict74Exec word_274 ms_274 cf_274 eqR_274 eqI_274 lbl_274 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_274
def fastEntry_275 : TangleDEntry :=
  mkFastLinearDEntry 275 dict74Exec word_275 cf_275 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_275
def fastEntry_276 : TangleCEntryF :=
  mkFastLinearCEntryF 276 dict74Exec word_276 ms_276 cf_276 eqR_276 eqI_276 lbl_276 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_276
def fastEntry_277 : TangleCEntryF :=
  mkFastLinearCEntryF 277 dict74Exec word_277 ms_277 cf_277 eqR_277 eqI_277 lbl_277 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_277
def fastEntry_279 : TangleDEntry :=
  mkFastLinearDEntry 279 dict74Exec word_279 cf_279 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_279
def fastEntry_280 : TangleCEntryF :=
  mkFastLinearCEntryF 280 dict74Exec word_280 ms_280 cf_280 eqR_280 eqI_280 lbl_280 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_280
def fastEntry_282 : TangleCEntryF :=
  mkFastLinearCEntryF 282 dict74Exec word_282 ms_282 cf_282 eqR_282 eqI_282 lbl_282 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_282
def fastEntry_283 : TangleCEntryF :=
  mkFastLinearCEntryF 283 dict74Exec word_283 ms_283 cf_283 eqR_283 eqI_283 lbl_283 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_283
def fastEntry_284 : TangleCEntryF :=
  mkFastLinearCEntryF 284 dict74Exec word_284 ms_284 cf_284 eqR_284 eqI_284 lbl_284 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_284
def fastEntry_285 : TangleCEntryF :=
  mkFastLinearCEntryF 285 dict74Exec word_285 ms_285 cf_285 eqR_285 eqI_285 lbl_285 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_285
def fastEntry_286 : TangleCEntryF :=
  mkFastLinearCEntryF 286 dict74Exec word_286 ms_286 cf_286 eqR_286 eqI_286 lbl_286 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_286
def fastEntry_287 : TangleCEntryM :=
  mkFastLinearCEntryM 287 dict74Exec word_287 ms_287 cf_287 eqR_287 eqI_287 lbl_287 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_287
def fastEntry_288 : TangleCEntryF :=
  mkFastLinearCEntryF 288 dict74Exec word_288 ms_288 cf_288 eqR_288 eqI_288 lbl_288 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_288
def fastEntry_289 : TangleCEntryF :=
  mkFastLinearCEntryF 289 dict74Exec word_289 ms_289 cf_289 eqR_289 eqI_289 lbl_289 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_289
def fastEntry_290 : TangleCEntryF :=
  mkFastLinearCEntryF 290 dict74Exec word_290 ms_290 cf_290 eqR_290 eqI_290 lbl_290 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_290
def fastEntry_291 : TangleCEntryF :=
  mkFastLinearCEntryF 291 dict74Exec word_291 ms_291 cf_291 eqR_291 eqI_291 lbl_291 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_291
def fastEntry_292 : TangleCEntryF :=
  mkFastLinearCEntryF 292 dict74Exec word_292 ms_292 cf_292 eqR_292 eqI_292 lbl_292 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_292
def fastEntry_293 : TangleCEntryF :=
  mkFastLinearCEntryF 293 dict74Exec word_293 ms_293 cf_293 eqR_293 eqI_293 lbl_293 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_293
def fastEntry_294 : TangleCEntryF :=
  mkFastLinearCEntryF 294 dict74Exec word_294 ms_294 cf_294 eqR_294 eqI_294 lbl_294 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_294
def fastEntry_295 : TangleCEntryF :=
  mkFastLinearCEntryF 295 dict74Exec word_295 ms_295 cf_295 eqR_295 eqI_295 lbl_295 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_295
def fastEntry_296 : TangleCEntryF :=
  mkFastLinearCEntryF 296 dict74Exec word_296 ms_296 cf_296 eqR_296 eqI_296 lbl_296 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_296
def fastEntry_297 : TangleCEntryF :=
  mkFastLinearCEntryF 297 dict74Exec word_297 ms_297 cf_297 eqR_297 eqI_297 lbl_297 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_297
def fastEntry_299 : TangleCEntryF :=
  mkFastLinearCEntryF 299 dict74Exec word_299 ms_299 cf_299 eqR_299 eqI_299 lbl_299 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_299
def fastEntry_300 : TangleCEntryF :=
  mkFastLinearCEntryF 300 dict74Exec word_300 ms_300 cf_300 eqR_300 eqI_300 lbl_300 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_300
def fastEntry_301 : TangleCEntryF :=
  mkFastLinearCEntryF 301 dict74Exec word_301 ms_301 cf_301 eqR_301 eqI_301 lbl_301 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_301
def fastEntry_303 : TangleCEntryF :=
  mkFastLinearCEntryF 303 dict74Exec word_303 ms_303 cf_303 eqR_303 eqI_303 lbl_303 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_303
def fastEntry_304 : TangleCEntryF :=
  mkFastLinearCEntryF 304 dict74Exec word_304 ms_304 cf_304 eqR_304 eqI_304 lbl_304 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_304
def fastEntry_306 : TangleCEntryF :=
  mkFastLinearCEntryF 306 dict74Exec word_306 ms_306 cf_306 eqR_306 eqI_306 lbl_306 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_306
def fastEntry_307 : TangleCEntryF :=
  mkFastLinearCEntryF 307 dict74Exec word_307 ms_307 cf_307 eqR_307 eqI_307 lbl_307 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_307
def fastEntry_308 : TangleCEntryF :=
  mkFastLinearCEntryF 308 dict74Exec word_308 ms_308 cf_308 eqR_308 eqI_308 lbl_308 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_308
def fastEntry_309 : TangleCEntryF :=
  mkFastLinearCEntryF 309 dict74Exec word_309 ms_309 cf_309 eqR_309 eqI_309 lbl_309 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_309
def fastEntry_310 : TangleCEntryF :=
  mkFastLinearCEntryF 310 dict74Exec word_310 ms_310 cf_310 eqR_310 eqI_310 lbl_310 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_310
def fastEntry_311 : TangleCEntryF :=
  mkFastLinearCEntryF 311 dict74Exec word_311 ms_311 cf_311 eqR_311 eqI_311 lbl_311 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_311
def fastEntry_312 : TangleDEntry :=
  mkFastLinearDEntry 312 dict74Exec word_312 cf_312 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_312
def fastEntry_313 : TangleDEntry :=
  mkFastLinearDEntry 313 dict74Exec word_313 cf_313 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_313
def fastEntry_314 : TangleCEntryF :=
  mkFastLinearCEntryF 314 dict74Exec word_314 ms_314 cf_314 eqR_314 eqI_314 lbl_314 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_314
def fastEntry_315 : TangleDEntry :=
  mkFastLinearDEntry 315 dict74Exec word_315 cf_315 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_315
def fastEntry_318 : TangleCEntryF :=
  mkFastLinearCEntryF 318 dict74Exec word_318 ms_318 cf_318 eqR_318 eqI_318 lbl_318 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_318
def fastEntry_319 : TangleCEntryF :=
  mkFastLinearCEntryF 319 dict74Exec word_319 ms_319 cf_319 eqR_319 eqI_319 lbl_319 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_319
def fastEntry_320 : TangleCEntryF :=
  mkFastLinearCEntryF 320 dict74Exec word_320 ms_320 cf_320 eqR_320 eqI_320 lbl_320 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_320
def fastEntry_321 : TangleCEntryF :=
  mkFastLinearCEntryF 321 dict74Exec word_321 ms_321 cf_321 eqR_321 eqI_321 lbl_321 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_321
def fastEntry_322 : TangleCEntryF :=
  mkFastLinearCEntryF 322 dict74Exec word_322 ms_322 cf_322 eqR_322 eqI_322 lbl_322 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_322
def fastEntry_323 : TangleDEntry :=
  mkFastLinearDEntry 323 dict74Exec word_323 cf_323 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_323
def fastEntry_324 : TangleDEntry :=
  mkFastLinearDEntry 324 dict74Exec word_324 cf_324 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_324
def fastEntry_325 : TangleDEntry :=
  mkFastLinearDEntry 325 dict74Exec word_325 cf_325 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_325
def fastEntry_326 : TangleCEntryF :=
  mkFastLinearCEntryF 326 dict74Exec word_326 ms_326 cf_326 eqR_326 eqI_326 lbl_326 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_326
def fastEntry_327 : TangleCEntryF :=
  mkFastLinearCEntryF 327 dict74Exec word_327 ms_327 cf_327 eqR_327 eqI_327 lbl_327 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_327
def fastEntry_328 : TangleDEntry :=
  mkFastLinearDEntry 328 dict74Exec word_328 cf_328 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_328
def fastEntry_329 : TangleCEntryM :=
  mkFastLinearCEntryM 329 dict74Exec word_329 ms_329 cf_329 eqR_329 eqI_329 lbl_329 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_329
def fastEntry_330 : TangleDEntry :=
  mkFastLinearDEntry 330 dict74Exec word_330 cf_330 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_330
def fastEntry_331 : TangleCEntryF :=
  mkFastLinearCEntryF 331 dict74Exec word_331 ms_331 cf_331 eqR_331 eqI_331 lbl_331 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_331
def fastEntry_332 : TangleDEntry :=
  mkFastLinearDEntry 332 dict74Exec word_332 cf_332 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_332
def fastEntry_333 : TangleCEntryF :=
  mkFastLinearCEntryF 333 dict74Exec word_333 ms_333 cf_333 eqR_333 eqI_333 lbl_333 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_333
def fastEntry_334 : TangleDEntry :=
  mkFastLinearDEntry 334 dict74Exec word_334 cf_334 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_334
def fastEntry_335 : TangleCEntryF :=
  mkFastLinearCEntryF 335 dict74Exec word_335 ms_335 cf_335 eqR_335 eqI_335 lbl_335 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_335
def fastEntry_336 : TangleDEntry :=
  mkFastLinearDEntry 336 dict74Exec word_336 cf_336 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_336
def fastEntry_337 : TangleDEntry :=
  mkFastLinearDEntry 337 dict74Exec word_337 cf_337 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_337
def fastEntry_338 : TangleCEntryF :=
  mkFastLinearCEntryF 338 dict74Exec word_338 ms_338 cf_338 eqR_338 eqI_338 lbl_338 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_338
def fastEntry_339 : TangleCEntryF :=
  mkFastLinearCEntryF 339 dict74Exec word_339 ms_339 cf_339 eqR_339 eqI_339 lbl_339 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_339
def fastEntry_340 : TangleCEntryF :=
  mkFastLinearCEntryF 340 dict74Exec word_340 ms_340 cf_340 eqR_340 eqI_340 lbl_340 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_340
def fastEntry_341 : TangleCEntryF :=
  mkFastLinearCEntryF 341 dict74Exec word_341 ms_341 cf_341 eqR_341 eqI_341 lbl_341 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_341
def fastEntry_342 : TangleCEntryM :=
  mkFastLinearCEntryM 342 dict74Exec word_342 ms_342 cf_342 eqR_342 eqI_342 lbl_342 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_342
def fastEntry_343 : TangleDEntry :=
  mkFastLinearDEntry 343 dict74Exec word_343 cf_343 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_343
def fastEntry_344 : TangleCEntryF :=
  mkFastLinearCEntryF 344 dict74Exec word_344 ms_344 cf_344 eqR_344 eqI_344 lbl_344 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_344
def fastEntry_345 : TangleCEntryF :=
  mkFastLinearCEntryF 345 dict74Exec word_345 ms_345 cf_345 eqR_345 eqI_345 lbl_345 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_345
def fastEntry_346 : TangleCEntryM :=
  mkFastLinearCEntryM 346 dict74Exec word_346 ms_346 cf_346 eqR_346 eqI_346 lbl_346 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_346
def fastEntry_347 : TangleDEntry :=
  mkFastLinearDEntry 347 dict74Exec word_347 cf_347 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_347
def fastEntry_348 : TangleDEntry :=
  mkFastLinearDEntry 348 dict74Exec word_348 cf_348 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_348
def fastEntry_349 : TangleDEntry :=
  mkFastLinearDEntry 349 dict74Exec word_349 cf_349 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_349
def fastEntry_351 : TangleDEntry :=
  mkFastLinearDEntry 351 dict74Exec word_351 cf_351 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_351
def fastEntry_352 : TangleCEntryF :=
  mkFastLinearCEntryF 352 dict74Exec word_352 ms_352 cf_352 eqR_352 eqI_352 lbl_352 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_352
def fastEntry_353 : TangleCEntryF :=
  mkFastLinearCEntryF 353 dict74Exec word_353 ms_353 cf_353 eqR_353 eqI_353 lbl_353 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_353
def fastEntry_354 : TangleDEntry :=
  mkFastLinearDEntry 354 dict74Exec word_354 cf_354 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_354
def fastEntry_355 : TangleCEntryF :=
  mkFastLinearCEntryF 355 dict74Exec word_355 ms_355 cf_355 eqR_355 eqI_355 lbl_355 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_355
def fastEntry_356 : TangleCEntryM :=
  mkFastLinearCEntryM 356 dict74Exec word_356 ms_356 cf_356 eqR_356 eqI_356 lbl_356 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_356
def fastEntry_357 : TangleCEntryF :=
  mkFastLinearCEntryF 357 dict74Exec word_357 ms_357 cf_357 eqR_357 eqI_357 lbl_357 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_357
def fastEntry_358 : TangleCEntryF :=
  mkFastLinearCEntryF 358 dict74Exec word_358 ms_358 cf_358 eqR_358 eqI_358 lbl_358 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_358
def fastEntry_359 : TangleDEntry :=
  mkFastLinearDEntry 359 dict74Exec word_359 cf_359 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_359
def fastEntry_360 : TangleDEntry :=
  mkFastLinearDEntry 360 dict74Exec word_360 cf_360 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_360
def fastEntry_361 : TangleCEntryF :=
  mkFastLinearCEntryF 361 dict74Exec word_361 ms_361 cf_361 eqR_361 eqI_361 lbl_361 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_361
def fastEntry_362 : TangleDEntry :=
  mkFastLinearDEntry 362 dict74Exec word_362 cf_362 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_362
def fastEntry_363 : TangleDEntry :=
  mkFastLinearDEntry 363 dict74Exec word_363 cf_363 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_363
def fastEntry_364 : TangleCEntryF :=
  mkFastLinearCEntryF 364 dict74Exec word_364 ms_364 cf_364 eqR_364 eqI_364 lbl_364 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_364
def fastEntry_365 : TangleCEntryF :=
  mkFastLinearCEntryF 365 dict74Exec word_365 ms_365 cf_365 eqR_365 eqI_365 lbl_365 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_365
def fastEntry_367 : TangleCEntryF :=
  mkFastLinearCEntryF 367 dict74Exec word_367 ms_367 cf_367 eqR_367 eqI_367 lbl_367 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_367
def fastEntry_368 : TangleCEntryF :=
  mkFastLinearCEntryF 368 dict74Exec word_368 ms_368 cf_368 eqR_368 eqI_368 lbl_368 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_368
def fastEntry_369 : TangleDEntry :=
  mkFastLinearDEntry 369 dict74Exec word_369 cf_369 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_369
def fastEntry_370 : TangleCEntryM :=
  mkFastLinearCEntryM 370 dict74Exec word_370 ms_370 cf_370 eqR_370 eqI_370 lbl_370 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_370
def fastEntry_371 : TangleCEntryM :=
  mkFastLinearCEntryM 371 dict74Exec word_371 ms_371 cf_371 eqR_371 eqI_371 lbl_371 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_371
def fastEntry_372 : TangleCEntryF :=
  mkFastLinearCEntryF 372 dict74Exec word_372 ms_372 cf_372 eqR_372 eqI_372 lbl_372 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_372
def fastEntry_373 : TangleCEntryF :=
  mkFastLinearCEntryF 373 dict74Exec word_373 ms_373 cf_373 eqR_373 eqI_373 lbl_373 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_373
def fastEntry_375 : TangleDEntry :=
  mkFastLinearDEntry 375 dict74Exec word_375 cf_375 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_375
def fastEntry_376 : TangleCEntryF :=
  mkFastLinearCEntryF 376 dict74Exec word_376 ms_376 cf_376 eqR_376 eqI_376 lbl_376 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_376
def fastEntry_377 : TangleCEntryF :=
  mkFastLinearCEntryF 377 dict74Exec word_377 ms_377 cf_377 eqR_377 eqI_377 lbl_377 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_377
def fastEntry_379 : TangleCEntryF :=
  mkFastLinearCEntryF 379 dict74Exec word_379 ms_379 cf_379 eqR_379 eqI_379 lbl_379 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_379
def fastEntry_380 : TangleCEntryF :=
  mkFastLinearCEntryF 380 dict74Exec word_380 ms_380 cf_380 eqR_380 eqI_380 lbl_380 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_380
def fastEntry_381 : TangleCEntryF :=
  mkFastLinearCEntryF 381 dict74Exec word_381 ms_381 cf_381 eqR_381 eqI_381 lbl_381 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_381
def fastEntry_382 : TangleDEntry :=
  mkFastLinearDEntry 382 dict74Exec word_382 cf_382 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_382
def fastEntry_383 : TangleDEntry :=
  mkFastLinearDEntry 383 dict74Exec word_383 cf_383 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_383
def fastEntry_384 : TangleCEntryF :=
  mkFastLinearCEntryF 384 dict74Exec word_384 ms_384 cf_384 eqR_384 eqI_384 lbl_384 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_384
def fastEntry_385 : TangleDEntry :=
  mkFastLinearDEntry 385 dict74Exec word_385 cf_385 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_385
def fastEntry_386 : TangleDEntry :=
  mkFastLinearDEntry 386 dict74Exec word_386 cf_386 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_386
def fastEntry_387 : TangleDEntry :=
  mkFastLinearDEntry 387 dict74Exec word_387 cf_387 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_387
def fastEntry_388 : TangleDEntry :=
  mkFastLinearDEntry 388 dict74Exec word_388 cf_388 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_388
def fastEntry_389 : TangleDEntry :=
  mkFastLinearDEntry 389 dict74Exec word_389 cf_389 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_389
def fastEntry_390 : TangleDEntry :=
  mkFastBowtieDEntry 390 dict74Exec bword_390 cf_390 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_390
def fastEntry_391 : TangleDEntry :=
  mkFastBowtieDEntry 391 dict74Exec bword_391 cf_391 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_391
def fastEntry_392 : TangleDEntry :=
  mkFastBowtieDEntry 392 dict74Exec bword_392 cf_392 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_392
def fastEntry_393 : TangleCEntryM :=
  mkFastLinearCEntryM 393 dict74Exec word_393 ms_393 cf_393 eqR_393 eqI_393 lbl_393 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_393
def fastEntry_394 : TangleDEntry :=
  mkFastLinearDEntry 394 dict74Exec word_394 cf_394 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_394
def fastEntry_395 : TangleDEntry :=
  mkFastLinearDEntry 395 dict74Exec word_395 cf_395 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_395
def fastEntry_396 : TangleCEntryF :=
  mkFastLinearCEntryF 396 dict74Exec word_396 ms_396 cf_396 eqR_396 eqI_396 lbl_396 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_396
def fastEntry_397 : TangleDEntry :=
  mkFastLinearDEntry 397 dict74Exec word_397 cf_397 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_397
def fastEntry_398 : TangleCEntryF :=
  mkFastLinearCEntryF 398 dict74Exec word_398 ms_398 cf_398 eqR_398 eqI_398 lbl_398 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_398
def fastEntry_399 : TangleDEntry :=
  mkFastLinearDEntry 399 dict74Exec word_399 cf_399 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_399
def fastEntry_400 : TangleDEntry :=
  mkFastLinearDEntry 400 dict74Exec word_400 cf_400 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_400
def fastEntry_401 : TangleDEntry :=
  mkFastLinearDEntry 401 dict74Exec word_401 cf_401 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_401
def fastEntry_402 : TangleCEntryF :=
  mkFastLinearCEntryF 402 dict74Exec word_402 ms_402 cf_402 eqR_402 eqI_402 lbl_402 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_402
def fastEntry_403 : TangleCEntryF :=
  mkFastLinearCEntryF 403 dict74Exec word_403 ms_403 cf_403 eqR_403 eqI_403 lbl_403 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_403
def fastEntry_404 : TangleDEntry :=
  mkFastLinearDEntry 404 dict74Exec word_404 cf_404 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_404
def fastEntry_405 : TangleDEntry :=
  mkFastLinearDEntry 405 dict74Exec word_405 cf_405 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_405
def fastEntry_406 : TangleDEntry :=
  mkFastLinearDEntry 406 dict74Exec word_406 cf_406 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_406
def fastEntry_407 : TangleDEntry :=
  mkFastLinearDEntry 407 dict74Exec word_407 cf_407 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_407
def fastEntry_408 : TangleDEntry :=
  mkFastLinearDEntry 408 dict74Exec word_408 cf_408 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_408
def fastEntry_409 : TangleCEntryF :=
  mkFastLinearCEntryF 409 dict74Exec word_409 ms_409 cf_409 eqR_409 eqI_409 lbl_409 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_409
def fastEntry_410 : TangleCEntryF :=
  mkFastLinearCEntryF 410 dict74Exec word_410 ms_410 cf_410 eqR_410 eqI_410 lbl_410 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_410
def fastEntry_411 : TangleCEntryF :=
  mkFastLinearCEntryF 411 dict74Exec word_411 ms_411 cf_411 eqR_411 eqI_411 lbl_411 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_411
def fastEntry_412 : TangleCEntryF :=
  mkFastLinearCEntryF 412 dict74Exec word_412 ms_412 cf_412 eqR_412 eqI_412 lbl_412 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_412
def fastEntry_413 : TangleDEntry :=
  mkFastLinearDEntry 413 dict74Exec word_413 cf_413 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_413
def fastEntry_414 : TangleCEntryF :=
  mkFastLinearCEntryF 414 dict74Exec word_414 ms_414 cf_414 eqR_414 eqI_414 lbl_414 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_414
def fastEntry_415 : TangleDEntry :=
  mkFastLinearDEntry 415 dict74Exec word_415 cf_415 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_415
def fastEntry_416 : TangleDEntry :=
  mkFastLinearDEntry 416 dict74Exec word_416 cf_416 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_416
def fastEntry_417 : TangleDEntry :=
  mkFastLinearDEntry 417 dict74Exec word_417 cf_417 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_417
def fastEntry_418 : TangleCEntryF :=
  mkFastLinearCEntryF 418 dict74Exec word_418 ms_418 cf_418 eqR_418 eqI_418 lbl_418 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_418
def fastEntry_419 : TangleDEntry :=
  mkFastLinearDEntry 419 dict74Exec word_419 cf_419 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_419
def fastEntry_420 : TangleDEntry :=
  mkFastLinearDEntry 420 dict74Exec word_420 cf_420 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_420
def fastEntry_421 : TangleDEntry :=
  mkFastLinearDEntry 421 dict74Exec word_421 cf_421 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_421
def fastEntry_422 : TangleDEntry :=
  mkFastLinearDEntry 422 dict74Exec word_422 cf_422 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_422
def fastEntry_423 : TangleDEntry :=
  mkFastLinearDEntry 423 dict74Exec word_423 cf_423 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_423
def fastEntry_424 : TangleDEntry :=
  mkFastLinearDEntry 424 dict74Exec word_424 cf_424 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_424
def fastEntry_425 : TangleCEntryF :=
  mkFastLinearCEntryF 425 dict74Exec word_425 ms_425 cf_425 eqR_425 eqI_425 lbl_425 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_425
def fastEntry_426 : TangleCEntryF :=
  mkFastLinearCEntryF 426 dict74Exec word_426 ms_426 cf_426 eqR_426 eqI_426 lbl_426 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_426
def fastEntry_427 : TangleCEntryF :=
  mkFastLinearCEntryF 427 dict74Exec word_427 ms_427 cf_427 eqR_427 eqI_427 lbl_427 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_427
def fastEntry_428 : TangleDEntry :=
  mkFastLinearDEntry 428 dict74Exec word_428 cf_428 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_428
def fastEntry_429 : TangleCEntryF :=
  mkFastLinearCEntryF 429 dict74Exec word_429 ms_429 cf_429 eqR_429 eqI_429 lbl_429 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_429
def fastEntry_430 : TangleCEntryF :=
  mkFastLinearCEntryF 430 dict74Exec word_430 ms_430 cf_430 eqR_430 eqI_430 lbl_430 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_430
def fastEntry_431 : TangleCEntryF :=
  mkFastLinearCEntryF 431 dict74Exec word_431 ms_431 cf_431 eqR_431 eqI_431 lbl_431 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_431
def fastEntry_432 : TangleCEntryF :=
  mkFastLinearCEntryF 432 dict74Exec word_432 ms_432 cf_432 eqR_432 eqI_432 lbl_432 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_432
def fastEntry_433 : TangleCEntryM :=
  mkFastLinearCEntryM 433 dict74Exec word_433 ms_433 cf_433 eqR_433 eqI_433 lbl_433 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_433
def fastEntry_434 : TangleCEntryF :=
  mkFastLinearCEntryF 434 dict74Exec word_434 ms_434 cf_434 eqR_434 eqI_434 lbl_434 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_434
def fastEntry_435 : TangleCEntryF :=
  mkFastLinearCEntryF 435 dict74Exec word_435 ms_435 cf_435 eqR_435 eqI_435 lbl_435 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_435
def fastEntry_437 : TangleCEntryF :=
  mkFastLinearCEntryF 437 dict74Exec word_437 ms_437 cf_437 eqR_437 eqI_437 lbl_437 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_437
def fastEntry_438 : TangleDEntry :=
  mkFastLinearDEntry 438 dict74Exec word_438 cf_438 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_438
def fastEntry_439 : TangleCEntryM :=
  mkFastLinearCEntryM 439 dict74Exec word_439 ms_439 cf_439 eqR_439 eqI_439 lbl_439 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_439
def fastEntry_441 : TangleCEntryF :=
  mkFastLinearCEntryF 441 dict74Exec word_441 ms_441 cf_441 eqR_441 eqI_441 lbl_441 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_441
def fastEntry_442 : TangleCEntryF :=
  mkFastLinearCEntryF 442 dict74Exec word_442 ms_442 cf_442 eqR_442 eqI_442 lbl_442 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_442
def fastEntry_443 : TangleCEntryF :=
  mkFastLinearCEntryF 443 dict74Exec word_443 ms_443 cf_443 eqR_443 eqI_443 lbl_443 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_443
def fastEntry_444 : TangleCEntryF :=
  mkFastLinearCEntryF 444 dict74Exec word_444 ms_444 cf_444 eqR_444 eqI_444 lbl_444 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_444
def fastEntry_445 : TangleCEntryF :=
  mkFastLinearCEntryF 445 dict74Exec word_445 ms_445 cf_445 eqR_445 eqI_445 lbl_445 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_445
def fastEntry_446 : TangleCEntryF :=
  mkFastLinearCEntryF 446 dict74Exec word_446 ms_446 cf_446 eqR_446 eqI_446 lbl_446 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_446
def fastEntry_447 : TangleCEntryF :=
  mkFastLinearCEntryF 447 dict74Exec word_447 ms_447 cf_447 eqR_447 eqI_447 lbl_447 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_447
def fastEntry_448 : TangleCEntryF :=
  mkFastLinearCEntryF 448 dict74Exec word_448 ms_448 cf_448 eqR_448 eqI_448 lbl_448 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_448
def fastEntry_449 : TangleCEntryF :=
  mkFastLinearCEntryF 449 dict74Exec word_449 ms_449 cf_449 eqR_449 eqI_449 lbl_449 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_449
def fastEntry_450 : TangleDEntry :=
  mkFastLinearDEntry 450 dict74Exec word_450 cf_450 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_450
def fastEntry_451 : TangleCEntryF :=
  mkFastLinearCEntryF 451 dict74Exec word_451 ms_451 cf_451 eqR_451 eqI_451 lbl_451 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_451
def fastEntry_452 : TangleDEntry :=
  mkFastLinearDEntry 452 dict74Exec word_452 cf_452 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_452
def fastEntry_453 : TangleCEntryF :=
  mkFastLinearCEntryF 453 dict74Exec word_453 ms_453 cf_453 eqR_453 eqI_453 lbl_453 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_453
def fastEntry_454 : TangleCEntryF :=
  mkFastLinearCEntryF 454 dict74Exec word_454 ms_454 cf_454 eqR_454 eqI_454 lbl_454 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_454
def fastEntry_455 : TangleCEntryF :=
  mkFastLinearCEntryF 455 dict74Exec word_455 ms_455 cf_455 eqR_455 eqI_455 lbl_455 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_455
def fastEntry_456 : TangleCEntryF :=
  mkFastLinearCEntryF 456 dict74Exec word_456 ms_456 cf_456 eqR_456 eqI_456 lbl_456 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_456
def fastEntry_457 : TangleCEntryF :=
  mkFastLinearCEntryF 457 dict74Exec word_457 ms_457 cf_457 eqR_457 eqI_457 lbl_457 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_457
def fastEntry_458 : TangleCEntryF :=
  mkFastLinearCEntryF 458 dict74Exec word_458 ms_458 cf_458 eqR_458 eqI_458 lbl_458 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_458
def fastEntry_459 : TangleCEntryF :=
  mkFastLinearCEntryF 459 dict74Exec word_459 ms_459 cf_459 eqR_459 eqI_459 lbl_459 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_459
def fastEntry_460 : TangleCEntryF :=
  mkFastLinearCEntryF 460 dict74Exec word_460 ms_460 cf_460 eqR_460 eqI_460 lbl_460 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_460
def fastEntry_461 : TangleCEntryM :=
  mkFastLinearCEntryM 461 dict74Exec word_461 ms_461 cf_461 eqR_461 eqI_461 lbl_461 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_461
def fastEntry_462 : TangleCEntryM :=
  mkFastLinearCEntryM 462 dict74Exec word_462 ms_462 cf_462 eqR_462 eqI_462 lbl_462 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_462
def fastEntry_463 : TangleCEntryF :=
  mkFastLinearCEntryF 463 dict74Exec word_463 ms_463 cf_463 eqR_463 eqI_463 lbl_463 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_463
def fastEntry_464 : TangleCEntryF :=
  mkFastLinearCEntryF 464 dict74Exec word_464 ms_464 cf_464 eqR_464 eqI_464 lbl_464 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_464
def fastEntry_465 : TangleCEntryF :=
  mkFastLinearCEntryF 465 dict74Exec word_465 ms_465 cf_465 eqR_465 eqI_465 lbl_465 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_465
def fastEntry_466 : TangleCEntryF :=
  mkFastLinearCEntryF 466 dict74Exec word_466 ms_466 cf_466 eqR_466 eqI_466 lbl_466 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_466
def fastEntry_467 : TangleCEntryF :=
  mkFastLinearCEntryF 467 dict74Exec word_467 ms_467 cf_467 eqR_467 eqI_467 lbl_467 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_467
def fastEntry_468 : TangleCEntryM :=
  mkFastLinearCEntryM 468 dict74Exec word_468 ms_468 cf_468 eqR_468 eqI_468 lbl_468 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_468
def fastEntry_469 : TangleCEntryM :=
  mkFastLinearCEntryM 469 dict74Exec word_469 ms_469 cf_469 eqR_469 eqI_469 lbl_469 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_469
def fastEntry_470 : TangleCEntryF :=
  mkFastLinearCEntryF 470 dict74Exec word_470 ms_470 cf_470 eqR_470 eqI_470 lbl_470 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_470
def fastEntry_472 : TangleDEntry :=
  mkFastLinearDEntry 472 dict74Exec word_472 cf_472 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_472
def fastEntry_473 : TangleCEntryF :=
  mkFastLinearCEntryF 473 dict74Exec word_473 ms_473 cf_473 eqR_473 eqI_473 lbl_473 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_473
def fastEntry_474 : TangleCEntryF :=
  mkFastLinearCEntryF 474 dict74Exec word_474 ms_474 cf_474 eqR_474 eqI_474 lbl_474 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_474
def fastEntry_475 : TangleCEntryF :=
  mkFastLinearCEntryF 475 dict74Exec word_475 ms_475 cf_475 eqR_475 eqI_475 lbl_475 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_475
def fastEntry_476 : TangleCEntryF :=
  mkFastLinearCEntryF 476 dict74Exec word_476 ms_476 cf_476 eqR_476 eqI_476 lbl_476 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_476
def fastEntry_477 : TangleCEntryF :=
  mkFastLinearCEntryF 477 dict74Exec word_477 ms_477 cf_477 eqR_477 eqI_477 lbl_477 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_477
def fastEntry_478 : TangleCEntryF :=
  mkFastLinearCEntryF 478 dict74Exec word_478 ms_478 cf_478 eqR_478 eqI_478 lbl_478 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_478
def fastEntry_479 : TangleCEntryF :=
  mkFastLinearCEntryF 479 dict74Exec word_479 ms_479 cf_479 eqR_479 eqI_479 lbl_479 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_479
def fastEntry_480 : TangleCEntryF :=
  mkFastLinearCEntryF 480 dict74Exec word_480 ms_480 cf_480 eqR_480 eqI_480 lbl_480 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_480
def fastEntry_481 : TangleDEntry :=
  mkFastLinearDEntry 481 dict74Exec word_481 cf_481 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_481
def fastEntry_482 : TangleDEntry :=
  mkFastLinearDEntry 482 dict74Exec word_482 cf_482 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_482
def fastEntry_483 : TangleDEntry :=
  mkFastLinearDEntry 483 dict74Exec word_483 cf_483 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_483
def fastEntry_484 : TangleDEntry :=
  mkFastLinearDEntry 484 dict74Exec word_484 cf_484 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_484
def fastEntry_486 : TangleDEntry :=
  mkFastLinearDEntry 486 dict74Exec word_486 cf_486 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_486
def fastEntry_488 : TangleCEntryM :=
  mkFastLinearCEntryM 488 dict74Exec word_488 ms_488 cf_488 eqR_488 eqI_488 lbl_488 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_488
def fastEntry_489 : TangleCEntryF :=
  mkFastLinearCEntryF 489 dict74Exec word_489 ms_489 cf_489 eqR_489 eqI_489 lbl_489 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_489
def fastEntry_490 : TangleDEntry :=
  mkFastLinearDEntry 490 dict74Exec word_490 cf_490 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_490
def fastEntry_491 : TangleDEntry :=
  mkFastLinearDEntry 491 dict74Exec word_491 cf_491 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_491
def fastEntry_492 : TangleCEntryF :=
  mkFastLinearCEntryF 492 dict74Exec word_492 ms_492 cf_492 eqR_492 eqI_492 lbl_492 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_492
def fastEntry_493 : TangleDEntry :=
  mkFastLinearDEntry 493 dict74Exec word_493 cf_493 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_493
def fastEntry_494 : TangleDEntry :=
  mkFastLinearDEntry 494 dict74Exec word_494 cf_494 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_494
def fastEntry_495 : TangleDEntry :=
  mkFastLinearDEntry 495 dict74Exec word_495 cf_495 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_495
def fastEntry_496 : TangleCEntryF :=
  mkFastLinearCEntryF 496 dict74Exec word_496 ms_496 cf_496 eqR_496 eqI_496 lbl_496 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_496
def fastEntry_497 : TangleCEntryF :=
  mkFastLinearCEntryF 497 dict74Exec word_497 ms_497 cf_497 eqR_497 eqI_497 lbl_497 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_497
def fastEntry_498 : TangleCEntryF :=
  mkFastLinearCEntryF 498 dict74Exec word_498 ms_498 cf_498 eqR_498 eqI_498 lbl_498 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_498
def fastEntry_499 : TangleCEntryF :=
  mkFastLinearCEntryF 499 dict74Exec word_499 ms_499 cf_499 eqR_499 eqI_499 lbl_499 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_499
def fastEntry_500 : TangleCEntryF :=
  mkFastLinearCEntryF 500 dict74Exec word_500 ms_500 cf_500 eqR_500 eqI_500 lbl_500 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_500
def fastEntry_501 : TangleCEntryF :=
  mkFastLinearCEntryF 501 dict74Exec word_501 ms_501 cf_501 eqR_501 eqI_501 lbl_501 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_501
def fastEntry_502 : TangleCEntryF :=
  mkFastLinearCEntryF 502 dict74Exec word_502 ms_502 cf_502 eqR_502 eqI_502 lbl_502 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_502
def fastEntry_503 : TangleCEntryF :=
  mkFastLinearCEntryF 503 dict74Exec word_503 ms_503 cf_503 eqR_503 eqI_503 lbl_503 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_503
def fastEntry_504 : TangleCEntryF :=
  mkFastLinearCEntryF 504 dict74Exec word_504 ms_504 cf_504 eqR_504 eqI_504 lbl_504 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_504
def fastEntry_506 : TangleCEntryF :=
  mkFastLinearCEntryF 506 dict74Exec word_506 ms_506 cf_506 eqR_506 eqI_506 lbl_506 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_506
def fastEntry_507 : TangleCEntryF :=
  mkFastLinearCEntryF 507 dict74Exec word_507 ms_507 cf_507 eqR_507 eqI_507 lbl_507 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_507
def fastEntry_508 : TangleCEntryF :=
  mkFastLinearCEntryF 508 dict74Exec word_508 ms_508 cf_508 eqR_508 eqI_508 lbl_508 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_508
def fastEntry_509 : TangleCEntryF :=
  mkFastLinearCEntryF 509 dict74Exec word_509 ms_509 cf_509 eqR_509 eqI_509 lbl_509 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_509
def fastEntry_510 : TangleCEntryF :=
  mkFastLinearCEntryF 510 dict74Exec word_510 ms_510 cf_510 eqR_510 eqI_510 lbl_510 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_510
def fastEntry_511 : TangleDEntry :=
  mkFastLinearDEntry 511 dict74Exec word_511 cf_511 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_511
def fastEntry_512 : TangleCEntryF :=
  mkFastLinearCEntryF 512 dict74Exec word_512 ms_512 cf_512 eqR_512 eqI_512 lbl_512 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_512
def fastEntry_514 : TangleDEntry :=
  mkFastLinearDEntry 514 dict74Exec word_514 cf_514 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_514
def fastEntry_517 : TangleDEntry :=
  mkFastLinearDEntry 517 dict74Exec word_517 cf_517 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_517
def fastEntry_518 : TangleCEntryF :=
  mkFastLinearCEntryF 518 dict74Exec word_518 ms_518 cf_518 eqR_518 eqI_518 lbl_518 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_518
def fastEntry_519 : TangleCEntryM :=
  mkFastLinearCEntryM 519 dict74Exec word_519 ms_519 cf_519 eqR_519 eqI_519 lbl_519 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_519
def fastEntry_520 : TangleCEntryF :=
  mkFastLinearCEntryF 520 dict74Exec word_520 ms_520 cf_520 eqR_520 eqI_520 lbl_520 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_520
def fastEntry_521 : TangleCEntryF :=
  mkFastLinearCEntryF 521 dict74Exec word_521 ms_521 cf_521 eqR_521 eqI_521 lbl_521 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_521
def fastEntry_522 : TangleDEntry :=
  mkFastLinearDEntry 522 dict74Exec word_522 cf_522 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_522
def fastEntry_523 : TangleCEntryF :=
  mkFastLinearCEntryF 523 dict74Exec word_523 ms_523 cf_523 eqR_523 eqI_523 lbl_523 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_523
def fastEntry_524 : TangleDEntry :=
  mkFastLinearDEntry 524 dict74Exec word_524 cf_524 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_524
def fastEntry_525 : TangleDEntry :=
  mkFastLinearDEntry 525 dict74Exec word_525 cf_525 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_525
def fastEntry_526 : TangleDEntry :=
  mkFastLinearDEntry 526 dict74Exec word_526 cf_526 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_526
def fastEntry_527 : TangleCEntryF :=
  mkFastLinearCEntryF 527 dict74Exec word_527 ms_527 cf_527 eqR_527 eqI_527 lbl_527 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_527
def fastEntry_528 : TangleDEntry :=
  mkFastLinearDEntry 528 dict74Exec word_528 cf_528 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_528
def fastEntry_529 : TangleDEntry :=
  mkFastLinearDEntry 529 dict74Exec word_529 cf_529 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_529
def fastEntry_531 : TangleCEntryF :=
  mkFastLinearCEntryF 531 dict74Exec word_531 ms_531 cf_531 eqR_531 eqI_531 lbl_531 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_531
def fastEntry_532 : TangleCEntryF :=
  mkFastLinearCEntryF 532 dict74Exec word_532 ms_532 cf_532 eqR_532 eqI_532 lbl_532 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_532
def fastEntry_533 : TangleCEntryF :=
  mkFastLinearCEntryF 533 dict74Exec word_533 ms_533 cf_533 eqR_533 eqI_533 lbl_533 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_533
def fastEntry_535 : TangleCEntryF :=
  mkFastLinearCEntryF 535 dict74Exec word_535 ms_535 cf_535 eqR_535 eqI_535 lbl_535 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_535
def fastEntry_536 : TangleDEntry :=
  mkFastLinearDEntry 536 dict74Exec word_536 cf_536 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_536
def fastEntry_537 : TangleCEntryF :=
  mkFastLinearCEntryF 537 dict74Exec word_537 ms_537 cf_537 eqR_537 eqI_537 lbl_537 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_537
def fastEntry_538 : TangleCEntryF :=
  mkFastLinearCEntryF 538 dict74Exec word_538 ms_538 cf_538 eqR_538 eqI_538 lbl_538 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_538
def fastEntry_539 : TangleCEntryF :=
  mkFastLinearCEntryF 539 dict74Exec word_539 ms_539 cf_539 eqR_539 eqI_539 lbl_539 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_539
def fastEntry_540 : TangleCEntryF :=
  mkFastLinearCEntryF 540 dict74Exec word_540 ms_540 cf_540 eqR_540 eqI_540 lbl_540 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_540
def fastEntry_541 : TangleCEntryF :=
  mkFastLinearCEntryF 541 dict74Exec word_541 ms_541 cf_541 eqR_541 eqI_541 lbl_541 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_541
def fastEntry_542 : TangleCEntryF :=
  mkFastLinearCEntryF 542 dict74Exec word_542 ms_542 cf_542 eqR_542 eqI_542 lbl_542 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_542
def fastEntry_543 : TangleCEntryF :=
  mkFastLinearCEntryF 543 dict74Exec word_543 ms_543 cf_543 eqR_543 eqI_543 lbl_543 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_543
def fastEntry_544 : TangleCEntryM :=
  mkFastLinearCEntryM 544 dict74Exec word_544 ms_544 cf_544 eqR_544 eqI_544 lbl_544 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_544
def fastEntry_546 : TangleCEntryF :=
  mkFastLinearCEntryF 546 dict74Exec word_546 ms_546 cf_546 eqR_546 eqI_546 lbl_546 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_546
def fastEntry_548 : TangleDEntry :=
  mkFastLinearDEntry 548 dict74Exec word_548 cf_548 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_548
def fastEntry_549 : TangleCEntryF :=
  mkFastLinearCEntryF 549 dict74Exec word_549 ms_549 cf_549 eqR_549 eqI_549 lbl_549 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_549
def fastEntry_550 : TangleCEntryF :=
  mkFastLinearCEntryF 550 dict74Exec word_550 ms_550 cf_550 eqR_550 eqI_550 lbl_550 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_550
def fastEntry_551 : TangleCEntryF :=
  mkFastLinearCEntryF 551 dict74Exec word_551 ms_551 cf_551 eqR_551 eqI_551 lbl_551 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_551
def fastEntry_553 : TangleCEntryF :=
  mkFastLinearCEntryF 553 dict74Exec word_553 ms_553 cf_553 eqR_553 eqI_553 lbl_553 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_553
def fastEntry_554 : TangleCEntryF :=
  mkFastLinearCEntryF 554 dict74Exec word_554 ms_554 cf_554 eqR_554 eqI_554 lbl_554 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_554
def fastEntry_555 : TangleDEntry :=
  mkFastLinearDEntry 555 dict74Exec word_555 cf_555 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_555
def fastEntry_556 : TangleCEntryF :=
  mkFastLinearCEntryF 556 dict74Exec word_556 ms_556 cf_556 eqR_556 eqI_556 lbl_556 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_556
def fastEntry_557 : TangleCEntryF :=
  mkFastLinearCEntryF 557 dict74Exec word_557 ms_557 cf_557 eqR_557 eqI_557 lbl_557 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_557
def fastEntry_558 : TangleCEntryF :=
  mkFastLinearCEntryF 558 dict74Exec word_558 ms_558 cf_558 eqR_558 eqI_558 lbl_558 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_558
def fastEntry_559 : TangleDEntry :=
  mkFastLinearDEntry 559 dict74Exec word_559 cf_559 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_559
def fastEntry_560 : TangleDEntry :=
  mkFastLinearDEntry 560 dict74Exec word_560 cf_560 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_560
def fastEntry_561 : TangleCEntryF :=
  mkFastLinearCEntryF 561 dict74Exec word_561 ms_561 cf_561 eqR_561 eqI_561 lbl_561 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_561
def fastEntry_562 : TangleCEntryF :=
  mkFastLinearCEntryF 562 dict74Exec word_562 ms_562 cf_562 eqR_562 eqI_562 lbl_562 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_562
def fastEntry_563 : TangleCEntryM :=
  mkFastLinearCEntryM 563 dict74Exec word_563 ms_563 cf_563 eqR_563 eqI_563 lbl_563 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_563
def fastEntry_564 : TangleDEntry :=
  mkFastLinearDEntry 564 dict74Exec word_564 cf_564 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_564
def fastEntry_565 : TangleDEntry :=
  mkFastLinearDEntry 565 dict74Exec word_565 cf_565 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_565
def fastEntry_566 : TangleDEntry :=
  mkFastLinearDEntry 566 dict74Exec word_566 cf_566 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_566
def fastEntry_567 : TangleDEntry :=
  mkFastLinearDEntry 567 dict74Exec word_567 cf_567 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_567
def fastEntry_568 : TangleDEntry :=
  mkFastLinearDEntry 568 dict74Exec word_568 cf_568 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_568
def fastEntry_569 : TangleCEntryF :=
  mkFastLinearCEntryF 569 dict74Exec word_569 ms_569 cf_569 eqR_569 eqI_569 lbl_569 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_569
def fastEntry_570 : TangleDEntry :=
  mkFastLinearDEntry 570 dict74Exec word_570 cf_570 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_570
def fastEntry_571 : TangleDEntry :=
  mkFastLinearDEntry 571 dict74Exec word_571 cf_571 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_571
def fastEntry_572 : TangleDEntry :=
  mkFastLinearDEntry 572 dict74Exec word_572 cf_572 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_572
def fastEntry_573 : TangleDEntry :=
  mkFastLinearDEntry 573 dict74Exec word_573 cf_573 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_573
def fastEntry_574 : TangleCEntryM :=
  mkFastLinearCEntryM 574 dict74Exec word_574 ms_574 cf_574 eqR_574 eqI_574 lbl_574 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_574
def fastEntry_575 : TangleCEntryF :=
  mkFastLinearCEntryF 575 dict74Exec word_575 ms_575 cf_575 eqR_575 eqI_575 lbl_575 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_575
def fastEntry_576 : TangleDEntry :=
  mkFastLinearDEntry 576 dict74Exec word_576 cf_576 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_576
def fastEntry_577 : TangleDEntry :=
  mkFastLinearDEntry 577 dict74Exec word_577 cf_577 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_577
def fastEntry_578 : TangleCEntryF :=
  mkFastLinearCEntryF 578 dict74Exec word_578 ms_578 cf_578 eqR_578 eqI_578 lbl_578 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_578
def fastEntry_579 : TangleDEntry :=
  mkFastLinearDEntry 579 dict74Exec word_579 cf_579 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_579
def fastEntry_580 : TangleDEntry :=
  mkFastLinearDEntry 580 dict74Exec word_580 cf_580 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_580
def fastEntry_581 : TangleCEntryF :=
  mkFastLinearCEntryF 581 dict74Exec word_581 ms_581 cf_581 eqR_581 eqI_581 lbl_581 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_581
def fastEntry_582 : TangleDEntry :=
  mkFastLinearDEntry 582 dict74Exec word_582 cf_582 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_582
def fastEntry_583 : TangleCEntryM :=
  mkFastLinearCEntryM 583 dict74Exec word_583 ms_583 cf_583 eqR_583 eqI_583 lbl_583 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_583
def fastEntry_584 : TangleCEntryF :=
  mkFastLinearCEntryF 584 dict74Exec word_584 ms_584 cf_584 eqR_584 eqI_584 lbl_584 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_584
def fastEntry_585 : TangleCEntryF :=
  mkFastLinearCEntryF 585 dict74Exec word_585 ms_585 cf_585 eqR_585 eqI_585 lbl_585 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_585
def fastEntry_586 : TangleCEntryF :=
  mkFastLinearCEntryF 586 dict74Exec word_586 ms_586 cf_586 eqR_586 eqI_586 lbl_586 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_586
def fastEntry_587 : TangleCEntryF :=
  mkFastLinearCEntryF 587 dict74Exec word_587 ms_587 cf_587 eqR_587 eqI_587 lbl_587 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_587
def fastEntry_588 : TangleCEntryM :=
  mkFastLinearCEntryM 588 dict74Exec word_588 ms_588 cf_588 eqR_588 eqI_588 lbl_588 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_588
def fastEntry_589 : TangleDEntry :=
  mkFastLinearDEntry 589 dict74Exec word_589 cf_589 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_589
def fastEntry_590 : TangleDEntry :=
  mkFastLinearDEntry 590 dict74Exec word_590 cf_590 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_590
def fastEntry_591 : TangleCEntryF :=
  mkFastLinearCEntryF 591 dict74Exec word_591 ms_591 cf_591 eqR_591 eqI_591 lbl_591 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_591
def fastEntry_592 : TangleCEntryF :=
  mkFastLinearCEntryF 592 dict74Exec word_592 ms_592 cf_592 eqR_592 eqI_592 lbl_592 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_592
def fastEntry_594 : TangleDEntry :=
  mkFastLinearDEntry 594 dict74Exec word_594 cf_594 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_594
def fastEntry_595 : TangleCEntryM :=
  mkFastLinearCEntryM 595 dict74Exec word_595 ms_595 cf_595 eqR_595 eqI_595 lbl_595 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_595
def fastEntry_596 : TangleCEntryF :=
  mkFastLinearCEntryF 596 dict74Exec word_596 ms_596 cf_596 eqR_596 eqI_596 lbl_596 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_596
def fastEntry_597 : TangleDEntry :=
  mkFastLinearDEntry 597 dict74Exec word_597 cf_597 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_597
def fastEntry_598 : TangleCEntryF :=
  mkFastLinearCEntryF 598 dict74Exec word_598 ms_598 cf_598 eqR_598 eqI_598 lbl_598 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_598
def fastEntry_599 : TangleDEntry :=
  mkFastLinearDEntry 599 dict74Exec word_599 cf_599 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_599
def fastEntry_600 : TangleCEntryM :=
  mkFastLinearCEntryM 600 dict74Exec word_600 ms_600 cf_600 eqR_600 eqI_600 lbl_600 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_600
def fastEntry_601 : TangleCEntryF :=
  mkFastLinearCEntryF 601 dict74Exec word_601 ms_601 cf_601 eqR_601 eqI_601 lbl_601 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_601
def fastEntry_602 : TangleCEntryF :=
  mkFastLinearCEntryF 602 dict74Exec word_602 ms_602 cf_602 eqR_602 eqI_602 lbl_602 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_602
def fastEntry_603 : TangleCEntryF :=
  mkFastLinearCEntryF 603 dict74Exec word_603 ms_603 cf_603 eqR_603 eqI_603 lbl_603 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_603
def fastEntry_604 : TangleDEntry :=
  mkFastLinearDEntry 604 dict74Exec word_604 cf_604 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_604
def fastEntry_605 : TangleDEntry :=
  mkFastLinearDEntry 605 dict74Exec word_605 cf_605 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_605
def fastEntry_606 : TangleDEntry :=
  mkFastLinearDEntry 606 dict74Exec word_606 cf_606 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_606
def fastEntry_607 : TangleDEntry :=
  mkFastLinearDEntry 607 dict74Exec word_607 cf_607 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_607
def fastEntry_609 : TangleDEntry :=
  mkFastLinearDEntry 609 dict74Exec word_609 cf_609 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_609
def fastEntry_610 : TangleDEntry :=
  mkFastLinearDEntry 610 dict74Exec word_610 cf_610 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_610
def fastEntry_611 : TangleDEntry :=
  mkFastLinearDEntry 611 dict74Exec word_611 cf_611 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_611
def fastEntry_612 : TangleCEntryM :=
  mkFastLinearCEntryM 612 dict74Exec word_612 ms_612 cf_612 eqR_612 eqI_612 lbl_612 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_612
def fastEntry_613 : TangleCEntryF :=
  mkFastLinearCEntryF 613 dict74Exec word_613 ms_613 cf_613 eqR_613 eqI_613 lbl_613 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_613
def fastEntry_614 : TangleCEntryM :=
  mkFastLinearCEntryM 614 dict74Exec word_614 ms_614 cf_614 eqR_614 eqI_614 lbl_614 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_614
def fastEntry_615 : TangleDEntry :=
  mkFastLinearDEntry 615 dict74Exec word_615 cf_615 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_615
def fastEntry_616 : TangleCEntryF :=
  mkFastLinearCEntryF 616 dict74Exec word_616 ms_616 cf_616 eqR_616 eqI_616 lbl_616 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_616
def fastEntry_617 : TangleCEntryF :=
  mkFastLinearCEntryF 617 dict74Exec word_617 ms_617 cf_617 eqR_617 eqI_617 lbl_617 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_617
def fastEntry_618 : TangleCEntryF :=
  mkFastLinearCEntryF 618 dict74Exec word_618 ms_618 cf_618 eqR_618 eqI_618 lbl_618 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_618
def fastEntry_621 : TangleDEntry :=
  mkFastLinearDEntry 621 dict74Exec word_621 cf_621 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_621
def fastEntry_622 : TangleCEntryF :=
  mkFastLinearCEntryF 622 dict74Exec word_622 ms_622 cf_622 eqR_622 eqI_622 lbl_622 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_622
def fastEntry_623 : TangleDEntry :=
  mkFastLinearDEntry 623 dict74Exec word_623 cf_623 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_623
def fastEntry_624 : TangleCEntryM :=
  mkFastLinearCEntryM 624 dict74Exec word_624 ms_624 cf_624 eqR_624 eqI_624 lbl_624 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_624
def fastEntry_625 : TangleCEntryF :=
  mkFastLinearCEntryF 625 dict74Exec word_625 ms_625 cf_625 eqR_625 eqI_625 lbl_625 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_625
def fastEntry_626 : TangleCEntryF :=
  mkFastLinearCEntryF 626 dict74Exec word_626 ms_626 cf_626 eqR_626 eqI_626 lbl_626 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_626
def fastEntry_627 : TangleDEntry :=
  mkFastLinearDEntry 627 dict74Exec word_627 cf_627 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_627
def fastEntry_628 : TangleDEntry :=
  mkFastLinearDEntry 628 dict74Exec word_628 cf_628 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_628
def fastEntry_629 : TangleCEntryF :=
  mkFastLinearCEntryF 629 dict74Exec word_629 ms_629 cf_629 eqR_629 eqI_629 lbl_629 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_629
def fastEntry_631 : TangleDEntry :=
  mkFastLinearDEntry 631 dict74Exec word_631 cf_631 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_631
def fastEntry_632 : TangleDEntry :=
  mkFastLinearDEntry 632 dict74Exec word_632 cf_632 K3SynthDict74.dict74Exec_valid_from_seedK3 cert_632

def fastTangleRegistry586 : TangleEngine.TangleRegistry where
  D := [fastEntry_0, fastEntry_1, fastEntry_2, fastEntry_4, fastEntry_5, fastEntry_6, fastEntry_7, fastEntry_8, fastEntry_9, fastEntry_11, fastEntry_12, fastEntry_13, fastEntry_15, fastEntry_16, fastEntry_17, fastEntry_18, fastEntry_20, fastEntry_21, fastEntry_23, fastEntry_24, fastEntry_26, fastEntry_27, fastEntry_29, fastEntry_30, fastEntry_32, fastEntry_36, fastEntry_37, fastEntry_40, fastEntry_43, fastEntry_44, fastEntry_45, fastEntry_47, fastEntry_49, fastEntry_50, fastEntry_52, fastEntry_56, fastEntry_58, fastEntry_60, fastEntry_64, fastEntry_66, fastEntry_67, fastEntry_68, fastEntry_69, fastEntry_70, fastEntry_71, fastEntry_75, fastEntry_76, fastEntry_78, fastEntry_80, fastEntry_81, fastEntry_83, fastEntry_84, fastEntry_85, fastEntry_86, fastEntry_87, fastEntry_90, fastEntry_91, fastEntry_92, fastEntry_96, fastEntry_97, fastEntry_98, fastEntry_99, fastEntry_104, fastEntry_105, fastEntry_106, fastEntry_108, fastEntry_109, fastEntry_110, fastEntry_112, fastEntry_117, fastEntry_119, fastEntry_120, fastEntry_129, fastEntry_132, fastEntry_133, fastEntry_146, fastEntry_149, fastEntry_150, fastEntry_153, fastEntry_154, fastEntry_155, fastEntry_156, fastEntry_157, fastEntry_167, fastEntry_170, fastEntry_172, fastEntry_173, fastEntry_174, fastEntry_175, fastEntry_176, fastEntry_190, fastEntry_201, fastEntry_207, fastEntry_219, fastEntry_222, fastEntry_223, fastEntry_224, fastEntry_235, fastEntry_237, fastEntry_239, fastEntry_240, fastEntry_242, fastEntry_243, fastEntry_246, fastEntry_247, fastEntry_271, fastEntry_272, fastEntry_273, fastEntry_275, fastEntry_279, fastEntry_312, fastEntry_313, fastEntry_315, fastEntry_323, fastEntry_324, fastEntry_325, fastEntry_328, fastEntry_330, fastEntry_332, fastEntry_334, fastEntry_336, fastEntry_337, fastEntry_343, fastEntry_347, fastEntry_348, fastEntry_349, fastEntry_351, fastEntry_354, fastEntry_359, fastEntry_360, fastEntry_362, fastEntry_363, fastEntry_369, fastEntry_375, fastEntry_382, fastEntry_383, fastEntry_385, fastEntry_386, fastEntry_387, fastEntry_388, fastEntry_389, fastEntry_390, fastEntry_391, fastEntry_392, fastEntry_394, fastEntry_395, fastEntry_397, fastEntry_399, fastEntry_400, fastEntry_401, fastEntry_404, fastEntry_405, fastEntry_406, fastEntry_407, fastEntry_408, fastEntry_413, fastEntry_415, fastEntry_416, fastEntry_417, fastEntry_419, fastEntry_420, fastEntry_421, fastEntry_422, fastEntry_423, fastEntry_424, fastEntry_428, fastEntry_438, fastEntry_450, fastEntry_452, fastEntry_472, fastEntry_481, fastEntry_482, fastEntry_483, fastEntry_484, fastEntry_486, fastEntry_490, fastEntry_491, fastEntry_493, fastEntry_494, fastEntry_495, fastEntry_511, fastEntry_514, fastEntry_517, fastEntry_522, fastEntry_524, fastEntry_525, fastEntry_526, fastEntry_528, fastEntry_529, fastEntry_536, fastEntry_548, fastEntry_555, fastEntry_559, fastEntry_560, fastEntry_564, fastEntry_565, fastEntry_566, fastEntry_567, fastEntry_568, fastEntry_570, fastEntry_571, fastEntry_572, fastEntry_573, fastEntry_576, fastEntry_577, fastEntry_579, fastEntry_580, fastEntry_582, fastEntry_589, fastEntry_590, fastEntry_594, fastEntry_597, fastEntry_599, fastEntry_604, fastEntry_605, fastEntry_606, fastEntry_607, fastEntry_609, fastEntry_610, fastEntry_611, fastEntry_615, fastEntry_621, fastEntry_623, fastEntry_627, fastEntry_628, fastEntry_631, fastEntry_632]
  C := []
  CF := [fastEntry_25, fastEntry_31, fastEntry_33, fastEntry_34, fastEntry_35, fastEntry_41, fastEntry_42, fastEntry_46, fastEntry_48, fastEntry_51, fastEntry_53, fastEntry_54, fastEntry_55, fastEntry_57, fastEntry_59, fastEntry_62, fastEntry_72, fastEntry_73, fastEntry_74, fastEntry_79, fastEntry_94, fastEntry_95, fastEntry_100, fastEntry_101, fastEntry_102, fastEntry_103, fastEntry_111, fastEntry_113, fastEntry_116, fastEntry_118, fastEntry_121, fastEntry_122, fastEntry_123, fastEntry_124, fastEntry_125, fastEntry_126, fastEntry_128, fastEntry_130, fastEntry_131, fastEntry_134, fastEntry_135, fastEntry_136, fastEntry_137, fastEntry_138, fastEntry_139, fastEntry_140, fastEntry_141, fastEntry_143, fastEntry_144, fastEntry_145, fastEntry_147, fastEntry_148, fastEntry_152, fastEntry_158, fastEntry_159, fastEntry_160, fastEntry_162, fastEntry_163, fastEntry_164, fastEntry_169, fastEntry_171, fastEntry_177, fastEntry_178, fastEntry_179, fastEntry_180, fastEntry_181, fastEntry_183, fastEntry_184, fastEntry_185, fastEntry_186, fastEntry_187, fastEntry_188, fastEntry_189, fastEntry_191, fastEntry_192, fastEntry_193, fastEntry_194, fastEntry_195, fastEntry_196, fastEntry_198, fastEntry_199, fastEntry_200, fastEntry_203, fastEntry_204, fastEntry_205, fastEntry_209, fastEntry_211, fastEntry_212, fastEntry_213, fastEntry_217, fastEntry_218, fastEntry_220, fastEntry_221, fastEntry_227, fastEntry_228, fastEntry_229, fastEntry_230, fastEntry_231, fastEntry_232, fastEntry_233, fastEntry_234, fastEntry_236, fastEntry_241, fastEntry_244, fastEntry_245, fastEntry_248, fastEntry_249, fastEntry_250, fastEntry_251, fastEntry_252, fastEntry_253, fastEntry_254, fastEntry_255, fastEntry_256, fastEntry_257, fastEntry_259, fastEntry_260, fastEntry_261, fastEntry_262, fastEntry_263, fastEntry_264, fastEntry_267, fastEntry_268, fastEntry_269, fastEntry_270, fastEntry_274, fastEntry_276, fastEntry_277, fastEntry_280, fastEntry_282, fastEntry_283, fastEntry_284, fastEntry_285, fastEntry_286, fastEntry_288, fastEntry_289, fastEntry_290, fastEntry_291, fastEntry_292, fastEntry_293, fastEntry_294, fastEntry_295, fastEntry_296, fastEntry_297, fastEntry_299, fastEntry_300, fastEntry_301, fastEntry_303, fastEntry_304, fastEntry_306, fastEntry_307, fastEntry_308, fastEntry_309, fastEntry_310, fastEntry_311, fastEntry_314, fastEntry_318, fastEntry_319, fastEntry_320, fastEntry_321, fastEntry_322, fastEntry_326, fastEntry_327, fastEntry_331, fastEntry_333, fastEntry_335, fastEntry_338, fastEntry_339, fastEntry_340, fastEntry_341, fastEntry_344, fastEntry_345, fastEntry_352, fastEntry_353, fastEntry_355, fastEntry_357, fastEntry_358, fastEntry_361, fastEntry_364, fastEntry_365, fastEntry_367, fastEntry_368, fastEntry_372, fastEntry_373, fastEntry_376, fastEntry_377, fastEntry_379, fastEntry_380, fastEntry_381, fastEntry_384, fastEntry_396, fastEntry_398, fastEntry_402, fastEntry_403, fastEntry_409, fastEntry_410, fastEntry_411, fastEntry_412, fastEntry_414, fastEntry_418, fastEntry_425, fastEntry_426, fastEntry_427, fastEntry_429, fastEntry_430, fastEntry_431, fastEntry_432, fastEntry_434, fastEntry_435, fastEntry_437, fastEntry_441, fastEntry_442, fastEntry_443, fastEntry_444, fastEntry_445, fastEntry_446, fastEntry_447, fastEntry_448, fastEntry_449, fastEntry_451, fastEntry_453, fastEntry_454, fastEntry_455, fastEntry_456, fastEntry_457, fastEntry_458, fastEntry_459, fastEntry_460, fastEntry_463, fastEntry_464, fastEntry_465, fastEntry_466, fastEntry_467, fastEntry_470, fastEntry_473, fastEntry_474, fastEntry_475, fastEntry_476, fastEntry_477, fastEntry_478, fastEntry_479, fastEntry_480, fastEntry_489, fastEntry_492, fastEntry_496, fastEntry_497, fastEntry_498, fastEntry_499, fastEntry_500, fastEntry_501, fastEntry_502, fastEntry_503, fastEntry_504, fastEntry_506, fastEntry_507, fastEntry_508, fastEntry_509, fastEntry_510, fastEntry_512, fastEntry_518, fastEntry_520, fastEntry_521, fastEntry_523, fastEntry_527, fastEntry_531, fastEntry_532, fastEntry_533, fastEntry_535, fastEntry_537, fastEntry_538, fastEntry_539, fastEntry_540, fastEntry_541, fastEntry_542, fastEntry_543, fastEntry_546, fastEntry_549, fastEntry_550, fastEntry_551, fastEntry_553, fastEntry_554, fastEntry_556, fastEntry_557, fastEntry_558, fastEntry_561, fastEntry_562, fastEntry_569, fastEntry_575, fastEntry_578, fastEntry_581, fastEntry_584, fastEntry_585, fastEntry_586, fastEntry_587, fastEntry_591, fastEntry_592, fastEntry_596, fastEntry_598, fastEntry_601, fastEntry_602, fastEntry_603, fastEntry_613, fastEntry_616, fastEntry_617, fastEntry_618, fastEntry_622, fastEntry_625, fastEntry_626, fastEntry_629]
  CM := [fastEntry_3, fastEntry_10, fastEntry_14, fastEntry_22, fastEntry_28, fastEntry_38, fastEntry_39, fastEntry_61, fastEntry_63, fastEntry_65, fastEntry_82, fastEntry_88, fastEntry_89, fastEntry_115, fastEntry_127, fastEntry_142, fastEntry_151, fastEntry_165, fastEntry_168, fastEntry_202, fastEntry_206, fastEntry_215, fastEntry_216, fastEntry_258, fastEntry_287, fastEntry_329, fastEntry_342, fastEntry_346, fastEntry_356, fastEntry_370, fastEntry_371, fastEntry_393, fastEntry_433, fastEntry_439, fastEntry_461, fastEntry_462, fastEntry_468, fastEntry_469, fastEntry_488, fastEntry_519, fastEntry_544, fastEntry_563, fastEntry_574, fastEntry_583, fastEntry_588, fastEntry_595, fastEntry_600, fastEntry_612, fastEntry_614, fastEntry_624]

def fastTangleRegistry585 : TangleEngine.TangleRegistry where
  D := [fastEntry_0, fastEntry_1, fastEntry_2, fastEntry_4, fastEntry_5, fastEntry_6, fastEntry_7, fastEntry_8, fastEntry_9, fastEntry_11, fastEntry_12, fastEntry_13, fastEntry_15, fastEntry_16, fastEntry_17, fastEntry_18, fastEntry_20, fastEntry_21, fastEntry_23, fastEntry_24, fastEntry_26, fastEntry_27, fastEntry_29, fastEntry_30, fastEntry_32, fastEntry_36, fastEntry_37, fastEntry_40, fastEntry_43, fastEntry_44, fastEntry_45, fastEntry_47, fastEntry_49, fastEntry_50, fastEntry_52, fastEntry_56, fastEntry_58, fastEntry_60, fastEntry_64, fastEntry_66, fastEntry_67, fastEntry_68, fastEntry_69, fastEntry_70, fastEntry_71, fastEntry_75, fastEntry_76, fastEntry_78, fastEntry_80, fastEntry_81, fastEntry_83, fastEntry_84, fastEntry_85, fastEntry_86, fastEntry_87, fastEntry_90, fastEntry_91, fastEntry_92, fastEntry_96, fastEntry_97, fastEntry_98, fastEntry_99, fastEntry_104, fastEntry_105, fastEntry_106, fastEntry_108, fastEntry_109, fastEntry_110, fastEntry_112, fastEntry_117, fastEntry_119, fastEntry_120, fastEntry_129, fastEntry_132, fastEntry_133, fastEntry_146, fastEntry_149, fastEntry_150, fastEntry_153, fastEntry_154, fastEntry_155, fastEntry_156, fastEntry_157, fastEntry_167, fastEntry_170, fastEntry_172, fastEntry_173, fastEntry_174, fastEntry_175, fastEntry_176, fastEntry_190, fastEntry_201, fastEntry_207, fastEntry_219, fastEntry_222, fastEntry_223, fastEntry_224, fastEntry_235, fastEntry_237, fastEntry_239, fastEntry_240, fastEntry_242, fastEntry_243, fastEntry_246, fastEntry_247, fastEntry_271, fastEntry_272, fastEntry_273, fastEntry_275, fastEntry_279, fastEntry_312, fastEntry_313, fastEntry_315, fastEntry_323, fastEntry_324, fastEntry_325, fastEntry_328, fastEntry_330, fastEntry_332, fastEntry_334, fastEntry_336, fastEntry_337, fastEntry_343, fastEntry_347, fastEntry_348, fastEntry_349, fastEntry_351, fastEntry_354, fastEntry_359, fastEntry_360, fastEntry_362, fastEntry_363, fastEntry_369, fastEntry_375, fastEntry_382, fastEntry_383, fastEntry_385, fastEntry_386, fastEntry_387, fastEntry_388, fastEntry_389, fastEntry_390, fastEntry_391, fastEntry_392, fastEntry_394, fastEntry_395, fastEntry_397, fastEntry_399, fastEntry_400, fastEntry_401, fastEntry_404, fastEntry_405, fastEntry_406, fastEntry_407, fastEntry_408, fastEntry_413, fastEntry_415, fastEntry_416, fastEntry_417, fastEntry_419, fastEntry_420, fastEntry_421, fastEntry_422, fastEntry_423, fastEntry_424, fastEntry_428, fastEntry_438, fastEntry_450, fastEntry_452, fastEntry_472, fastEntry_481, fastEntry_482, fastEntry_483, fastEntry_484, fastEntry_486, fastEntry_490, fastEntry_491, fastEntry_493, fastEntry_494, fastEntry_495, fastEntry_511, fastEntry_514, fastEntry_517, fastEntry_522, fastEntry_524, fastEntry_525, fastEntry_526, fastEntry_528, fastEntry_529, fastEntry_536, fastEntry_548, fastEntry_555, fastEntry_559, fastEntry_560, fastEntry_564, fastEntry_565, fastEntry_566, fastEntry_567, fastEntry_568, fastEntry_570, fastEntry_571, fastEntry_572, fastEntry_573, fastEntry_576, fastEntry_577, fastEntry_579, fastEntry_580, fastEntry_582, fastEntry_589, fastEntry_590, fastEntry_594, fastEntry_597, fastEntry_599, fastEntry_604, fastEntry_605, fastEntry_606, fastEntry_607, fastEntry_609, fastEntry_610, fastEntry_611, fastEntry_615, fastEntry_621, fastEntry_623, fastEntry_628, fastEntry_631, fastEntry_632]
  C := []
  CF := [fastEntry_25, fastEntry_31, fastEntry_33, fastEntry_34, fastEntry_35, fastEntry_41, fastEntry_42, fastEntry_46, fastEntry_48, fastEntry_51, fastEntry_53, fastEntry_54, fastEntry_55, fastEntry_57, fastEntry_59, fastEntry_62, fastEntry_72, fastEntry_73, fastEntry_74, fastEntry_79, fastEntry_94, fastEntry_95, fastEntry_100, fastEntry_101, fastEntry_102, fastEntry_103, fastEntry_111, fastEntry_113, fastEntry_116, fastEntry_118, fastEntry_121, fastEntry_122, fastEntry_123, fastEntry_124, fastEntry_125, fastEntry_126, fastEntry_128, fastEntry_130, fastEntry_131, fastEntry_134, fastEntry_135, fastEntry_136, fastEntry_137, fastEntry_138, fastEntry_139, fastEntry_140, fastEntry_141, fastEntry_143, fastEntry_144, fastEntry_145, fastEntry_147, fastEntry_148, fastEntry_152, fastEntry_158, fastEntry_159, fastEntry_160, fastEntry_162, fastEntry_163, fastEntry_164, fastEntry_169, fastEntry_171, fastEntry_177, fastEntry_178, fastEntry_179, fastEntry_180, fastEntry_181, fastEntry_183, fastEntry_184, fastEntry_185, fastEntry_186, fastEntry_187, fastEntry_188, fastEntry_189, fastEntry_191, fastEntry_192, fastEntry_193, fastEntry_194, fastEntry_195, fastEntry_196, fastEntry_198, fastEntry_199, fastEntry_200, fastEntry_203, fastEntry_204, fastEntry_205, fastEntry_209, fastEntry_211, fastEntry_212, fastEntry_213, fastEntry_217, fastEntry_218, fastEntry_220, fastEntry_221, fastEntry_227, fastEntry_228, fastEntry_229, fastEntry_230, fastEntry_231, fastEntry_232, fastEntry_233, fastEntry_234, fastEntry_236, fastEntry_241, fastEntry_244, fastEntry_245, fastEntry_248, fastEntry_249, fastEntry_250, fastEntry_251, fastEntry_252, fastEntry_253, fastEntry_254, fastEntry_255, fastEntry_256, fastEntry_257, fastEntry_259, fastEntry_260, fastEntry_261, fastEntry_262, fastEntry_263, fastEntry_264, fastEntry_267, fastEntry_268, fastEntry_269, fastEntry_270, fastEntry_274, fastEntry_276, fastEntry_277, fastEntry_280, fastEntry_282, fastEntry_283, fastEntry_284, fastEntry_285, fastEntry_286, fastEntry_288, fastEntry_289, fastEntry_290, fastEntry_291, fastEntry_292, fastEntry_293, fastEntry_294, fastEntry_295, fastEntry_296, fastEntry_297, fastEntry_299, fastEntry_300, fastEntry_301, fastEntry_303, fastEntry_304, fastEntry_306, fastEntry_307, fastEntry_308, fastEntry_309, fastEntry_310, fastEntry_311, fastEntry_314, fastEntry_318, fastEntry_319, fastEntry_320, fastEntry_321, fastEntry_322, fastEntry_326, fastEntry_327, fastEntry_331, fastEntry_333, fastEntry_335, fastEntry_338, fastEntry_339, fastEntry_340, fastEntry_341, fastEntry_344, fastEntry_345, fastEntry_352, fastEntry_353, fastEntry_355, fastEntry_357, fastEntry_358, fastEntry_361, fastEntry_364, fastEntry_365, fastEntry_367, fastEntry_368, fastEntry_372, fastEntry_373, fastEntry_376, fastEntry_377, fastEntry_379, fastEntry_380, fastEntry_381, fastEntry_384, fastEntry_396, fastEntry_398, fastEntry_402, fastEntry_403, fastEntry_409, fastEntry_410, fastEntry_411, fastEntry_412, fastEntry_414, fastEntry_418, fastEntry_425, fastEntry_426, fastEntry_427, fastEntry_429, fastEntry_430, fastEntry_431, fastEntry_432, fastEntry_434, fastEntry_435, fastEntry_437, fastEntry_441, fastEntry_442, fastEntry_443, fastEntry_444, fastEntry_445, fastEntry_446, fastEntry_447, fastEntry_448, fastEntry_449, fastEntry_451, fastEntry_453, fastEntry_454, fastEntry_455, fastEntry_456, fastEntry_457, fastEntry_458, fastEntry_459, fastEntry_460, fastEntry_463, fastEntry_464, fastEntry_465, fastEntry_466, fastEntry_467, fastEntry_470, fastEntry_473, fastEntry_474, fastEntry_475, fastEntry_476, fastEntry_477, fastEntry_478, fastEntry_479, fastEntry_480, fastEntry_489, fastEntry_492, fastEntry_496, fastEntry_497, fastEntry_498, fastEntry_499, fastEntry_500, fastEntry_501, fastEntry_502, fastEntry_503, fastEntry_504, fastEntry_506, fastEntry_507, fastEntry_508, fastEntry_509, fastEntry_510, fastEntry_512, fastEntry_518, fastEntry_520, fastEntry_521, fastEntry_523, fastEntry_527, fastEntry_531, fastEntry_532, fastEntry_533, fastEntry_535, fastEntry_537, fastEntry_538, fastEntry_539, fastEntry_540, fastEntry_541, fastEntry_542, fastEntry_543, fastEntry_546, fastEntry_549, fastEntry_550, fastEntry_551, fastEntry_553, fastEntry_554, fastEntry_556, fastEntry_557, fastEntry_558, fastEntry_561, fastEntry_562, fastEntry_569, fastEntry_575, fastEntry_578, fastEntry_581, fastEntry_584, fastEntry_585, fastEntry_586, fastEntry_587, fastEntry_591, fastEntry_592, fastEntry_596, fastEntry_598, fastEntry_601, fastEntry_602, fastEntry_603, fastEntry_613, fastEntry_616, fastEntry_617, fastEntry_618, fastEntry_622, fastEntry_625, fastEntry_626, fastEntry_629]
  CM := [fastEntry_3, fastEntry_10, fastEntry_14, fastEntry_22, fastEntry_28, fastEntry_38, fastEntry_39, fastEntry_61, fastEntry_63, fastEntry_65, fastEntry_82, fastEntry_88, fastEntry_89, fastEntry_115, fastEntry_127, fastEntry_142, fastEntry_151, fastEntry_165, fastEntry_168, fastEntry_202, fastEntry_206, fastEntry_215, fastEntry_216, fastEntry_258, fastEntry_287, fastEntry_329, fastEntry_342, fastEntry_346, fastEntry_356, fastEntry_370, fastEntry_371, fastEntry_393, fastEntry_433, fastEntry_439, fastEntry_461, fastEntry_462, fastEntry_468, fastEntry_469, fastEntry_488, fastEntry_519, fastEntry_544, fastEntry_563, fastEntry_574, fastEntry_583, fastEntry_588, fastEntry_595, fastEntry_600, fastEntry_612, fastEntry_614, fastEntry_624]

set_option maxRecDepth 2000000

theorem fastTangleRegistry586_strata :
    fastTangleRegistry586.D.length = 227 ∧
    fastTangleRegistry586.C.length = 0 ∧
    fastTangleRegistry586.CF.length = 309 ∧
    fastTangleRegistry586.CM.length = 50 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fastTangleRegistry586_total :
    fastTangleRegistry586.D.length + fastTangleRegistry586.C.length +
    fastTangleRegistry586.CF.length + fastTangleRegistry586.CM.length = 586 := rfl

theorem fastTangleRegistry585_total :
    fastTangleRegistry585.D.length + fastTangleRegistry585.C.length +
    fastTangleRegistry585.CF.length + fastTangleRegistry585.CM.length = 585 := rfl

theorem four_color_of_unavoidable_fast586 {n : Nat}
    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry586)
    (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle fastTangleRegistry586 hU M

theorem four_color_of_unavoidable_fast586_planeMap {n : Nat}
    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry586)
    (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle_planeMap fastTangleRegistry586 hU M

theorem four_color_of_unavoidable_fast585 {n : Nat}
    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry585)
    (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle fastTangleRegistry585 hU M

theorem four_color_of_unavoidable_fast585_planeMap {n : Nat}
    (hU : TangleEngine.UnavoidableTangle fastTangleRegistry585)
    (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle_planeMap fastTangleRegistry585 hU M

end FastTangleRegistry586

export FastTangleRegistry586 (
  fastTangleRegistry586
  fastTangleRegistry585
  fastTangleRegistry586_strata
  fastTangleRegistry586_total
  fastTangleRegistry585_total
  four_color_of_unavoidable_fast586
  four_color_of_unavoidable_fast586_planeMap
  four_color_of_unavoidable_fast585
  four_color_of_unavoidable_fast585_planeMap
)

#print axioms K3SynthDict74.dict74Exec_valid_from_seedK3
#print axioms FastTangleRegistry586.dict74Exec_toTE_valid
#print axioms FastTangleRegistry586.fastTangleRegistry586_total
#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast586
#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast586_planeMap
#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast585
#print axioms FastTangleRegistry586.four_color_of_unavoidable_fast585_planeMap
