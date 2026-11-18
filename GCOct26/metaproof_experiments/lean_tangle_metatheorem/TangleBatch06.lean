import TangleTables74

/-! # TangleBatch06: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_7 : DCheck18.Conf :=
  { name := "0.79077722", r := 8, m := 6,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[0, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 1, 4]] }
def bword_7 : BowtieWordSpec :=
  { rIdx1 := 0, tau1 := false, rIdx2 := 3, tau2 := false,
    rRingMap1 := #[2, 3, 4], rIntMap1 := #[0, 0, 3],
    rRingMap2 := #[2, 1, 0, 7, 6, 5, 4], rIntMap2 := #[0, 0, 3, 2, 0, 4, 1, 5],
    pinchGlobal := 3, owner := #[(1, 4), (1, 6), (1, 3), (0, 2), (1, 5), (1, 7)] }
theorem emb_7 : checkBowtieEmbed dict74 bword_7 cf_7 = true := by native_decide
theorem red_7 : bowtieDReducible dict74 bword_7 cf_7.r = true := by native_decide
def entry_7 : TangleDEntry :=
  mkBowtieDEntry 7 dict74 bword_7 cf_7 dict74_valid emb_7 red_7
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_15 : DCheck18.Conf :=
  { name := "3.1551602", r := 11, m := 8,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[0, 10], #[1, 2, 3], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_15 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(5, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[0, 10], #[0]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6]], mIntMaps := #[#[1, 2, 4, 3, 0], #[4, 3, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (4, 3), (4, 6)], owner := #[(1, 4), (0, 0), (0, 1), (1, 3), (1, 2), (0, 2), (2, 2), (3, 2)] } }
theorem emb_15 : checkWordEmbed dict74 word_15 cf_15 = true := by native_decide
theorem red_15 : tangleDReducible dict74 word_15 cf_15.r = true := by native_decide
def entry_15 : TangleDEntry :=
  mkLinearDEntry 15 dict74 word_15 cf_15 dict74_valid emb_15 red_15
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_22 : DCheck18.Conf :=
  { name := "8.1551606", r := 13, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[4, 5, 6], #[6, 7, 8], #[0, 12], #[2, 3, 4], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_22 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(5, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[0, 12], #[0]], mBotMaps := #[#[8, 7, 6], #[10, 9, 8]], mIntMaps := #[#[1, 2, 4, 3, 0], #[4, 3, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (4, 3), (4, 6)], owner := #[(1, 4), (0, 0), (0, 1), (1, 3), (1, 2), (0, 2), (2, 2), (3, 2)] } }
theorem emb_22 : checkWordEmbed dict74 word_22 cf_22 = true := by native_decide
def ms_22 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)], []], mEqB := #[[(2, 1)], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_22 : checkMarkedWordEmbed dict74 word_22 ms_22 [(0, 1), (6, 2), (2, 1), (4, 2)] [] cf_22 = true := by native_decide
theorem red_22 : tangleCReducible dict74 word_22 ms_22 cf_22.r = true := by native_decide
def entry_22 : TangleCEntryM :=
  mkLinearCEntryM 22 dict74 word_22 ms_22 cf_22 [(0, 1), (6, 2), (2, 1), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 1, 8, 1, 9, 2, 10, 2, 11, 12, 13, 14, 15, 16]
    dict74_valid emb_22 memb_22 red_22 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_27 : DCheck18.Conf :=
  { name := "122.1306802", r := 10, m := 7,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_27 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 8, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5], rIntMap := #[5, 4, 0, 1, 2, 3],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (0, 1), (0, 0), (0, 2)] } }
theorem emb_27 : checkWordEmbed dict74 word_27 cf_27 = true := by native_decide
theorem red_27 : tangleDReducible dict74 word_27 cf_27.r = true := by native_decide
def entry_27 : TangleDEntry :=
  mkLinearDEntry 27 dict74 word_27 cf_27 dict74_valid emb_27 red_27
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_47 : DCheck18.Conf :=
  { name := "0.82101962", r := 10, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 9], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 1, 4, 6], #[4, 5]] }
def word_47 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 2, rTau := true,
    emb := { lRingMap := #[0, 9, 8, 7, 6, 5], lIntMap := #[4, 5, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 4, 3, 2, 1, 0], rIntMap := #[5, 4, 0, 3, 1, 2],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 4), (1, 5), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_47 : checkWordEmbed dict74 word_47 cf_47 = true := by native_decide
theorem red_47 : tangleDReducible dict74 word_47 cf_47.r = true := by native_decide
def entry_47 : TangleDEntry :=
  mkLinearDEntry 47 dict74 word_47 cf_47 dict74_valid emb_47 red_47
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_49 : DCheck18.Conf :=
  { name := "2.490086", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[0, 9, 10], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_49 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[4]], mBotMaps := #[#[0], #[7, 8, 9, 10, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 0), (3, 0), (3, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (2, 3), (3, 2)] } }
theorem emb_49 : checkWordEmbed dict74 word_49 cf_49 = true := by native_decide
theorem red_49 : tangleDReducible dict74 word_49 cf_49.r = true := by native_decide
def entry_49 : TangleDEntry :=
  mkLinearDEntry 49 dict74 word_49 cf_49 dict74_valid emb_49 red_49
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_63 : DCheck18.Conf :=
  { name := "126.687602", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_63 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true)], rIdx := 5, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[0]], mIntMaps := #[#[5, 6, 4]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1],
             polePairs := #[(6, 5), (4, 5)], owner := #[(2, 2), (2, 5), (2, 4), (2, 3), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_63 : checkWordEmbed dict74 word_63 cf_63 = true := by native_decide
def ms_63 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_63 : checkMarkedWordEmbed dict74 word_63 ms_63 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_63 = true := by native_decide
theorem red_63 : tangleCReducible dict74 word_63 ms_63 cf_63.r = true := by native_decide
def entry_63 : TangleCEntryM :=
  mkLinearCEntryM 63 dict74 word_63 ms_63 cf_63 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 2, 9, 2, 10, 0, 11, 12, 13, 14, 15]
    dict74_valid emb_63 memb_63 red_63 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_69 : DCheck18.Conf :=
  { name := "184.460806", r := 11, m := 9,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[0, 10], #[1, 2], #[2, 3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_69 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 3, rTau := true,
    emb := { lRingMap := #[0, 10, 9, 8, 7, 6], lIntMap := #[4, 5, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (0, 0), (0, 1), (1, 6), (1, 7), (0, 2)] } }
theorem emb_69 : checkWordEmbed dict74 word_69 cf_69 = true := by native_decide
theorem red_69 : tangleDReducible dict74 word_69 cf_69.r = true := by native_decide
def entry_69 : TangleDEntry :=
  mkLinearDEntry 69 dict74 word_69 cf_69 dict74_valid emb_69 red_69
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_80 : DCheck18.Conf :=
  { name := "2.3701166", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_80 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[6], #[7, 8]], mBotMaps := #[#[0], #[0], #[10, 11, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[8, 9, 10], rIntMap := #[6, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (6, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_80 : checkWordEmbed dict74 word_80 cf_80 = true := by native_decide
theorem red_80 : tangleDReducible dict74 word_80 cf_80.r = true := by native_decide
def entry_80 : TangleDEntry :=
  mkLinearDEntry 80 dict74 word_80 cf_80 dict74_valid emb_80 red_80
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_106 : DCheck18.Conf :=
  { name := "186.1329060", r := 13, m := 10,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 11, 12], #[1, 2, 3], #[7, 8, 9], #[10, 11], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8, 9], #[0, 4, 8], #[1, 2], #[3, 4, 9], #[4, 5, 9], #[4, 7, 8]] }
def word_106 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 16, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 6, 7, 8, 9, 10, 11, 12, 0], rIntMap := #[1, 2, 0, 5, 4, 3, 8, 9, 7],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 5), (1, 4), (1, 3), (0, 2), (1, 8), (1, 6), (1, 7)] } }
theorem emb_106 : checkWordEmbed dict74 word_106 cf_106 = true := by native_decide
theorem red_106 : tangleDReducible dict74 word_106 cf_106.r = true := by native_decide
def entry_106 : TangleDEntry :=
  mkLinearDEntry 106 dict74 word_106 cf_106 dict74_valid emb_106 red_106
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_108 : DCheck18.Conf :=
  { name := "3.351237966", r := 12, m := 9,
    ringAdj := #[#[], #[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7, 8], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 8], #[1, 2, 8], #[1, 6, 7]] }
theorem red_108 : wheelDReducible cf_108 = true := by native_decide
def entry_108 : TangleDEntry :=
  mkWheelDEntry 108 cf_108 red_108 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_122 : DCheck18.Conf :=
  { name := "123.7576", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5], #[0, 4], #[2, 3]] }
def word_122 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (4, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 0, 10, 9, 8, 7], lIntMap := #[4, 0, 5],
             mTopMaps := #[#[7, 6, 5], #[5]], mBotMaps := #[#[0], #[3, 2, 1]], mIntMaps := #[#[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 0), (3, 0), (3, 2)], owner := #[(0, 1), (2, 3), (2, 2), (1, 2), (0, 0), (0, 2), (3, 2)] } }
theorem emb_122 : checkWordEmbed dict74 word_122 cf_122 = true := by native_decide
def ms_122 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_122 : checkMarkedWordEmbed dict74 word_122 ms_122 [] [(0, 3)] cf_122 = true := by native_decide
theorem red_122 : tangleCReducible dict74 word_122 ms_122 cf_122.r = true := by native_decide
def entry_122 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 122 dict74 word_122 ms_122 cf_122 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_122 memb_122 red_122 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_141 : DCheck18.Conf :=
  { name := "126.7580", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[9, 10], #[0, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_141 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 0, 1], lIntMap := #[0, 4, 5],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5, 6, 7, 8, 9], #[3, 4, 5]], mIntMaps := #[#[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (1, 3)] } }
theorem emb_141 : checkWordEmbed dict74 word_141 cf_141 = true := by native_decide
def ms_141 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_141 : checkMarkedWordEmbed dict74 word_141 ms_141 [] [(0, 3)] cf_141 = true := by native_decide
theorem red_141 : tangleCReducible dict74 word_141 ms_141 cf_141.r = true := by native_decide
def entry_141 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 141 dict74 word_141 ms_141 cf_141 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_141 memb_141 red_141 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_154 : DCheck18.Conf :=
  { name := "196.21786", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7, 8], #[8], #[0, 10, 11], #[2, 3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_154 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1], #[0], #[0], #[1, 2]], mBotMaps := #[#[8], #[6, 7, 8], #[4, 5, 6], #[4]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (5, 2), (0, 2)] } }
theorem emb_154 : checkWordEmbed dict74 word_154 cf_154 = true := by native_decide
theorem red_154 : tangleDReducible dict74 word_154 cf_154.r = true := by native_decide
def entry_154 : TangleDEntry :=
  mkLinearDEntry 154 dict74 word_154 cf_154 dict74_valid emb_154 red_154
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_171 : DCheck18.Conf :=
  { name := "182.3711780", r := 13, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[7], #[0, 11, 12], #[1, 2, 3], #[5, 6, 7], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[1, 2], #[3, 4], #[4, 5, 9], #[5, 8]] }
def word_171 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(18, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4], lIntMap := #[3, 4, 7],
             mTopMaps := #[#[4, 3, 2, 1, 0, 12, 11], #[0]], mBotMaps := #[#[7], #[9, 8, 7]], mIntMaps := #[#[4, 3, 5, 0, 1, 2, 6], #[5, 4, 8]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 8, 9],
             polePairs := #[(3, 4), (5, 4), (5, 8)], owner := #[(1, 3), (1, 4), (1, 5), (0, 0), (0, 1), (1, 2), (1, 6), (0, 2), (2, 2), (3, 2)] } }
theorem emb_171 : checkWordEmbed dict74 word_171 cf_171 = true := by native_decide
def ms_171 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_171 : checkMarkedWordEmbed dict74 word_171 ms_171 [] [(4, 8)] cf_171 = true := by native_decide
theorem red_171 : tangleCReducible dict74 word_171 ms_171 cf_171.r = true := by native_decide
def entry_171 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 171 dict74 word_171 ms_171 cf_171 [] [(4, 8)] [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_171 memb_171 red_171 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_190 : DCheck18.Conf :=
  { name := "126.504366", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_190 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[0], #[12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_190 : checkWordEmbed dict74 word_190 cf_190 = true := by native_decide
theorem red_190 : tangleDReducible dict74 word_190 cf_190.r = true := by native_decide
def entry_190 : TangleDEntry :=
  mkLinearDEntry 190 dict74 word_190 cf_190 dict74_valid emb_190 red_190
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_205 : DCheck18.Conf :=
  { name := "140.25862", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8], #[0, 12], #[5, 6, 7], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_205 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[7, 5, 8],
             mTopMaps := #[#[8, 7], #[7], #[7], #[7]], mBotMaps := #[#[0], #[1, 0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 6],
             polePairs := #[(7, 5), (4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(2, 2), (4, 3), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (0, 2)] } }
theorem emb_205 : checkWordEmbed dict74 word_205 cf_205 = true := by native_decide
def ms_205 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_205 : checkMarkedWordEmbed dict74 word_205 ms_205 [] [(0, 3)] cf_205 = true := by native_decide
theorem red_205 : tangleCReducible dict74 word_205 ms_205 cf_205.r = true := by native_decide
def entry_205 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 205 dict74 word_205 ms_205 cf_205 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_205 memb_205 red_205 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_218 : DCheck18.Conf :=
  { name := "126.1368366", r := 14, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_218 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[0], #[12, 13, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_218 : checkWordEmbed dict74 word_218 cf_218 = true := by native_decide
def ms_218 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_218 : checkMarkedWordEmbed dict74 word_218 ms_218 [] [(0, 6)] cf_218 = true := by native_decide
theorem red_218 : tangleCReducible dict74 word_218 ms_218 cf_218.r = true := by native_decide
def entry_218 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 218 dict74 word_218 ms_218 cf_218 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_218 memb_218 red_218 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_233 : DCheck18.Conf :=
  { name := "546.389", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[6, 7], #[7, 8], #[0, 12, 13], #[5, 6], #[10, 11, 12], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 7], #[0, 1, 3, 5], #[0, 2, 4, 6, 8], #[0, 3, 6], #[1, 2, 7], #[3, 4, 8], #[1, 5], #[3, 6]] }
def word_233 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 5, 7],
             mTopMaps := #[#[2], #[2, 1, 0], #[0], #[0, 13, 12], #[12, 11, 10]], mBotMaps := #[#[7, 6], #[6], #[8, 7], #[7], #[7]], mIntMaps := #[#[1, 5, 2], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[3, 4, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[6, 3, 8],
             polePairs := #[(1, 5), (1, 2), (0, 2), (0, 3), (4, 3), (6, 3)], owner := #[(2, 2), (0, 0), (1, 2), (3, 2), (4, 2), (0, 1), (5, 2), (0, 2), (6, 2)] } }
theorem emb_233 : checkWordEmbed dict74 word_233 cf_233 = true := by native_decide
def ms_233 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_233 : checkMarkedWordEmbed dict74 word_233 ms_233 [] [(0, 4)] cf_233 = true := by native_decide
theorem red_233 : tangleCReducible dict74 word_233 ms_233 cf_233.r = true := by native_decide
def entry_233 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 233 dict74 word_233 ms_233 cf_233 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_233 memb_233 red_233 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_242 : DCheck18.Conf :=
  { name := "122.8182", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[8, 9, 10], #[0, 10, 11], #[7, 8], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 7], #[0, 3, 5, 6], #[0, 4], #[3, 4, 7], #[3, 6]] }
def word_242 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (3, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 11, 10, 9, 8], #[8, 7]], mBotMaps := #[#[5, 4], #[4], #[4]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5], #[3, 4, 6]],
             rRingMap := #[7, 6, 5], rIntMap := #[6, 3, 7],
             polePairs := #[(0, 2), (0, 3), (4, 3), (6, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)] } }
theorem emb_242 : checkWordEmbed dict74 word_242 cf_242 = true := by native_decide
theorem red_242 : tangleDReducible dict74 word_242 cf_242.r = true := by native_decide
def entry_242 : TangleDEntry :=
  mkLinearDEntry 242 dict74 word_242 cf_242 dict74_valid emb_242 red_242
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_255 : DCheck18.Conf :=
  { name := "126.490802", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_255 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[5, 6, 7], #[5]], mBotMaps := #[#[0], #[0], #[9, 10, 11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5, 6]],
             rRingMap := #[7, 8, 9], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (4, 2)] } }
theorem emb_255 : checkWordEmbed dict74 word_255 cf_255 = true := by native_decide
def ms_255 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_255 : checkMarkedWordEmbed dict74 word_255 ms_255 [] [(0, 3)] cf_255 = true := by native_decide
theorem red_255 : tangleCReducible dict74 word_255 ms_255 cf_255.r = true := by native_decide
def entry_255 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 255 dict74 word_255 ms_255 cf_255 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_255 memb_255 red_255 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_271 : DCheck18.Conf :=
  { name := "196.12422", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0], #[2, 3, 4], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_271 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[7, 5, 8],
             mTopMaps := #[#[9, 8, 7], #[7], #[7, 6], #[6, 5, 4], #[4]], mBotMaps := #[#[0], #[1, 0], #[0], #[0], #[2, 1]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 6],
             polePairs := #[(7, 5), (4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (6, 2), (0, 0), (0, 2)] } }
theorem emb_271 : checkWordEmbed dict74 word_271 cf_271 = true := by native_decide
theorem red_271 : tangleDReducible dict74 word_271 cf_271.r = true := by native_decide
def entry_271 : TangleDEntry :=
  mkLinearDEntry 271 dict74 word_271 cf_271 dict74_valid emb_271 red_271
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_283 : DCheck18.Conf :=
  { name := "122.70022", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[0, 13], #[7, 8, 9], #[9, 10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_283 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 13], #[0], #[0]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[5], #[9, 8, 7], #[11, 10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6], #[5, 6, 7]],
             rRingMap := #[13, 12, 11], rIntMap := #[5, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6), (5, 7)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_283 : checkWordEmbed dict74 word_283 cf_283 = true := by native_decide
def ms_283 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_283 : checkMarkedWordEmbed dict74 word_283 ms_283 [] [(4, 6)] cf_283 = true := by native_decide
theorem red_283 : tangleCReducible dict74 word_283 ms_283 cf_283.r = true := by native_decide
def entry_283 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 283 dict74 word_283 ms_283 cf_283 [] [(4, 6)] [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_283 memb_283 red_283 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_296 : DCheck18.Conf :=
  { name := "257.207", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[7, 8], #[8, 9, 10], #[0], #[3, 4, 5], #[10, 11, 12], #[0, 12, 13], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 8], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[2, 5]] }
def word_296 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[10, 9, 8], #[8], #[8, 7], #[7], #[7]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[3, 2], #[5, 4, 3]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[2, 1, 5]],
             rRingMap := #[7, 6, 5], rIntMap := #[2, 5, 8],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0), (2, 1), (2, 5)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (0, 2), (6, 2)] } }
theorem emb_296 : checkWordEmbed dict74 word_296 cf_296 = true := by native_decide
def ms_296 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(2, 2)], [(0, 0)], [(0, 1)], [], []], mEqB := #[[], [], [], [(1, 2)], []], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_296 : checkMarkedWordEmbed dict74 word_296 ms_296 [(2, 1), (8, 3)] [(0, 3), (1, 2)] cf_296 = true := by native_decide
theorem red_296 : tangleCReducible dict74 word_296 ms_296 cf_296.r = true := by native_decide
def entry_296 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 296 dict74 word_296 ms_296 cf_296 [(2, 1), (8, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18]
      dict74_valid emb_296 memb_296 red_296 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_311 : DCheck18.Conf :=
  { name := "1743.1031", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[], #[8], #[0, 12, 13], #[6, 7], #[7, 8], #[8, 9, 10], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 9], #[0, 1, 3, 5, 6], #[0, 2, 4, 6, 7], #[0, 3, 7, 8], #[1, 2, 6, 9], #[2, 3, 5], #[3, 4, 8], #[4, 7], #[1, 5]] }
def word_311 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(20, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[1, 5, 9],
             mTopMaps := #[#[2, 1, 0], #[0, 13, 12], #[0]], mBotMaps := #[#[8, 7], #[8], #[10, 9, 8]], mIntMaps := #[#[5, 1, 3, 0, 2, 6], #[3, 0, 4], #[4, 3, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 7, 8],
             polePairs := #[(1, 5), (0, 3), (4, 3), (4, 7)], owner := #[(1, 3), (0, 0), (1, 4), (1, 2), (2, 2), (0, 1), (1, 5), (3, 2), (4, 2), (0, 2)] } }
theorem emb_311 : checkWordEmbed dict74 word_311 cf_311 = true := by native_decide
def ms_311 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_311 : checkMarkedWordEmbed dict74 word_311 ms_311 [] [(3, 7)] cf_311 = true := by native_decide
theorem red_311 : tangleCReducible dict74 word_311 ms_311 cf_311.r = true := by native_decide
def entry_311 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 311 dict74 word_311 ms_311 cf_311 [] [(3, 7)] [0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_311 memb_311 red_311 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_331 : DCheck18.Conf :=
  { name := "7326.442802", r := 11, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_331 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 10, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (0, 2)] } }
theorem emb_331 : checkWordEmbed dict74 word_331 cf_331 = true := by native_decide
def ms_331 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 3)] }
theorem memb_331 : checkMarkedWordEmbed dict74 word_331 ms_331 [] [(0, 1)] cf_331 = true := by native_decide
theorem red_331 : tangleCReducible dict74 word_331 ms_331 cf_331.r = true := by native_decide
def entry_331 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 331 dict74 word_331 ms_331 cf_331 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_331 memb_331 red_331 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_346 : DCheck18.Conf :=
  { name := "7562.460920", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_346 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 21, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7, 8], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 4), (1, 5), (1, 6), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_346 : checkWordEmbed dict74 word_346 cf_346 = true := by native_decide
def ms_346 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 2), (6, 2), (2, 5), (4, 5)], rEqI := [] }
theorem memb_346 : checkMarkedWordEmbed dict74 word_346 ms_346 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_346 = true := by native_decide
theorem red_346 : tangleCReducible dict74 word_346 ms_346 cf_346.r = true := by native_decide
def entry_346 : TangleCEntryM :=
  mkLinearCEntryM 346 dict74 word_346 ms_346 cf_346 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 2, 9, 2, 10, 0, 11, 12, 13, 14, 15]
    dict74_valid emb_346 memb_346 red_346 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_349 : DCheck18.Conf :=
  { name := "7322.1310580", r := 11, m := 9,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6], #[], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_349 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(0, true), (38, true)], rIdx := 2, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[3, 4, 5], #[5, 6]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[6, 7, 8, 9, 10, 0], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_349 : checkWordEmbed dict74 word_349 cf_349 = true := by native_decide
theorem red_349 : tangleDReducible dict74 word_349 cf_349.r = true := by native_decide
def entry_349 : TangleDEntry :=
  mkLinearDEntry 349 dict74 word_349 cf_349 dict74_valid emb_349 red_349
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_363 : DCheck18.Conf :=
  { name := "7328.368", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[8], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_363 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (4, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 6], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (2, 3), (4, 2)] } }
theorem emb_363 : checkWordEmbed dict74 word_363 cf_363 = true := by native_decide
theorem red_363 : tangleDReducible dict74 word_363 cf_363.r = true := by native_decide
def entry_363 : TangleDEntry :=
  mkLinearDEntry 363 dict74 word_363 cf_363 dict74_valid emb_363 red_363
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_381 : DCheck18.Conf :=
  { name := "7686.368", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8], #[8, 9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_381 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[3, 2, 6],
             mTopMaps := #[#[7], #[8, 9], #[8]], mBotMaps := #[#[0, 1, 2, 3, 4], #[0], #[11, 12, 0]], mIntMaps := #[#[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 10, 11], rIntMap := #[4, 5, 7],
             polePairs := #[(3, 2), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2)] } }
theorem emb_381 : checkWordEmbed dict74 word_381 cf_381 = true := by native_decide
def ms_381 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_381 : checkMarkedWordEmbed dict74 word_381 ms_381 [] [(3, 4)] cf_381 = true := by native_decide
theorem red_381 : tangleCReducible dict74 word_381 ms_381 cf_381.r = true := by native_decide
def entry_381 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 381 dict74 word_381 ms_381 cf_381 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_381 memb_381 red_381 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_389 : DCheck18.Conf :=
  { name := "10920.1310591", r := 12, m := 11,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[], #[], #[0, 10, 11], #[1, 2, 3], #[6, 7, 8], #[8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 7], #[0, 4, 8], #[0, 3, 5, 8, 9], #[0, 4, 6, 9, 10], #[0, 5, 10], #[1, 2], #[3, 4, 9], #[4, 5, 8, 10], #[5, 6, 9]] }
def word_389 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 17, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 10, 11, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 6, 8, 9, 10],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (1, 6), (0, 2), (1, 7), (1, 8), (1, 9)] } }
theorem emb_389 : checkWordEmbed dict74 word_389 cf_389 = true := by native_decide
theorem red_389 : tangleDReducible dict74 word_389 cf_389.r = true := by native_decide
def entry_389 : TangleDEntry :=
  mkLinearDEntry 389 dict74 word_389 cf_389 dict74_valid emb_389 red_389
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_398 : DCheck18.Conf :=
  { name := "28926.431", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[8, 9], #[0, 13], #[4, 5, 6], #[9, 10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_398 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[2, 1, 0], #[0], #[0], #[0, 13], #[0]], mBotMaps := #[#[6], #[8, 7, 6], #[9, 8], #[8], #[11, 10, 9]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[13, 12, 11], rIntMap := #[5, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3), (0, 4), (5, 4), (5, 7)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_398 : checkWordEmbed dict74 word_398 cf_398 = true := by native_decide
def ms_398 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_398 : checkMarkedWordEmbed dict74 word_398 ms_398 [] [(3, 4)] cf_398 = true := by native_decide
theorem red_398 : tangleCReducible dict74 word_398 ms_398 cf_398.r = true := by native_decide
def entry_398 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 398 dict74 word_398 ms_398 cf_398 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_398 memb_398 red_398 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_413 : DCheck18.Conf :=
  { name := "7322.207", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_413 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6], #[6, 5], #[5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_413 : checkWordEmbed dict74 word_413 cf_413 = true := by native_decide
theorem red_413 : tangleDReducible dict74 word_413 cf_413.r = true := by native_decide
def entry_413 : TangleDEntry :=
  mkLinearDEntry 413 dict74 word_413 cf_413 dict74_valid emb_413 red_413
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_428 : DCheck18.Conf :=
  { name := "7396.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8], #[0, 10, 11], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_428 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, false), (2, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10]], mBotMaps := #[#[8, 7, 6, 5, 4], #[8], #[8]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_428 : checkWordEmbed dict74 word_428 cf_428 = true := by native_decide
theorem red_428 : tangleDReducible dict74 word_428 cf_428.r = true := by native_decide
def entry_428 : TangleDEntry :=
  mkLinearDEntry 428 dict74 word_428 cf_428 dict74_valid emb_428 red_428
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_443 : DCheck18.Conf :=
  { name := "7322.389", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 11, 12], #[9, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_443 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[11, 10, 9]], mBotMaps := #[#[6, 5], #[7, 6], #[6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_443 : checkWordEmbed dict74 word_443 cf_443 = true := by native_decide
def ms_443 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_443 : checkMarkedWordEmbed dict74 word_443 ms_443 [] [(0, 5)] cf_443 = true := by native_decide
theorem red_443 : tangleCReducible dict74 word_443 ms_443 cf_443.r = true := by native_decide
def entry_443 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 443 dict74 word_443 ms_443 cf_443 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_443 memb_443 red_443 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_458 : DCheck18.Conf :=
  { name := "7562.22802", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_458 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[7, 8, 9], #[7]], mBotMaps := #[#[0], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_458 : checkWordEmbed dict74 word_458 cf_458 = true := by native_decide
def ms_458 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_458 : checkMarkedWordEmbed dict74 word_458 ms_458 [] [(0, 3)] cf_458 = true := by native_decide
theorem red_458 : tangleCReducible dict74 word_458 ms_458 cf_458.r = true := by native_decide
def entry_458 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 458 dict74 word_458 ms_458 cf_458 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_458 memb_458 red_458 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_461 : DCheck18.Conf :=
  { name := "7580.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[0, 10, 11], #[8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_461 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[8, 7, 6]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_461 : checkWordEmbed dict74 word_461 cf_461 = true := by native_decide
def ms_461 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[(0, 2), (2, 2)]], mEqI := #[[(0, 2)]],
    rEqR := [(4, 0)], rEqI := [(0, 1)] }
theorem memb_461 : checkMarkedWordEmbed dict74 word_461 ms_461 [(6, 3), (8, 3)] [(0, 3)] cf_461 = true := by native_decide
theorem red_461 : tangleCReducible dict74 word_461 ms_461 cf_461.r = true := by native_decide
def entry_461 : TangleCEntryM :=
  mkLinearCEntryM 461 dict74 word_461 ms_461 cf_461 [(6, 3), (8, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16]
    dict74_valid emb_461 memb_461 red_461 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_474 : DCheck18.Conf :=
  { name := "7457.128", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[8, 9], #[9, 10], #[0, 12], #[4, 5, 6], #[10, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 8], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_474 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, true), (1, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5, 4], lIntMap := #[6, 3, 8],
             mTopMaps := #[#[4], #[4, 3, 2, 1, 0], #[0], #[0, 12]], mBotMaps := #[#[8], #[8], #[10, 9], #[9]], mIntMaps := #[#[3, 6, 2], #[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 4, 7],
             polePairs := #[(6, 3), (2, 3), (0, 3), (0, 4), (5, 4)], owner := #[(2, 2), (2, 3), (1, 2), (0, 1), (3, 2), (4, 2), (0, 0), (5, 2), (0, 2)] } }
theorem emb_474 : checkWordEmbed dict74 word_474 cf_474 = true := by native_decide
def ms_474 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(1, 2)], [(0, 0)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_474 : checkMarkedWordEmbed dict74 word_474 ms_474 [(9, 4)] [(0, 4), (2, 3)] cf_474 = true := by native_decide
theorem red_474 : tangleCReducible dict74 word_474 ms_474 cf_474.r = true := by native_decide
def entry_474 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 474 dict74 word_474 ms_474 cf_474 [(9, 4)] [(0, 4), (2, 3)] [0, 1, 2, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 17, 18]
      dict74_valid emb_474 memb_474 red_474 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_499 : DCheck18.Conf :=
  { name := "7457.7566", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3], #[7, 8], #[8, 9, 10], #[10, 11, 12], #[0, 12, 13], #[3, 4, 5], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 5], #[0, 4, 6], #[0, 5], #[2, 3, 8], #[3, 7]] }
def word_499 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, true), (4, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 0, 13, 12, 11, 10], lIntMap := #[5, 0, 6],
             mTopMaps := #[#[10, 9, 8], #[8, 7], #[7], #[7]], mBotMaps := #[#[0], #[0], #[3, 2, 1], #[5, 4, 3]], mIntMaps := #[#[0, 5, 4], #[0, 4, 3], #[3, 0, 2, 1], #[3, 2, 7]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 7, 8],
             polePairs := #[(5, 0), (4, 0), (3, 0), (3, 2), (3, 7)], owner := #[(0, 1), (3, 3), (3, 2), (2, 2), (1, 2), (0, 0), (0, 2), (4, 2), (5, 2)] } }
theorem emb_499 : checkWordEmbed dict74 word_499 cf_499 = true := by native_decide
def ms_499 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_499 : checkMarkedWordEmbed dict74 word_499 ms_499 [] [(0, 4), (2, 3)] cf_499 = true := by native_decide
theorem red_499 : tangleCReducible dict74 word_499 ms_499 cf_499.r = true := by native_decide
def entry_499 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 499 dict74 word_499 ms_499 cf_499 [] [(0, 4), (2, 3)] [0, 1, 2, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_499 memb_499 red_499 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_519 : DCheck18.Conf :=
  { name := "7322.1040", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_519 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[6], #[9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_519 : checkWordEmbed dict74 word_519 cf_519 = true := by native_decide
def ms_519 : MarkedSlotArgs :=
  { lEqR := [(3, 0), (5, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 0)], [(0, 1)], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_519 : checkMarkedWordEmbed dict74 word_519 ms_519 [(0, 0), (2, 0)] [(0, 4)] cf_519 = true := by native_decide
theorem red_519 : tangleCReducible dict74 word_519 ms_519 cf_519.r = true := by native_decide
def entry_519 : TangleCEntryM :=
  mkLinearCEntryM 519 dict74 word_519 ms_519 cf_519 [(0, 0), (2, 0)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 0, 7, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    dict74_valid emb_519 memb_519 red_519 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_531 : DCheck18.Conf :=
  { name := "196.10322", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 13], #[2, 3, 4], #[11, 12, 13], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 7], #[1, 2], #[4, 5, 8], #[4, 7]] }
def word_531 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6, 7], #[7, 8, 9], #[7], #[7]], mBotMaps := #[#[0, 1], #[0], #[0], #[13, 0], #[11, 12, 13]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 7]],
             rRingMap := #[9, 10, 11], rIntMap := #[4, 7, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5), (4, 7)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_531 : checkWordEmbed dict74 word_531 cf_531 = true := by native_decide
def ms_531 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(1, 2)], [], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_531 : checkMarkedWordEmbed dict74 word_531 ms_531 [] [(0, 1)] cf_531 = true := by native_decide
theorem red_531 : tangleCReducible dict74 word_531 ms_531 cf_531.r = true := by native_decide
def entry_531 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 531 dict74 word_531 ms_531 cf_531 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_531 memb_531 red_531 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_539 : DCheck18.Conf :=
  { name := "7580.8163", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[], #[9, 10, 11], #[0, 11, 12], #[7, 8], #[8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6, 8], #[0, 5], #[3, 4, 8], #[4, 5, 7]] }
def word_539 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (9, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7], #[7, 8, 9, 10, 11]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 5, 4, 7, 8]],
             rRingMap := #[11, 12, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 3), (2, 2), (3, 2), (2, 4), (2, 5)] } }
theorem emb_539 : checkWordEmbed dict74 word_539 cf_539 = true := by native_decide
def ms_539 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(0, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_539 : checkMarkedWordEmbed dict74 word_539 ms_539 [] [(0, 4)] cf_539 = true := by native_decide
theorem red_539 : tangleCReducible dict74 word_539 ms_539 cf_539.r = true := by native_decide
def entry_539 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 539 dict74 word_539 ms_539 cf_539 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_539 memb_539 red_539 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_553 : DCheck18.Conf :=
  { name := "126.78560406", r := 14, m := 11,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[9, 10, 11], #[], #[0, 13], #[7, 8, 9], #[11, 12], #[12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 8], #[0, 4, 6, 8, 9], #[0, 5, 7, 9, 10], #[0, 1, 6, 10], #[4, 5], #[5, 6, 10], #[6, 7, 9]] }
def word_553 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 27, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10, 11], lIntMap := #[5, 4, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[11, 12, 13, 0, 1, 2, 3, 4, 5], rIntMap := #[5, 4, 0, 3, 9, 6, 7, 1, 2, 10],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 7), (1, 8), (1, 3), (0, 1), (0, 0), (1, 5), (1, 6), (0, 2), (1, 4), (1, 9)] } }
theorem emb_553 : checkWordEmbed dict74 word_553 cf_553 = true := by native_decide
def ms_553 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 7)] }
theorem memb_553 : checkMarkedWordEmbed dict74 word_553 ms_553 [] [(0, 1)] cf_553 = true := by native_decide
theorem red_553 : tangleCReducible dict74 word_553 ms_553 cf_553.r = true := by native_decide
def entry_553 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 553 dict74 word_553 ms_553 cf_553 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
      dict74_valid emb_553 memb_553 red_553 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_559 : DCheck18.Conf :=
  { name := "7365.363", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 10, 11], #[9], #[9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7, 8], #[4, 5, 6], #[3, 6]] }
def word_559 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(6, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5], lIntMap := #[3, 6, 8],
             mTopMaps := #[#[5], #[5, 4]], mBotMaps := #[#[2, 1, 0, 11, 10, 9], #[0]], mIntMaps := #[#[3, 6, 0, 4, 7, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 6), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (1, 3), (1, 5), (0, 1), (1, 4), (0, 2)] } }
theorem emb_559 : checkWordEmbed dict74 word_559 cf_559 = true := by native_decide
theorem red_559 : tangleDReducible dict74 word_559 cf_559.r = true := by native_decide
def entry_559 : TangleDEntry :=
  mkLinearDEntry 559 dict74 word_559 cf_559 dict74_valid emb_559 red_559
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_566 : DCheck18.Conf :=
  { name := "439322.122", r := 10, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_566 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[0, 9, 8], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_566 : checkWordEmbed dict74 word_566 cf_566 = true := by native_decide
theorem red_566 : tangleDReducible dict74 word_566 cf_566.r = true := by native_decide
def entry_566 : TangleDEntry :=
  mkLinearDEntry 566 dict74 word_566 cf_566 dict74_valid emb_566 red_566
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_568 : DCheck18.Conf :=
  { name := "439322.442802", r := 11, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4], #[0, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_568 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 13, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[6, 7, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 7, 0, 5, 4, 3, 2, 1],
             polePairs := #[(6, 7)], owner := #[(1, 2), (1, 7), (1, 6), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_568 : checkWordEmbed dict74 word_568 cf_568 = true := by native_decide
theorem red_568 : tangleDReducible dict74 word_568 cf_568.r = true := by native_decide
def entry_568 : TangleDEntry :=
  mkLinearDEntry 568 dict74 word_568 cf_568 dict74_valid emb_568 red_568
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_588 : DCheck18.Conf :=
  { name := "453963.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[10, 11], #[0, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_588 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[8, 9, 10], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[0, 5, 4, 7], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (1, 3)] } }
theorem emb_588 : checkWordEmbed dict74 word_588 cf_588 = true := by native_decide
def ms_588 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(0, 2), (2, 2)], [(2, 1)]], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_588 : checkMarkedWordEmbed dict74 word_588 ms_588 [(8, 3), (6, 3)] [(0, 3)] cf_588 = true := by native_decide
theorem red_588 : tangleCReducible dict74 word_588 ms_588 cf_588.r = true := by native_decide
def entry_588 : TangleCEntryM :=
  mkLinearCEntryM 588 dict74 word_588 ms_588 cf_588 [(8, 3), (6, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16, 17]
    dict74_valid emb_588 memb_588 red_588 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_590 : DCheck18.Conf :=
  { name := "439568.363", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[], #[0, 10, 11], #[8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_590 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[7, 6, 5], #[8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 11, 10, 9, 8], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_590 : checkWordEmbed dict74 word_590 cf_590 = true := by native_decide
theorem red_590 : tangleDReducible dict74 word_590 cf_590.r = true := by native_decide
def entry_590 : TangleDEntry :=
  mkLinearDEntry 590 dict74 word_590 cf_590 dict74_valid emb_590 red_590
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_611 : DCheck18.Conf :=
  { name := "705722.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[8, 9], #[9], #[0, 11, 12], #[3, 4, 5], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_611 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0], #[2, 3]], mBotMaps := #[#[9], #[8, 9], #[7, 8], #[5, 6, 7], #[5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 7],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (6, 2), (0, 2)] } }
theorem emb_611 : checkWordEmbed dict74 word_611 cf_611 = true := by native_decide
theorem red_611 : tangleDReducible dict74 word_611 cf_611.r = true := by native_decide
def entry_611 : TangleDEntry :=
  mkLinearDEntry 611 dict74 word_611 cf_611 dict74_valid emb_611 red_611
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch06_D_586 : List TangleDEntry := [entry_7, entry_15, entry_27, entry_47, entry_49, entry_69, entry_80, entry_106, entry_108, entry_154, entry_190, entry_242, entry_271, entry_349, entry_363, entry_389, entry_413, entry_428, entry_559, entry_566, entry_568, entry_590, entry_611]
def batch06_C_586 : List TangleCEntry := []
def batch06_CF_586 : List TangleCEntryF := [entry_122, entry_141, entry_171, entry_205, entry_218, entry_233, entry_255, entry_283, entry_296, entry_311, entry_331, entry_381, entry_398, entry_443, entry_458, entry_474, entry_499, entry_531, entry_539, entry_553]
def batch06_CM_586 : List TangleCEntryM := [entry_22, entry_63, entry_346, entry_461, entry_519, entry_588]

def batch06_D_585 : List TangleDEntry := [entry_7, entry_15, entry_27, entry_47, entry_49, entry_69, entry_80, entry_106, entry_108, entry_154, entry_190, entry_242, entry_271, entry_349, entry_363, entry_389, entry_413, entry_428, entry_559, entry_566, entry_568, entry_590, entry_611]
def batch06_C_585 : List TangleCEntry := []
def batch06_CF_585 : List TangleCEntryF := [entry_122, entry_141, entry_171, entry_205, entry_218, entry_233, entry_255, entry_283, entry_296, entry_311, entry_331, entry_381, entry_398, entry_443, entry_458, entry_474, entry_499, entry_531, entry_539, entry_553]
def batch06_CM_585 : List TangleCEntryM := [entry_22, entry_63, entry_346, entry_461, entry_519, entry_588]

end TangleCerts
