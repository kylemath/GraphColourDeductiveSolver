import TangleTables74

/-! # TangleBatch00: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_8 : DCheck18.Conf :=
  { name := "3.460806", r := 10, m := 7,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[0, 9], #[1, 2, 3], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_8 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(5, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5, 6, 7]], mBotMaps := #[#[9, 0]], mIntMaps := #[#[1, 2, 4, 3, 0]],
             rRingMap := #[7, 8, 9], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 1), (3, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 3), (1, 2), (0, 2), (2, 2)] } }
theorem emb_8 : checkWordEmbed dict74 word_8 cf_8 = true := by native_decide
theorem red_8 : tangleDReducible dict74 word_8 cf_8.r = true := by native_decide
def entry_8 : TangleDEntry :=
  mkLinearDEntry 8 dict74 word_8 cf_8 dict74_valid emb_8 red_8
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_26 : DCheck18.Conf :=
  { name := "122.363", r := 9, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[0, 7, 8], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_26 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 0], lIntMap := #[4, 3, 5],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[5], #[4, 5]], mIntMaps := #[#[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 3), (0, 3), (0, 2)], owner := #[(1, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_26 : checkWordEmbed dict74 word_26 cf_26 = true := by native_decide
theorem red_26 : tangleDReducible dict74 word_26 cf_26.r = true := by native_decide
def entry_26 : TangleDEntry :=
  mkLinearDEntry 26 dict74 word_26 cf_26 dict74_valid emb_26 red_26
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_33 : DCheck18.Conf :=
  { name := "126.128", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 9], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_33 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 9, 8, 7, 6], lIntMap := #[3, 4, 5],
             mTopMaps := #[#[6], #[6, 5, 4]], mBotMaps := #[#[2, 1, 0], #[0]], mIntMaps := #[#[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 4), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_33 : checkWordEmbed dict74 word_33 cf_33 = true := by native_decide
def ms_33 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_33 : checkMarkedWordEmbed dict74 word_33 ms_33 [] [(2, 3)] cf_33 = true := by native_decide
theorem red_33 : tangleCReducible dict74 word_33 ms_33 cf_33.r = true := by native_decide
def entry_33 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 33 dict74 word_33 ms_33 cf_33 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_33 memb_33 red_33 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_40 : DCheck18.Conf :=
  { name := "3.3682806", r := 11, m := 8,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6], #[0, 9, 10], #[1, 2, 3], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_40 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(5, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5, 6], #[6, 7]], mBotMaps := #[#[9, 10, 0], #[0]], mIntMaps := #[#[2, 1, 3, 4, 0], #[4, 3, 6]],
             rRingMap := #[7, 8, 9], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (3, 4), (6, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2), (3, 2)] } }
theorem emb_40 : checkWordEmbed dict74 word_40 cf_40 = true := by native_decide
theorem red_40 : tangleDReducible dict74 word_40 cf_40.r = true := by native_decide
def entry_40 : TangleDEntry :=
  mkLinearDEntry 40 dict74 word_40 cf_40 dict74_valid emb_40 red_40
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_55 : DCheck18.Conf :=
  { name := "126.428", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 10], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_55 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[0], #[0, 1, 2], #[0]], mBotMaps := #[#[6, 7], #[6], #[4, 5, 6]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 5), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_55 : checkWordEmbed dict74 word_55 cf_55 = true := by native_decide
def ms_55 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_55 : checkMarkedWordEmbed dict74 word_55 ms_55 [] [(0, 3)] cf_55 = true := by native_decide
theorem red_55 : tangleCReducible dict74 word_55 ms_55 cf_55.r = true := by native_decide
def entry_55 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 55 dict74 word_55 ms_55 cf_55 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_55 memb_55 red_55 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_72 : DCheck18.Conf :=
  { name := "2.1368366", r := 12, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_72 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[6]], mBotMaps := #[#[0], #[0], #[10, 11, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 5, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_72 : checkWordEmbed dict74 word_72 cf_72 = true := by native_decide
def ms_72 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_72 : checkMarkedWordEmbed dict74 word_72 ms_72 [] [(0, 5)] cf_72 = true := by native_decide
theorem red_72 : tangleCReducible dict74 word_72 ms_72 cf_72.r = true := by native_decide
def entry_72 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 72 dict74 word_72 ms_72 cf_72 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_72 memb_72 red_72 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_91 : DCheck18.Conf :=
  { name := "182.1339680", r := 12, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[], #[0, 10, 11], #[1, 2, 3], #[6, 7], #[8, 9, 10], #[7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8, 9], #[0, 4, 8], #[1, 2], #[3, 4, 9], #[4, 5, 9], #[4, 7, 8]] }
def word_91 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 16, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 10, 11, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 9, 8],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (0, 2), (1, 6), (1, 8), (1, 7)] } }
theorem emb_91 : checkWordEmbed dict74 word_91 cf_91 = true := by native_decide
theorem red_91 : tangleDReducible dict74 word_91 cf_91.r = true := by native_decide
def entry_91 : TangleDEntry :=
  mkLinearDEntry 91 dict74 word_91 cf_91 dict74_valid emb_91 red_91
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_95 : DCheck18.Conf :=
  { name := "2.3711966", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_95 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[6], #[7, 8, 9]], mBotMaps := #[#[0], #[0], #[11, 12, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[6, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (6, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_95 : checkWordEmbed dict74 word_95 cf_95 = true := by native_decide
def ms_95 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(1, 2)],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_95 : checkMarkedWordEmbed dict74 word_95 ms_95 [] [(0, 1)] cf_95 = true := by native_decide
theorem red_95 : tangleCReducible dict74 word_95 ms_95 cf_95.r = true := by native_decide
def entry_95 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 95 dict74 word_95 ms_95 cf_95 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_95 memb_95 red_95 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_109 : DCheck18.Conf :=
  { name := "126.36666", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0], #[8, 9, 10], #[0, 12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 8], #[5, 8], #[5, 6, 7]] }
def word_109 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[8, 5, 7],
             mTopMaps := #[#[10, 9, 8], #[8, 7], #[7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[0], #[1, 0], #[0], #[0]], mIntMaps := #[#[5, 8, 6], #[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(8, 5), (6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(3, 2), (6, 2), (5, 2), (4, 2), (2, 2), (0, 1), (1, 2), (0, 2), (0, 0)] } }
theorem emb_109 : checkWordEmbed dict74 word_109 cf_109 = true := by native_decide
theorem red_109 : tangleDReducible dict74 word_109 cf_109.r = true := by native_decide
def entry_109 : TangleDEntry :=
  mkLinearDEntry 109 dict74 word_109 cf_109 dict74_valid emb_109 red_109
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_115 : DCheck18.Conf :=
  { name := "128.136", r := 11, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[0, 9, 10], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3, 5], #[0, 2, 4, 5], #[0, 3], #[2, 3]] }
def word_115 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8, 9], lIntMap := #[3, 2, 5],
             mTopMaps := #[#[7]], mBotMaps := #[#[0, 1, 2, 3, 4]], mIntMaps := #[#[3, 2, 0, 1]],
             rRingMap := #[9, 10, 0], rIntMap := #[3, 0, 4],
             polePairs := #[(3, 2), (3, 0)], owner := #[(1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_115 : checkWordEmbed dict74 word_115 cf_115 = true := by native_decide
def ms_115 : MarkedSlotArgs :=
  { lEqR := [(5, 0)], lEqI := [],
    mEqT := #[[]], mEqB := #[[(0, 2), (2, 2)]], mEqI := #[[(0, 2)]],
    rEqR := [(0, 0), (2, 1)], rEqI := [(0, 1)] }
theorem memb_115 : checkMarkedWordEmbed dict74 word_115 ms_115 [(0, 0), (2, 0), (9, 3)] [(0, 3)] cf_115 = true := by native_decide
theorem red_115 : tangleCReducible dict74 word_115 ms_115 cf_115.r = true := by native_decide
def entry_115 : TangleCEntryM :=
  mkLinearCEntryM 115 dict74 word_115 ms_115 cf_115 [(0, 0), (2, 0), (9, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 0, 5, 0, 6, 7, 8, 9, 10, 11, 0, 12]
    dict74_valid emb_115 memb_115 red_115 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_132 : DCheck18.Conf :=
  { name := "182.1368180", r := 12, m := 9,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[7, 8], #[0, 10, 11], #[1, 2, 3], #[5, 6, 7], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4], #[4, 5]] }
def word_132 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(17, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[0, 11, 10]], mBotMaps := #[#[8, 7, 6, 5, 4]], mIntMaps := #[#[1, 2, 5, 4, 0, 3, 7]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 8],
             polePairs := #[(1, 2), (5, 4)], owner := #[(1, 4), (0, 0), (0, 1), (1, 5), (1, 3), (1, 2), (0, 2), (1, 6), (2, 2)] } }
theorem emb_132 : checkWordEmbed dict74 word_132 cf_132 = true := by native_decide
theorem red_132 : tangleDReducible dict74 word_132 cf_132.r = true := by native_decide
def entry_132 : TangleDEntry :=
  mkLinearDEntry 132 dict74 word_132 cf_132 dict74_valid emb_132 red_132
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_134 : DCheck18.Conf :=
  { name := "0.81288362", r := 11, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[7, 8, 9], #[0, 9, 10], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 1, 4], #[3, 4]] }
def word_134 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 11, rTau := false,
    emb := { lRingMap := #[3, 4, 5, 6, 7, 8, 9], lIntMap := #[4, 3, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[9, 10, 0, 1, 2, 3], rIntMap := #[4, 3, 0, 2, 5, 1],
             polePairs := #[(4, 3)], owner := #[(1, 2), (1, 5), (1, 3), (0, 1), (0, 0), (1, 4), (0, 2)] } }
theorem emb_134 : checkWordEmbed dict74 word_134 cf_134 = true := by native_decide
def ms_134 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 5)] }
theorem memb_134 : checkMarkedWordEmbed dict74 word_134 ms_134 [] [(0, 1)] cf_134 = true := by native_decide
theorem red_134 : tangleCReducible dict74 word_134 ms_134 cf_134.r = true := by native_decide
def entry_134 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 134 dict74 word_134 ms_134 cf_134 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_134 memb_134 red_134 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_147 : DCheck18.Conf :=
  { name := "126.12422", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_147 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6], #[6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_147 : checkWordEmbed dict74 word_147 cf_147 = true := by native_decide
def ms_147 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_147 : checkMarkedWordEmbed dict74 word_147 ms_147 [] [(0, 3)] cf_147 = true := by native_decide
theorem red_147 : tangleCReducible dict74 word_147 ms_147 cf_147.r = true := by native_decide
def entry_147 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 147 dict74 word_147 ms_147 cf_147 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_147 memb_147 red_147 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_164 : DCheck18.Conf :=
  { name := "140.1310462", r := 13, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3, 4], #[6, 7], #[7], #[0, 11, 12], #[4, 5, 6], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7, 8], #[0, 4, 8], #[2, 3], #[4, 8], #[4, 5, 7]] }
def word_164 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (11, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11], lIntMap := #[8, 4, 7],
             mTopMaps := #[#[11, 12, 0], #[0, 1, 2, 3, 4]], mBotMaps := #[#[7], #[6, 7]], mIntMaps := #[#[4, 8, 5], #[4, 5, 3, 2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[2, 3, 6],
             polePairs := #[(8, 4), (5, 4), (2, 3)], owner := #[(2, 4), (2, 5), (2, 3), (2, 2), (0, 1), (1, 2), (3, 2), (0, 2), (0, 0)] } }
theorem emb_164 : checkWordEmbed dict74 word_164 cf_164 = true := by native_decide
def ms_164 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_164 : checkMarkedWordEmbed dict74 word_164 ms_164 [] [(0, 3)] cf_164 = true := by native_decide
theorem red_164 : tangleCReducible dict74 word_164 ms_164 cf_164.r = true := by native_decide
def entry_164 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 164 dict74 word_164 ms_164 cf_164 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_164 memb_164 red_164 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_173 : DCheck18.Conf :=
  { name := "184.3682806", r := 12, m := 10,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7], #[0, 10, 11], #[1, 2], #[2, 3, 4], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8, 9], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[5, 8]] }
def word_173 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 3, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 8, 9],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[5, 8, 4]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(5, 8), (5, 4)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (1, 2), (0, 0), (2, 6), (2, 7), (0, 1), (0, 2)] } }
theorem emb_173 : checkWordEmbed dict74 word_173 cf_173 = true := by native_decide
theorem red_173 : tangleDReducible dict74 word_173 cf_173.r = true := by native_decide
def entry_173 : TangleDEntry :=
  mkLinearDEntry 173 dict74 word_173 cf_173 dict74_valid emb_173 red_173
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_184 : DCheck18.Conf :=
  { name := "126.8946", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 12], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_184 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[12, 0], #[0, 1], #[0], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_184 : checkWordEmbed dict74 word_184 cf_184 = true := by native_decide
def ms_184 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(2, 2)], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_184 : checkMarkedWordEmbed dict74 word_184 ms_184 [(7, 3)] [(0, 3), (4, 5)] cf_184 = true := by native_decide
theorem red_184 : tangleCReducible dict74 word_184 ms_184 cf_184.r = true := by native_decide
def entry_184 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 184 dict74 word_184 ms_184 cf_184 [(7, 3)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 16, 17]
      dict74_valid emb_184 memb_184 red_184 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_196 : DCheck18.Conf :=
  { name := "482.1031", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 11, 12], #[4, 5, 6], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_196 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[9, 8, 7]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_196 : checkWordEmbed dict74 word_196 cf_196 = true := by native_decide
def ms_196 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_196 : checkMarkedWordEmbed dict74 word_196 ms_196 [] [(3, 6)] cf_196 = true := by native_decide
theorem red_196 : tangleCReducible dict74 word_196 ms_196 cf_196.r = true := by native_decide
def entry_196 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 196 dict74 word_196 ms_196 cf_196 [] [(3, 6)] [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_196 memb_196 red_196 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_219 : DCheck18.Conf :=
  { name := "2.226173962", r := 13, m := 9,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_219 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true)], rIdx := 7, rTau := true,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[7, 6, 8],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[0]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(7, 6), (5, 6)], owner := #[(2, 2), (2, 4), (2, 5), (2, 6), (2, 3), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_219 : checkWordEmbed dict74 word_219 cf_219 = true := by native_decide
theorem red_219 : tangleDReducible dict74 word_219 cf_219.r = true := by native_decide
def entry_219 : TangleDEntry :=
  mkLinearDEntry 219 dict74 word_219 cf_219 dict74_valid emb_219 red_219
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_227 : DCheck18.Conf :=
  { name := "128.25876", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6, 7, 8], #[8, 9], #[0, 13], #[4, 5, 6], #[9, 10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_227 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 13], #[0]], mBotMaps := #[#[8, 7, 6, 5, 4], #[9, 8], #[8], #[11, 10, 9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[13, 12, 11], rIntMap := #[5, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 7)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2), (5, 2)] } }
theorem emb_227 : checkWordEmbed dict74 word_227 cf_227 = true := by native_decide
def ms_227 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_227 : checkMarkedWordEmbed dict74 word_227 ms_227 [] [(0, 3)] cf_227 = true := by native_decide
theorem red_227 : tangleCReducible dict74 word_227 ms_227 cf_227.r = true := by native_decide
def entry_227 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 227 dict74 word_227 ms_227 cf_227 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_227 memb_227 red_227 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_249 : DCheck18.Conf :=
  { name := "0.211738082", r := 12, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[2, 3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 1, 4, 7], #[2, 3], #[4, 5]] }
def word_249 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(14, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[3, 2, 6],
             mTopMaps := #[#[6, 7, 8]], mBotMaps := #[#[10, 11, 0, 1]], mIntMaps := #[#[3, 2, 4, 5, 0, 1]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 5, 7],
             polePairs := #[(3, 2), (4, 5)], owner := #[(1, 4), (1, 5), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_249 : checkWordEmbed dict74 word_249 cf_249 = true := by native_decide
def ms_249 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(4, 5)]],
    rEqR := [], rEqI := [] }
theorem memb_249 : checkMarkedWordEmbed dict74 word_249 ms_249 [] [(0, 1)] cf_249 = true := by native_decide
theorem red_249 : tangleCReducible dict74 word_249 ms_249 cf_249.r = true := by native_decide
def entry_249 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 249 dict74 word_249 ms_249 cf_249 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_249 memb_249 red_249 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_262 : DCheck18.Conf :=
  { name := "196.1028", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 11, 12], #[3, 4, 5], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_262 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[7, 8], #[7], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_262 : checkWordEmbed dict74 word_262 cf_262 = true := by native_decide
def ms_262 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[(0, 2)], [(0, 0)], [(2, 1)], []], mEqI := #[[(1, 2)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_262 : checkMarkedWordEmbed dict74 word_262 ms_262 [(7, 3)] [(0, 3), (3, 6)] cf_262 = true := by native_decide
theorem red_262 : tangleCReducible dict74 word_262 ms_262 cf_262.r = true := by native_decide
def entry_262 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 262 dict74 word_262 ms_262 cf_262 [(7, 3)] [(0, 3), (3, 6)] [0, 1, 2, 0, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 15, 16, 17]
      dict74_valid emb_262 memb_262 red_262 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_269 : DCheck18.Conf :=
  { name := "140.536402", r := 14, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8, 9], #[0, 13], #[4, 5, 6], #[11, 12, 13], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7, 8], #[0, 4, 7], #[2, 3], #[4, 5, 8], #[4, 7]] }
def word_269 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (11, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[13, 12, 11, 10, 9, 8, 7], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[7], #[7, 6]], mBotMaps := #[#[0, 13], #[4, 3, 2, 1, 0]], mIntMaps := #[#[4, 7, 5], #[4, 5, 3, 2, 0, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 7), (4, 5), (3, 2)], owner := #[(2, 4), (2, 5), (2, 3), (2, 2), (0, 0), (1, 2), (3, 2), (0, 1), (0, 2)] } }
theorem emb_269 : checkWordEmbed dict74 word_269 cf_269 = true := by native_decide
def ms_269 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_269 : checkMarkedWordEmbed dict74 word_269 ms_269 [] [(0, 3)] cf_269 = true := by native_decide
theorem red_269 : tangleCReducible dict74 word_269 ms_269 cf_269.r = true := by native_decide
def entry_269 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 269 dict74 word_269 ms_269 cf_269 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_269 memb_269 red_269 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_290 : DCheck18.Conf :=
  { name := "128.61696", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[4, 5, 6], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_290 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 13, 12], #[0]], mBotMaps := #[#[8, 7, 6, 5, 4], #[9, 8], #[8], #[10, 9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 7)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2), (5, 2)] } }
theorem emb_290 : checkWordEmbed dict74 word_290 cf_290 = true := by native_decide
def ms_290 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_290 : checkMarkedWordEmbed dict74 word_290 ms_290 [] [(0, 3)] cf_290 = true := by native_decide
theorem red_290 : tangleCReducible dict74 word_290 ms_290 cf_290.r = true := by native_decide
def entry_290 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 290 dict74 word_290 ms_290 cf_290 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_290 memb_290 red_290 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_304 : DCheck18.Conf :=
  { name := "140.68882", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8], #[0, 13], #[5, 6, 7], #[8, 9], #[9, 10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8, 9], #[2, 3], #[4, 5, 8], #[5, 7, 9], #[5, 8]] }
def word_304 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, false), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[8, 5, 9],
             mTopMaps := #[#[9, 8], #[8, 7], #[7], #[7], #[7]], mBotMaps := #[#[0], #[0], #[1, 0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[5, 8, 7], #[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 6],
             polePairs := #[(8, 5), (7, 5), (4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(3, 2), (5, 3), (5, 2), (4, 2), (2, 2), (0, 1), (6, 2), (1, 2), (0, 0), (0, 2)] } }
theorem emb_304 : checkWordEmbed dict74 word_304 cf_304 = true := by native_decide
def ms_304 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_304 : checkMarkedWordEmbed dict74 word_304 ms_304 [] [(0, 3)] cf_304 = true := by native_decide
theorem red_304 : tangleCReducible dict74 word_304 ms_304 cf_304.r = true := by native_decide
def entry_304 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 304 dict74 word_304 ms_304 cf_304 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_304 memb_304 red_304 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_319 : DCheck18.Conf :=
  { name := "196.62402", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 12, 13], #[2, 3, 4], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_319 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6, 7], #[7, 8, 9], #[7], #[9, 10]], mBotMaps := #[#[0, 1], #[0], #[0], #[12, 13, 0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[10, 11, 12], rIntMap := #[7, 5, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5), (7, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_319 : checkWordEmbed dict74 word_319 cf_319 = true := by native_decide
def ms_319 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(1, 2)], [(0, 1)], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_319 : checkMarkedWordEmbed dict74 word_319 ms_319 [(4, 2), (7, 3)] [(0, 2)] cf_319 = true := by native_decide
theorem red_319 : tangleCReducible dict74 word_319 ms_319 cf_319.r = true := by native_decide
def entry_319 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 319 dict74 word_319 ms_319 cf_319 [(4, 2), (7, 3)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 2, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_319 memb_319 red_319 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_324 : DCheck18.Conf :=
  { name := "7322.439320", r := 10, m := 7,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6], #[0, 5]] }
def word_324 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(0, true), (37, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[3, 4, 5], #[5, 6, 7], #[7, 8]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[8, 9, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_324 : checkWordEmbed dict74 word_324 cf_324 = true := by native_decide
theorem red_324 : tangleDReducible dict74 word_324 cf_324.r = true := by native_decide
def entry_324 : TangleDEntry :=
  mkLinearDEntry 324 dict74 word_324 cf_324 dict74_valid emb_324 red_324
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_337 : DCheck18.Conf :=
  { name := "7328.126", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[8, 9], #[0, 9, 10], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_337 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5], lIntMap := #[3, 4, 6],
             mTopMaps := #[#[5], #[5, 4]], mBotMaps := #[#[2, 1, 0, 10, 9], #[0]], mIntMaps := #[#[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 4), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (0, 1), (1, 3), (0, 2)] } }
theorem emb_337 : checkWordEmbed dict74 word_337 cf_337 = true := by native_decide
theorem red_337 : tangleDReducible dict74 word_337 cf_337.r = true := by native_decide
def entry_337 : TangleDEntry :=
  mkLinearDEntry 337 dict74 word_337 cf_337 dict74_valid emb_337 red_337
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_356 : DCheck18.Conf :=
  { name := "7566.128", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_356 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_356 : checkWordEmbed dict74 word_356 cf_356 = true := by native_decide
def ms_356 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2), (2, 2)], [(0, 1)]], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_356 : checkMarkedWordEmbed dict74 word_356 ms_356 [(6, 3), (8, 3)] [(0, 3)] cf_356 = true := by native_decide
theorem red_356 : tangleCReducible dict74 word_356 ms_356 cf_356.r = true := by native_decide
def entry_356 : TangleCEntryM :=
  mkLinearCEntryM 356 dict74 word_356 ms_356 cf_356 [(6, 3), (8, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 0, 13, 14, 15]
    dict74_valid emb_356 memb_356 red_356 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_371 : DCheck18.Conf :=
  { name := "7562.1310580", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_371 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (38, true)], rIdx := 2, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[7, 8, 9, 10, 11, 0], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_371 : checkWordEmbed dict74 word_371 cf_371 = true := by native_decide
def ms_371 : MarkedSlotArgs :=
  { lEqR := [(2, 0), (4, 0), (0, 1)], lEqI := [],
    mEqT := #[[(0, 1)], [(0, 0)]], mEqB := #[[(0, 0)], [(0, 0)]], mEqI := #[[], []],
    rEqR := [(5, 1)], rEqI := [] }
theorem memb_371 : checkMarkedWordEmbed dict74 word_371 ms_371 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_371 = true := by native_decide
theorem red_371 : tangleCReducible dict74 word_371 ms_371 cf_371.r = true := by native_decide
def entry_371 : TangleCEntryM :=
  mkLinearCEntryM 371 dict74 word_371 ms_371 cf_371 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 2, 10, 2, 11, 0, 12, 13, 14, 15, 16]
    dict74_valid emb_371 memb_371 red_371 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_372 : DCheck18.Conf :=
  { name := "7563.460806", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_372 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(24, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[4, 3, 2, 1, 0]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[4, 3, 7],
             polePairs := #[(5, 6), (4, 3)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_372 : checkWordEmbed dict74 word_372 cf_372 = true := by native_decide
def ms_372 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(3, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_372 : checkMarkedWordEmbed dict74 word_372 ms_372 [] [(0, 3)] cf_372 = true := by native_decide
theorem red_372 : tangleCReducible dict74 word_372 ms_372 cf_372.r = true := by native_decide
def entry_372 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 372 dict74 word_372 ms_372 cf_372 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_372 memb_372 red_372 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_396 : DCheck18.Conf :=
  { name := "2.675237962", r := 13, m := 9,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 7, 8], #[1, 6, 8], #[6, 7]] }
def word_396 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false)], rIdx := 4, rTau := true,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8, 7], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[7]], mBotMaps := #[#[0]], mIntMaps := #[#[6, 7, 1]],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[1, 6, 0, 5, 2, 3, 4],
             polePairs := #[(6, 7), (6, 1)], owner := #[(2, 2), (1, 2), (2, 4), (2, 5), (2, 6), (2, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_396 : checkWordEmbed dict74 word_396 cf_396 = true := by native_decide
def ms_396 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [(0, 2)] }
theorem memb_396 : checkMarkedWordEmbed dict74 word_396 ms_396 [] [(0, 1)] cf_396 = true := by native_decide
theorem red_396 : tangleCReducible dict74 word_396 ms_396 cf_396.r = true := by native_decide
def entry_396 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 396 dict74 word_396 ms_396 cf_396 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_396 memb_396 red_396 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_403 : DCheck18.Conf :=
  { name := "7340.122", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[9], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_403 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 0, 1, 2], lIntMap := #[0, 4, 5],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5, 6, 7, 8, 9], #[4, 5]], mIntMaps := #[#[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (1, 3)] } }
theorem emb_403 : checkWordEmbed dict74 word_403 cf_403 = true := by native_decide
def ms_403 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_403 : checkMarkedWordEmbed dict74 word_403 ms_403 [(1, 0)] [(0, 3)] cf_403 = true := by native_decide
theorem red_403 : tangleCReducible dict74 word_403 ms_403 cf_403.r = true := by native_decide
def entry_403 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 403 dict74 word_403 ms_403 cf_403 [(1, 0)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      dict74_valid emb_403 memb_403 red_403 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_407 : DCheck18.Conf :=
  { name := "7340.442802", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[7, 8], #[8, 9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_407 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(22, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[8, 7]], mBotMaps := #[#[5, 4, 3, 2, 1, 0]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[4, 3, 7],
             polePairs := #[(5, 6), (4, 3)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_407 : checkWordEmbed dict74 word_407 cf_407 = true := by native_decide
theorem red_407 : tangleDReducible dict74 word_407 cf_407.r = true := by native_decide
def entry_407 : TangleDEntry :=
  mkLinearDEntry 407 dict74 word_407 cf_407 dict74_valid emb_407 red_407
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_419 : DCheck18.Conf :=
  { name := "7326.142", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 11], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_419 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 10, 9, 8, 7], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[7], #[7], #[7, 6, 5], #[5, 4]], mBotMaps := #[#[0, 11], #[2, 1, 0], #[0], #[0]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 6), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_419 : checkWordEmbed dict74 word_419 cf_419 = true := by native_decide
theorem red_419 : tangleDReducible dict74 word_419 cf_419.r = true := by native_decide
def entry_419 : TangleDEntry :=
  mkLinearDEntry 419 dict74 word_419 cf_419 dict74_valid emb_419 red_419
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_434 : DCheck18.Conf :=
  { name := "10926.140", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[3, 4, 5], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_434 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (0, true), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7], #[7, 6, 5], #[5], #[5]], mBotMaps := #[#[2, 1, 0], #[0], #[0], #[3, 2]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (5, 2), (0, 2)] } }
theorem emb_434 : checkWordEmbed dict74 word_434 cf_434 = true := by native_decide
def ms_434 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2)], [], []], mEqB := #[[], [], [], [(1, 2)]], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_434 : checkMarkedWordEmbed dict74 word_434 ms_434 [(2, 1), (7, 3)] [(0, 3), (1, 2)] cf_434 = true := by native_decide
theorem red_434 : tangleCReducible dict74 word_434 ms_434 cf_434.r = true := by native_decide
def entry_434 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 434 dict74 word_434 ms_434 cf_434 [(2, 1), (7, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 1, 8, 9, 10, 11, 0, 12, 13, 14, 15]
      dict74_valid emb_434 memb_434 red_434 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_449 : DCheck18.Conf :=
  { name := "7331.137", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[10, 11], #[0, 11, 12], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4], #[3, 4, 7], #[4, 6]] }
def word_449 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 10, 9, 8, 7, 6], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[6, 5], #[5], #[5, 4]], mBotMaps := #[#[10], #[2, 1, 0, 12, 11], #[0]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (2, 3), (0, 0), (0, 2)] } }
theorem emb_449 : checkWordEmbed dict74 word_449 cf_449 = true := by native_decide
def ms_449 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(1, 2)] }
theorem memb_449 : checkMarkedWordEmbed dict74 word_449 ms_449 [] [(0, 1)] cf_449 = true := by native_decide
theorem red_449 : tangleCReducible dict74 word_449 ms_449 cf_449.r = true := by native_decide
def entry_449 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 449 dict74 word_449 ms_449 cf_449 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_449 memb_449 red_449 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_467 : DCheck18.Conf :=
  { name := "8402.368", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8], #[8, 9], #[0, 11, 12], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_467 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[8], #[4, 5, 6, 7, 8]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_467 : checkWordEmbed dict74 word_467 cf_467 = true := by native_decide
def ms_467 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_467 : checkMarkedWordEmbed dict74 word_467 ms_467 [] [(0, 3)] cf_467 = true := by native_decide
theorem red_467 : tangleCReducible dict74 word_467 ms_467 cf_467.r = true := by native_decide
def entry_467 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 467 dict74 word_467 ms_467 cf_467 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_467 memb_467 red_467 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_480 : DCheck18.Conf :=
  { name := "10926.8406", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[2, 3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_480 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, true), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4], #[4], #[4]], mBotMaps := #[#[1, 0], #[0], #[0], #[0], #[2, 1]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (6, 2), (0, 2)] } }
theorem emb_480 : checkWordEmbed dict74 word_480 cf_480 = true := by native_decide
def ms_480 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_480 : checkMarkedWordEmbed dict74 word_480 ms_480 [] [(0, 1)] cf_480 = true := by native_decide
theorem red_480 : tangleCReducible dict74 word_480 ms_480 cf_480.r = true := by native_decide
def entry_480 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 480 dict74 word_480 ms_480 cf_480 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_480 memb_480 red_480 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_490 : DCheck18.Conf :=
  { name := "39782.1023", r := 12, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[], #[7], #[7], #[0, 10, 11], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8, 9], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[5, 8]] }
def word_490 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 8, 9],
             mTopMaps := #[#[0], #[0, 1, 2], #[0]], mBotMaps := #[#[7], #[7], #[7]], mIntMaps := #[#[5, 8, 4], #[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6, 7], rIntMap := #[3, 0, 2, 1, 7, 6],
             polePairs := #[(5, 8), (5, 4), (0, 4), (0, 3)], owner := #[(2, 2), (4, 3), (4, 2), (3, 2), (1, 2), (0, 0), (4, 5), (4, 4), (0, 1), (0, 2)] } }
theorem emb_490 : checkWordEmbed dict74 word_490 cf_490 = true := by native_decide
theorem red_490 : tangleDReducible dict74 word_490 cf_490.r = true := by native_decide
def entry_490 : TangleDEntry :=
  mkLinearDEntry 490 dict74 word_490 cf_490 dict74_valid emb_490 red_490
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_493 : DCheck18.Conf :=
  { name := "126.455948", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[8, 9, 10], #[10, 11, 12], #[0, 12, 13], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6], #[0, 5], #[3, 4, 8], #[4, 7]] }
def word_493 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (27, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[5, 6, 7, 8, 9, 10], #[10, 11, 12]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7, 8], #[0, 4, 5]],
             rRingMap := #[12, 13, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (2, 4)] } }
theorem emb_493 : checkWordEmbed dict74 word_493 cf_493 = true := by native_decide
theorem red_493 : tangleDReducible dict74 word_493 cf_493.r = true := by native_decide
def entry_493 : TangleDEntry :=
  mkLinearDEntry 493 dict74 word_493 cf_493 dict74_valid emb_493 red_493
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_506 : DCheck18.Conf :=
  { name := "8402.22086", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8, 9], #[9, 10], #[0, 12, 13], #[5, 6, 7], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[2, 3], #[5, 6]] }
def word_506 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[9], #[7, 8, 9], #[7], #[3, 4, 5, 6, 7]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2, 7]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (4, 3), (0, 2)] } }
theorem emb_506 : checkWordEmbed dict74 word_506 cf_506 = true := by native_decide
def ms_506 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_506 : checkMarkedWordEmbed dict74 word_506 ms_506 [] [(0, 3)] cf_506 = true := by native_decide
theorem red_506 : tangleCReducible dict74 word_506 ms_506 cf_506.r = true := by native_decide
def entry_506 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 506 dict74 word_506 ms_506 cf_506 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_506 memb_506 red_506 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_526 : DCheck18.Conf :=
  { name := "219.1023", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[6, 7, 8], #[8], #[0, 11, 12], #[3, 4], #[8, 9], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 7], #[0, 2, 4, 6], #[0, 3, 6, 8], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[4, 6]] }
def word_526 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[4, 6, 8],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3], #[3, 4]], mBotMaps := #[#[8], #[8], #[6, 7, 8], #[6], #[6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[2, 1, 5]],
             rRingMap := #[4, 5, 6], rIntMap := #[5, 2, 7],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2), (5, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (6, 2), (0, 2)] } }
theorem emb_526 : checkWordEmbed dict74 word_526 cf_526 = true := by native_decide
theorem red_526 : tangleDReducible dict74 word_526 cf_526.r = true := by native_decide
def entry_526 : TangleDEntry :=
  mkLinearDEntry 526 dict74 word_526 cf_526 dict74_valid emb_526 red_526
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_542 : DCheck18.Conf :=
  { name := "8402.8406", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8, 9], #[9, 10, 11], #[0, 13], #[5, 6, 7], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[2, 3], #[5, 6]] }
def word_542 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[9], #[9, 8, 7], #[7], #[7]], mBotMaps := #[#[1, 0], #[0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (4, 3), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (5, 2), (0, 2)] } }
theorem emb_542 : checkWordEmbed dict74 word_542 cf_542 = true := by native_decide
def ms_542 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_542 : checkMarkedWordEmbed dict74 word_542 ms_542 [] [(0, 3)] cf_542 = true := by native_decide
theorem red_542 : tangleCReducible dict74 word_542 ms_542 cf_542.r = true := by native_decide
def entry_542 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 542 dict74 word_542 ms_542 cf_542 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_542 memb_542 red_542 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_565 : DCheck18.Conf :=
  { name := "0.586818122", r := 13, m := 10,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[6, 7, 8], #[8, 9, 10], #[5, 6], #[0, 12], #[3, 4, 5], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6], #[0, 1, 4, 7, 9], #[3, 4, 8], #[1, 5, 9], #[3, 6], #[5, 7]] }
def word_565 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (14, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 7, 9],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5]], mBotMaps := #[#[0], #[3, 2, 1, 0], #[1]], mIntMaps := #[#[5, 7, 1], #[5, 1, 4, 3, 0, 2], #[3, 4, 6]],
             rRingMap := #[5, 4, 3], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 7), (5, 1), (4, 3), (6, 3)], owner := #[(2, 4), (1, 2), (2, 5), (2, 3), (2, 2), (0, 0), (3, 2), (0, 1), (4, 2), (0, 2)] } }
theorem emb_565 : checkWordEmbed dict74 word_565 cf_565 = true := by native_decide
theorem red_565 : tangleDReducible dict74 word_565 cf_565.r = true := by native_decide
def entry_565 : TangleDEntry :=
  mkLinearDEntry 565 dict74 word_565 cf_565 dict74_valid emb_565 red_565
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_576 : DCheck18.Conf :=
  { name := "439322.368", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_576 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 11, 10]], mBotMaps := #[#[6, 5], #[7, 6], #[8, 7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[6, 5, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_576 : checkWordEmbed dict74 word_576 cf_576 = true := by native_decide
theorem red_576 : tangleDReducible dict74 word_576 cf_576.r = true := by native_decide
def entry_576 : TangleDEntry :=
  mkLinearDEntry 576 dict74 word_576 cf_576 dict74_valid emb_576 red_576
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_601 : DCheck18.Conf :=
  { name := "439340.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[10, 11], #[0, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_601 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 7, 8, 9, 10], #[5, 6], #[4, 5]], mIntMaps := #[#[0, 5, 4, 7], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (1, 3)] } }
theorem emb_601 : checkWordEmbed dict74 word_601 cf_601 = true := by native_decide
def ms_601 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(0, 2)] }
theorem memb_601 : checkMarkedWordEmbed dict74 word_601 ms_601 [] [(0, 1)] cf_601 = true := by native_decide
theorem red_601 : tangleCReducible dict74 word_601 ms_601 cf_601.r = true := by native_decide
def entry_601 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 601 dict74 word_601 ms_601 cf_601 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_601 memb_601 red_601 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_609 : DCheck18.Conf :=
  { name := "440403.126", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[9, 10], #[0, 10, 11], #[7, 8], #[8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6, 8], #[0, 5], #[3, 4, 8], #[4, 5, 7]] }
def word_609 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(9, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5, 6, 7, 8, 9], #[4, 5]], mIntMaps := #[#[0, 5, 3, 4, 8, 7], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (1, 3), (0, 1), (0, 2), (1, 5), (1, 4)] } }
theorem emb_609 : checkWordEmbed dict74 word_609 cf_609 = true := by native_decide
theorem red_609 : tangleDReducible dict74 word_609 cf_609.r = true := by native_decide
def entry_609 : TangleDEntry :=
  mkLinearDEntry 609 dict74 word_609 cf_609 dict74_valid emb_609 red_609
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_612 : DCheck18.Conf :=
  { name := "453963.136", r := 14, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[10, 11, 12], #[0, 12, 13], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_612 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[12, 13, 0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (1, 3), (0, 2)] } }
theorem emb_612 : checkWordEmbed dict74 word_612 cf_612 = true := by native_decide
def ms_612 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(0, 2), (2, 2)], [(2, 1)]], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_612 : checkMarkedWordEmbed dict74 word_612 ms_612 [(8, 3), (6, 3)] [(0, 3)] cf_612 = true := by native_decide
theorem red_612 : tangleCReducible dict74 word_612 ms_612 cf_612.r = true := by native_decide
def entry_612 : TangleCEntryM :=
  mkLinearCEntryM 612 dict74 word_612 ms_612 cf_612 [(8, 3), (6, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16, 17, 18]
    dict74_valid emb_612 memb_612 red_612 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_627 : DCheck18.Conf :=
  { name := "26359326.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_627 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[7, 6, 8],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0], #[0]], mBotMaps := #[#[9], #[7, 8, 9], #[6, 7], #[5, 6], #[4, 5]], mIntMaps := #[#[6, 7, 0], #[0, 6, 5], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(7, 6), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_627 : checkWordEmbed dict74 word_627 cf_627 = true := by native_decide
theorem red_627 : tangleDReducible dict74 word_627 cf_627.r = true := by native_decide
def entry_627 : TangleDEntry :=
  mkLinearDEntry 627 dict74 word_627 cf_627 dict74_valid emb_627 red_627
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch00_D_586 : List TangleDEntry := [entry_8, entry_26, entry_40, entry_91, entry_109, entry_132, entry_173, entry_219, entry_324, entry_337, entry_407, entry_419, entry_490, entry_493, entry_526, entry_565, entry_576, entry_609, entry_627]
def batch00_C_586 : List TangleCEntry := []
def batch00_CF_586 : List TangleCEntryF := [entry_33, entry_55, entry_72, entry_95, entry_134, entry_147, entry_164, entry_184, entry_196, entry_227, entry_249, entry_262, entry_269, entry_290, entry_304, entry_319, entry_372, entry_396, entry_403, entry_434, entry_449, entry_467, entry_480, entry_506, entry_542, entry_601]
def batch00_CM_586 : List TangleCEntryM := [entry_115, entry_356, entry_371, entry_612]

def batch00_D_585 : List TangleDEntry := [entry_8, entry_26, entry_40, entry_91, entry_109, entry_132, entry_173, entry_219, entry_324, entry_337, entry_407, entry_419, entry_490, entry_493, entry_526, entry_565, entry_576, entry_609]
def batch00_C_585 : List TangleCEntry := []
def batch00_CF_585 : List TangleCEntryF := [entry_33, entry_55, entry_72, entry_95, entry_134, entry_147, entry_164, entry_184, entry_196, entry_227, entry_249, entry_262, entry_269, entry_290, entry_304, entry_319, entry_372, entry_396, entry_403, entry_434, entry_449, entry_467, entry_480, entry_506, entry_542, entry_601]
def batch00_CM_585 : List TangleCEntryM := [entry_115, entry_356, entry_371, entry_612]

end TangleCerts
