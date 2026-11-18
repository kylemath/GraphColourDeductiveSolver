import TangleTables74

/-! # TangleBatch08: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_1 : DCheck18.Conf :=
  { name := "2.122", r := 7, m := 4,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[0, 5, 6]],
    intAdj := #[#[1, 2, 3], #[0, 2], #[0, 1, 3], #[0, 2]] }
def word_1 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 0, 1, 2], lIntMap := #[0, 2, 3],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 2)], owner := #[(0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_1 : checkWordEmbed dict74 word_1 cf_1 = true := by native_decide
theorem red_1 : tangleDReducible dict74 word_1 cf_1.r = true := by native_decide
def entry_1 : TangleDEntry :=
  mkLinearDEntry 1 dict74 word_1 cf_1 dict74_valid emb_1 red_1
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_6 : DCheck18.Conf :=
  { name := "2.7566", r := 9, m := 5,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3]] }
def word_6 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7]], mBotMaps := #[#[0]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[7, 8, 0], rIntMap := #[3, 0, 4],
             polePairs := #[(2, 0), (3, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2)] } }
theorem emb_6 : checkWordEmbed dict74 word_6 cf_6 = true := by native_decide
theorem red_6 : tangleDReducible dict74 word_6 cf_6.r = true := by native_decide
def entry_6 : TangleDEntry :=
  mkLinearDEntry 6 dict74 word_6 cf_6 dict74_valid emb_6 red_6
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_17 : DCheck18.Conf :=
  { name := "2.1325166", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_17 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[6]], mBotMaps := #[#[0], #[0], #[9, 10, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[7, 8, 9], rIntMap := #[4, 5, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_17 : checkWordEmbed dict74 word_17 cf_17 = true := by native_decide
theorem red_17 : tangleDReducible dict74 word_17 cf_17.r = true := by native_decide
def entry_17 : TangleDEntry :=
  mkLinearDEntry 17 dict74 word_17 cf_17 dict74_valid emb_17 red_17
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_29 : DCheck18.Conf :=
  { name := "3.3682802", r := 10, m := 8,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[0, 8, 9], #[1, 2, 3], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_29 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(5, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[4, 5], #[5, 6]], mBotMaps := #[#[8, 9, 0], #[0]], mIntMaps := #[#[2, 1, 3, 4, 0], #[4, 3, 6]],
             rRingMap := #[6, 7, 8], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (3, 4), (6, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2), (3, 2)] } }
theorem emb_29 : checkWordEmbed dict74 word_29 cf_29 = true := by native_decide
theorem red_29 : tangleDReducible dict74 word_29 cf_29.r = true := by native_decide
def entry_29 : TangleDEntry :=
  mkLinearDEntry 29 dict74 word_29 cf_29 dict74_valid emb_29 red_29
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_51 : DCheck18.Conf :=
  { name := "2.1368362", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_51 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7, 6, 5], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_51 : checkWordEmbed dict74 word_51 cf_51 = true := by native_decide
def ms_51 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_51 : checkMarkedWordEmbed dict74 word_51 ms_51 [] [(0, 5)] cf_51 = true := by native_decide
theorem red_51 : tangleCReducible dict74 word_51 ms_51 cf_51.r = true := by native_decide
def entry_51 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 51 dict74 word_51 ms_51 cf_51 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_51 memb_51 red_51 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_65 : DCheck18.Conf :=
  { name := "128.1324802", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[5, 6], #[6, 7, 8], #[0, 10, 11], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_65 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(10, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7, 6], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[6, 5]], mBotMaps := #[#[3, 2, 1, 0]], mIntMaps := #[#[4, 5, 3, 2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (3, 2)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_65 : checkWordEmbed dict74 word_65 cf_65 = true := by native_decide
def ms_65 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)]], mEqB := #[[(3, 1)]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_65 : checkMarkedWordEmbed dict74 word_65 ms_65 [(0, 5), (6, 4), (8, 4), (10, 5)] [] cf_65 = true := by native_decide
theorem red_65 : tangleCReducible dict74 word_65 ms_65 cf_65.r = true := by native_decide
def entry_65 : TangleCEntryM :=
  mkLinearCEntryM 65 dict74 word_65 ms_65 cf_65 [(0, 5), (6, 4), (8, 4), (10, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 5, 8, 9, 10, 11, 12, 4, 13, 4, 14, 5, 15]
    dict74_valid emb_65 memb_65 red_65 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_71 : DCheck18.Conf :=
  { name := "186.1307280", r := 11, m := 9,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 9, 10], #[1, 2, 3], #[7, 8], #[8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_71 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 9, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 6, 7, 8, 9, 10, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 8],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (0, 2), (1, 6), (1, 7)] } }
theorem emb_71 : checkWordEmbed dict74 word_71 cf_71 = true := by native_decide
theorem red_71 : tangleDReducible dict74 word_71 cf_71.r = true := by native_decide
def entry_71 : TangleDEntry :=
  mkLinearDEntry 71 dict74 word_71 cf_71 dict74_valid emb_71 red_71
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_84 : DCheck18.Conf :=
  { name := "486.191", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0], #[4, 5, 6], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_84 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[8, 7], #[7], #[7, 6], #[6]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[4, 3, 2]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[2, 1, 5],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (0, 2)] } }
theorem emb_84 : checkWordEmbed dict74 word_84 cf_84 = true := by native_decide
theorem red_84 : tangleDReducible dict74 word_84 cf_84.r = true := by native_decide
def entry_84 : TangleDEntry :=
  mkLinearDEntry 84 dict74 word_84 cf_84 dict74_valid emb_84 red_84
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_86 : DCheck18.Conf :=
  { name := "3.1339217", r := 13, m := 9,
    ringAdj := #[#[0, 6], #[0, 1], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[1, 2], #[9, 10, 11], #[2, 3, 4], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5, 7], #[0, 4, 6, 8], #[0, 3, 6], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[3, 6]] }
def word_86 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (5, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 5, 7],
             mTopMaps := #[#[4], #[6, 7], #[6]], mBotMaps := #[#[0, 1], #[11, 12, 0], #[9, 10, 11]], mIntMaps := #[#[2, 5, 1], #[2, 1, 3, 4, 0], #[3, 4, 6]],
             rRingMap := #[7, 8, 9], rIntMap := #[3, 6, 8],
             polePairs := #[(2, 5), (2, 1), (3, 4), (3, 6)], owner := #[(2, 4), (1, 2), (0, 0), (2, 2), (2, 3), (0, 1), (3, 2), (0, 2), (4, 2)] } }
theorem emb_86 : checkWordEmbed dict74 word_86 cf_86 = true := by native_decide
theorem red_86 : tangleDReducible dict74 word_86 cf_86.r = true := by native_decide
def entry_86 : TangleDEntry :=
  mkLinearDEntry 86 dict74 word_86 cf_86 dict74_valid emb_86 red_86
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_110 : DCheck18.Conf :=
  { name := "122.140", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[0, 9], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_110 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 9, 8, 7, 6, 5], lIntMap := #[3, 4, 5],
             mTopMaps := #[#[5], #[5, 4]], mBotMaps := #[#[2, 1, 0], #[0]], mIntMaps := #[#[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 4), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_110 : checkWordEmbed dict74 word_110 cf_110 = true := by native_decide
theorem red_110 : tangleDReducible dict74 word_110 cf_110.r = true := by native_decide
def entry_110 : TangleDEntry :=
  mkLinearDEntry 110 dict74 word_110 cf_110 dict74_valid emb_110 red_110
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_124 : DCheck18.Conf :=
  { name := "126.8163", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5], #[7, 8, 9], #[0, 9, 10], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_124 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5], #[5]], mBotMaps := #[#[0], #[7, 8, 9, 10, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 0), (3, 0), (3, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (2, 3), (3, 2)] } }
theorem emb_124 : checkWordEmbed dict74 word_124 cf_124 = true := by native_decide
def ms_124 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_124 : checkMarkedWordEmbed dict74 word_124 ms_124 [] [(0, 3)] cf_124 = true := by native_decide
theorem red_124 : tangleCReducible dict74 word_124 ms_124 cf_124.r = true := by native_decide
def entry_124 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 124 dict74 word_124 ms_124 cf_124 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_124 memb_124 red_124 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_127 : DCheck18.Conf :=
  { name := "126.3682802", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_127 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 5, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[5, 6, 4]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3],
             polePairs := #[(5, 6), (5, 4)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_127 : checkWordEmbed dict74 word_127 cf_127 = true := by native_decide
def ms_127 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_127 : checkMarkedWordEmbed dict74 word_127 ms_127 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_127 = true := by native_decide
theorem red_127 : tangleCReducible dict74 word_127 ms_127 cf_127.r = true := by native_decide
def entry_127 : TangleCEntryM :=
  mkLinearCEntryM 127 dict74 word_127 ms_127 cf_127 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 2, 9, 2, 10, 0, 11, 12, 13, 14, 15]
    dict74_valid emb_127 memb_127 red_127 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_143 : DCheck18.Conf :=
  { name := "126.8406", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_143 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_143 : checkWordEmbed dict74 word_143 cf_143 = true := by native_decide
def ms_143 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_143 : checkMarkedWordEmbed dict74 word_143 ms_143 [] [(3, 4)] cf_143 = true := by native_decide
theorem red_143 : tangleCReducible dict74 word_143 ms_143 cf_143.r = true := by native_decide
def entry_143 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 143 dict74 word_143 ms_143 cf_143 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_143 memb_143 red_143 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_156 : DCheck18.Conf :=
  { name := "482.1028", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 10, 11], #[4, 5, 6], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_156 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 11, 10], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[8, 7]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_156 : checkWordEmbed dict74 word_156 cf_156 = true := by native_decide
theorem red_156 : tangleDReducible dict74 word_156 cf_156.r = true := by native_decide
def entry_156 : TangleDEntry :=
  mkLinearDEntry 156 dict74 word_156 cf_156 dict74_valid emb_156 red_156
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_159 : DCheck18.Conf :=
  { name := "124.460817", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[2, 3, 4], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_159 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(7, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6]], mBotMaps := #[#[2, 1, 0], #[4, 3, 2]], mIntMaps := #[#[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 6, 8],
             polePairs := #[(4, 5), (3, 2), (3, 6)], owner := #[(1, 4), (1, 5), (1, 2), (1, 3), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_159 : checkWordEmbed dict74 word_159 cf_159 = true := by native_decide
def ms_159 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_159 : checkMarkedWordEmbed dict74 word_159 ms_159 [] [(0, 1)] cf_159 = true := by native_decide
theorem red_159 : tangleCReducible dict74 word_159 ms_159 cf_159.r = true := by native_decide
def entry_159 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 159 dict74 word_159 ms_159 cf_159 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_159 memb_159 red_159 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_179 : DCheck18.Conf :=
  { name := "122.23346", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[9, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_179 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[11, 10, 9]], mBotMaps := #[#[6, 5, 4], #[7, 6], #[6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_179 : checkWordEmbed dict74 word_179 cf_179 = true := by native_decide
def ms_179 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_179 : checkMarkedWordEmbed dict74 word_179 ms_179 [] [(0, 5)] cf_179 = true := by native_decide
theorem red_179 : tangleCReducible dict74 word_179 ms_179 cf_179.r = true := by native_decide
def entry_179 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 179 dict74 word_179 ms_179 cf_179 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_179 memb_179 red_179 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_192 : DCheck18.Conf :=
  { name := "186.1031", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6], #[6, 7], #[0, 11, 12], #[3, 4, 5], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_192 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5], #[6, 7], #[6], #[7, 8, 9]], mBotMaps := #[#[0, 1, 2], #[0], #[11, 12, 0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (3, 4), (6, 4)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_192 : checkWordEmbed dict74 word_192 cf_192 = true := by native_decide
def ms_192 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [],
    mEqT := #[[], [(0, 1), (1, 2)], [], [(0, 1)]], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_192 : checkMarkedWordEmbed dict74 word_192 ms_192 [(6, 2), (7, 3)] [(0, 2), (3, 4)] cf_192 = true := by native_decide
theorem red_192 : tangleCReducible dict74 word_192 ms_192 cf_192.r = true := by native_decide
def entry_192 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 192 dict74 word_192 ms_192 cf_192 [(6, 2), (7, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 2, 12, 13, 14, 15, 16]
      dict74_valid emb_192 memb_192 red_192 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_209 : DCheck18.Conf :=
  { name := "482.1148", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 12], #[4, 5, 6], #[7, 8], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_209 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 12], #[0], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[8, 7], #[10, 9, 8]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6], #[4, 6, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6), (4, 7)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_209 : checkWordEmbed dict74 word_209 cf_209 = true := by native_decide
def ms_209 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_209 : checkMarkedWordEmbed dict74 word_209 ms_209 [] [(3, 6)] cf_209 = true := by native_decide
theorem red_209 : tangleCReducible dict74 word_209 ms_209 cf_209.r = true := by native_decide
def entry_209 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 209 dict74 word_209 ms_209 cf_209 [] [(3, 6)] [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_209 memb_209 red_209 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_221 : DCheck18.Conf :=
  { name := "126.68886", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 13], #[8, 9], #[9, 10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_221 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[7, 5, 8],
             mTopMaps := #[#[9, 8], #[8, 7], #[7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[0], #[1, 0], #[0], #[0]], mIntMaps := #[#[5, 7, 6], #[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(7, 5), (6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(3, 2), (6, 2), (5, 2), (4, 2), (2, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_221 : checkWordEmbed dict74 word_221 cf_221 = true := by native_decide
def ms_221 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_221 : checkMarkedWordEmbed dict74 word_221 ms_221 [] [(4, 6)] cf_221 = true := by native_decide
theorem red_221 : tangleCReducible dict74 word_221 ms_221 cf_221.r = true := by native_decide
def entry_221 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 221 dict74 word_221 ms_221 cf_221 [] [(4, 6)] [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_221 memb_221 red_221 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_236 : DCheck18.Conf :=
  { name := "126.26829", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5], #[8, 9], #[0, 13], #[7, 8], #[9, 10, 11], #[5, 6, 7], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7, 9], #[3, 4, 8], #[4, 5, 9], #[3, 6], #[5, 7]] }
def word_236 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(1, true), (26, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8], lIntMap := #[6, 3, 8],
             mTopMaps := #[#[8, 9], #[8], #[8], #[9, 10, 11]], mBotMaps := #[#[5], #[0, 1, 2, 3, 4, 5], #[13, 0], #[0]], mIntMaps := #[#[3, 6, 4], #[4, 3, 0, 2, 1], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[11, 12, 13], rIntMap := #[7, 5, 9],
             polePairs := #[(6, 3), (4, 3), (4, 0), (4, 5), (7, 5)], owner := #[(2, 2), (2, 4), (2, 3), (0, 1), (1, 2), (3, 2), (0, 0), (4, 2), (0, 2), (5, 2)] } }
theorem emb_236 : checkWordEmbed dict74 word_236 cf_236 = true := by native_decide
def ms_236 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_236 : checkMarkedWordEmbed dict74 word_236 ms_236 [] [(0, 3)] cf_236 = true := by native_decide
theorem red_236 : tangleCReducible dict74 word_236 ms_236 cf_236.r = true := by native_decide
def entry_236 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 236 dict74 word_236 ms_236 cf_236 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_236 memb_236 red_236 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_244 : DCheck18.Conf :=
  { name := "140.8402", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8, 9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_244 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7], #[7], #[7]], mBotMaps := #[#[1, 0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 0), (0, 1), (4, 2), (0, 2)] } }
theorem emb_244 : checkWordEmbed dict74 word_244 cf_244 = true := by native_decide
def ms_244 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_244 : checkMarkedWordEmbed dict74 word_244 ms_244 [] [(0, 3)] cf_244 = true := by native_decide
theorem red_244 : tangleCReducible dict74 word_244 ms_244 cf_244.r = true := by native_decide
def entry_244 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 244 dict74 word_244 ms_244 cf_244 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_244 memb_244 red_244 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_258 : DCheck18.Conf :=
  { name := "140.8406", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7, 8], #[8, 9, 10], #[0, 12], #[5, 6, 7], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_258 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8], #[8, 7], #[7]], mBotMaps := #[#[1, 0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 0), (0, 1), (4, 2), (0, 2)] } }
theorem emb_258 : checkWordEmbed dict74 word_258 cf_258 = true := by native_decide
def ms_258 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[(0, 2)], [], [(4, 1), (0, 2), (2, 2)]], mEqI := #[[], [], [(1, 2)]],
    rEqR := [(2, 1)], rEqI := [] }
theorem memb_258 : checkMarkedWordEmbed dict74 word_258 ms_258 [(1, 0), (3, 2), (5, 2)] [(0, 2)] cf_258 = true := by native_decide
theorem red_258 : tangleCReducible dict74 word_258 ms_258 cf_258.r = true := by native_decide
def entry_258 : TangleCEntryM :=
  mkLinearCEntryM 258 dict74 word_258 ms_258 cf_258 [(1, 0), (3, 2), (5, 2)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 0, 8, 0, 9, 0, 10, 11, 12, 13, 14, 15, 16]
    dict74_valid emb_258 memb_258 red_258 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_273 : DCheck18.Conf :=
  { name := "196.504362", r := 13, m := 9,
    ringAdj := #[#[0], #[0, 1], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[1, 2, 3], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_273 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (1, true), (0, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 7],
             mTopMaps := #[#[3], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[0], #[0], #[12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (5, 2), (0, 2), (6, 2)] } }
theorem emb_273 : checkWordEmbed dict74 word_273 cf_273 = true := by native_decide
theorem red_273 : tangleDReducible dict74 word_273 cf_273.r = true := by native_decide
def entry_273 : TangleDEntry :=
  mkLinearDEntry 273 dict74 word_273 cf_273 dict74_valid emb_273 red_273
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_286 : DCheck18.Conf :=
  { name := "126.27242", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[0, 13], #[9, 10, 11], #[11, 12, 13], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 8], #[0, 4, 6, 7], #[4, 5, 7, 8], #[5, 6], #[4, 6]] }
def word_286 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[6], #[6]], mBotMaps := #[#[0], #[0], #[13, 0], #[9, 10, 11, 12, 13]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6, 7]],
             rRingMap := #[7, 8, 9], rIntMap := #[4, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (4, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (4, 3), (5, 2)] } }
theorem emb_286 : checkWordEmbed dict74 word_286 cf_286 = true := by native_decide
def ms_286 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(1, 2)], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_286 : checkMarkedWordEmbed dict74 word_286 ms_286 [(0, 5)] [(0, 3), (4, 5)] cf_286 = true := by native_decide
theorem red_286 : tangleCReducible dict74 word_286 ms_286 cf_286.r = true := by native_decide
def entry_286 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 286 dict74 word_286 ms_286 cf_286 [(0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_286 memb_286 red_286 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_299 : DCheck18.Conf :=
  { name := "496.22803", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[5, 6, 7], #[7], #[9, 10], #[0, 12, 13], #[3, 4, 5], #[7, 8, 9], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4], #[4, 5]] }
def word_299 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (4, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1], #[0], #[0], #[1, 2, 3]], mBotMaps := #[#[9], #[7, 8, 9], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3, 7], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (5, 2), (2, 3), (0, 2)] } }
theorem emb_299 : checkWordEmbed dict74 word_299 cf_299 = true := by native_decide
def ms_299 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_299 : checkMarkedWordEmbed dict74 word_299 ms_299 [] [(0, 3)] cf_299 = true := by native_decide
theorem red_299 : tangleCReducible dict74 word_299 ms_299 cf_299.r = true := by native_decide
def entry_299 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 299 dict74 word_299 ms_299 cf_299 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_299 memb_299 red_299 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_313 : DCheck18.Conf :=
  { name := "184.3701176", r := 14, m := 11,
    ringAdj := #[#[0], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[1, 2], #[2, 3, 4], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 4, 8], #[0, 3, 5], #[0, 4, 6, 9], #[0, 5, 9, 10], #[1, 2, 8], #[2, 3, 7], #[5, 6, 10], #[6, 9]] }
def word_313 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, true), (0, false), (0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[6, 9, 10],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[8, 9], #[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[6, 9, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3]],
             rRingMap := #[0, 1, 2, 3, 4], rIntMap := #[0, 3, 2, 8, 1, 7],
             polePairs := #[(6, 9), (6, 5), (0, 5), (0, 4), (0, 3)], owner := #[(2, 2), (5, 4), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 5), (5, 3), (0, 1), (0, 2)] } }
theorem emb_313 : checkWordEmbed dict74 word_313 cf_313 = true := by native_decide
theorem red_313 : tangleDReducible dict74 word_313 cf_313.r = true := by native_decide
def entry_313 : TangleDEntry :=
  mkLinearDEntry 313 dict74 word_313 cf_313 dict74_valid emb_313 red_313
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_333 : DCheck18.Conf :=
  { name := "7562.126", r := 11, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_333 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[7, 6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_333 : checkWordEmbed dict74 word_333 cf_333 = true := by native_decide
def ms_333 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_333 : checkMarkedWordEmbed dict74 word_333 ms_333 [] [(0, 3)] cf_333 = true := by native_decide
theorem red_333 : tangleCReducible dict74 word_333 ms_333 cf_333.r = true := by native_decide
def entry_333 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 333 dict74 word_333 ms_333 cf_333 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      dict74_valid emb_333 memb_333 red_333 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_351 : DCheck18.Conf :=
  { name := "7323.1306806", r := 12, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_351 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(15, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1, 2, 3]], mBotMaps := #[#[5, 6, 7]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[3, 4, 7],
             polePairs := #[(6, 5), (3, 4)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_351 : checkWordEmbed dict74 word_351 cf_351 = true := by native_decide
theorem red_351 : tangleDReducible dict74 word_351 cf_351.r = true := by native_decide
def entry_351 : TangleDEntry :=
  mkLinearDEntry 351 dict74 word_351 cf_351 dict74_valid emb_351 red_351
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_362 : DCheck18.Conf :=
  { name := "7328.364", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_362 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 10, 9, 8, 7, 6], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_362 : checkWordEmbed dict74 word_362 cf_362 = true := by native_decide
theorem red_362 : tangleDReducible dict74 word_362 cf_362.r = true := by native_decide
def entry_362 : TangleDEntry :=
  mkLinearDEntry 362 dict74 word_362 cf_362 dict74_valid emb_362 red_362
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_365 : DCheck18.Conf :=
  { name := "7562.22082", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_365 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[7], #[6, 7], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_365 : checkWordEmbed dict74 word_365 cf_365 = true := by native_decide
def ms_365 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_365 : checkMarkedWordEmbed dict74 word_365 ms_365 [] [(0, 3)] cf_365 = true := by native_decide
theorem red_365 : tangleCReducible dict74 word_365 ms_365 cf_365.r = true := by native_decide
def entry_365 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 365 dict74 word_365 ms_365 cf_365 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_365 memb_365 red_365 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_384 : DCheck18.Conf :=
  { name := "7562.25862", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_384 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (1, true), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[7, 6, 8],
             mTopMaps := #[#[8, 7], #[7], #[7, 6], #[6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[1, 0], #[0], #[0], #[0]], mIntMaps := #[#[6, 7, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(7, 6), (5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_384 : checkWordEmbed dict74 word_384 cf_384 = true := by native_decide
def ms_384 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_384 : checkMarkedWordEmbed dict74 word_384 ms_384 [] [(0, 3)] cf_384 = true := by native_decide
theorem red_384 : tangleCReducible dict74 word_384 ms_384 cf_384.r = true := by native_decide
def entry_384 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 384 dict74 word_384 ms_384 cf_384 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_384 memb_384 red_384 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_391 : DCheck18.Conf :=
  { name := "11046.1307280", r := 12, m := 11,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[], #[0, 10, 11], #[1, 2], #[2, 3, 4], #[8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 8], #[0, 5, 9], #[0, 4, 6, 9, 10], #[0, 5, 10], #[1, 2, 8], #[2, 3, 7], #[4, 5, 10], #[5, 6, 9]] }
def bword_391 : BowtieWordSpec :=
  { rIdx1 := 3, tau1 := false, rIdx2 := 9, tau2 := false,
    rRingMap1 := #[0, 1, 2, 3, 4, 5, 6], rIntMap1 := #[0, 0, 0, 1, 2, 3, 7, 8],
    rRingMap2 := #[0, 11, 10, 9, 8, 7, 6], rIntMap2 := #[0, 0, 0, 6, 5, 4, 10, 9],
    pinchGlobal := 0, owner := #[(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 4), (1, 3), (0, 6), (0, 7), (1, 7), (1, 6)] }
theorem emb_391 : checkBowtieEmbed dict74 bword_391 cf_391 = true := by native_decide
theorem red_391 : bowtieDReducible dict74 bword_391 cf_391.r = true := by native_decide
def entry_391 : TangleDEntry :=
  mkBowtieDEntry 391 dict74 bword_391 cf_391 dict74_valid emb_391 red_391
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_415 : DCheck18.Conf :=
  { name := "7322.1028", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_415 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[6], #[8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_415 : checkWordEmbed dict74 word_415 cf_415 = true := by native_decide
theorem red_415 : tangleDReducible dict74 word_415 cf_415.r = true := by native_decide
def entry_415 : TangleDEntry :=
  mkLinearDEntry 415 dict74 word_415 cf_415 dict74_valid emb_415 red_415
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_430 : DCheck18.Conf :=
  { name := "7562.8402", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_430 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[7], #[7, 6], #[6, 5], #[5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_430 : checkWordEmbed dict74 word_430 cf_430 = true := by native_decide
def ms_430 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_430 : checkMarkedWordEmbed dict74 word_430 ms_430 [] [(0, 3)] cf_430 = true := by native_decide
theorem red_430 : tangleCReducible dict74 word_430 ms_430 cf_430.r = true := by native_decide
def entry_430 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 430 dict74 word_430 ms_430 cf_430 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_430 memb_430 red_430 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_445 : DCheck18.Conf :=
  { name := "7322.22806", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_445 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 12, 11]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[9, 8, 7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[6, 5, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_445 : checkWordEmbed dict74 word_445 cf_445 = true := by native_decide
def ms_445 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_445 : checkMarkedWordEmbed dict74 word_445 ms_445 [] [(0, 6)] cf_445 = true := by native_decide
theorem red_445 : tangleCReducible dict74 word_445 ms_445 cf_445.r = true := by native_decide
def entry_445 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 445 dict74 word_445 ms_445 cf_445 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_445 memb_445 red_445 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_460 : DCheck18.Conf :=
  { name := "7566.8402", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[8, 9, 10], #[0, 12], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_460 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[8], #[8, 7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_460 : checkWordEmbed dict74 word_460 cf_460 = true := by native_decide
def ms_460 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_460 : checkMarkedWordEmbed dict74 word_460 ms_460 [] [(0, 4)] cf_460 = true := by native_decide
theorem red_460 : tangleCReducible dict74 word_460 ms_460 cf_460.r = true := by native_decide
def entry_460 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 460 dict74 word_460 ms_460 cf_460 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_460 memb_460 red_460 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_464 : DCheck18.Conf :=
  { name := "7684.136", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[], #[8, 9, 10], #[0, 10, 11], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7], #[0, 4], #[2, 3, 7], #[3, 4, 6]] }
def word_464 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(6, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[10, 9, 8, 7, 6, 5]], mIntMaps := #[#[0, 2, 4, 3, 6, 7]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 3), (1, 2), (2, 2), (1, 4), (1, 5)] } }
theorem emb_464 : checkWordEmbed dict74 word_464 cf_464 = true := by native_decide
def ms_464 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_464 : checkMarkedWordEmbed dict74 word_464 ms_464 [] [(0, 1)] cf_464 = true := by native_decide
theorem red_464 : tangleCReducible dict74 word_464 ms_464 cf_464.r = true := by native_decide
def entry_464 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 464 dict74 word_464 ms_464 cf_464 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_464 memb_464 red_464 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_476 : DCheck18.Conf :=
  { name := "7568.7396", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[8, 9, 10], #[10], #[0, 12], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_476 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, true), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8, 9, 10], #[10], #[10]], mBotMaps := #[#[0], #[0], #[0], #[12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2)] } }
theorem emb_476 : checkWordEmbed dict74 word_476 cf_476 = true := by native_decide
def ms_476 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_476 : checkMarkedWordEmbed dict74 word_476 ms_476 [] [(0, 3), (0, 5)] cf_476 = true := by native_decide
theorem red_476 : tangleCReducible dict74 word_476 ms_476 cf_476.r = true := by native_decide
def entry_476 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 476 dict74 word_476 ms_476 cf_476 [] [(0, 3), (0, 5)] [0, 1, 2, 0, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_476 memb_476 red_476 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_486 : DCheck18.Conf :=
  { name := "7328.460817", r := 14, m := 10,
    ringAdj := #[#[0, 9], #[0, 1, 2], #[2, 3], #[3, 4], #[7, 8, 9], #[9, 10, 11], #[0, 13], #[4, 5], #[11, 12, 13], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7, 9], #[0, 6, 8], #[0, 5, 8], #[3, 4, 9], #[5, 6], #[4, 7]] }
def word_486 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(33, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[9, 8, 7], #[7]], mBotMaps := #[#[4, 3, 2, 1, 0], #[5, 4]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1], #[4, 3, 7]],
             rRingMap := #[7, 6, 5], rIntMap := #[4, 7, 9],
             polePairs := #[(5, 6), (4, 3), (4, 7)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_486 : checkWordEmbed dict74 word_486 cf_486 = true := by native_decide
theorem red_486 : tangleDReducible dict74 word_486 cf_486.r = true := by native_decide
def entry_486 : TangleDEntry :=
  mkLinearDEntry 486 dict74 word_486 cf_486 dict74_valid emb_486 red_486
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_501 : DCheck18.Conf :=
  { name := "7562.23342", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 12, 13], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7, 8], #[0, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_501 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[7, 8], #[7], #[7]], mBotMaps := #[#[0], #[0], #[0], #[12, 13, 0], #[10, 11, 12]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6], #[5, 6, 7]],
             rRingMap := #[8, 9, 10], rIntMap := #[5, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6), (5, 7)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_501 : checkWordEmbed dict74 word_501 cf_501 = true := by native_decide
def ms_501 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_501 : checkMarkedWordEmbed dict74 word_501 ms_501 [] [(0, 3)] cf_501 = true := by native_decide
theorem red_501 : tangleCReducible dict74 word_501 ms_501 cf_501.r = true := by native_decide
def entry_501 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 501 dict74 word_501 ms_501 cf_501 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_501 memb_501 red_501 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_521 : DCheck18.Conf :=
  { name := "8402.140", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8], #[8, 9, 10], #[0, 12], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_521 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8], #[8], #[8]], mBotMaps := #[#[2, 1, 0], #[0], #[6, 5, 4, 3, 2]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[8, 7, 6], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 0), (0, 1), (4, 2), (0, 2)] } }
theorem emb_521 : checkWordEmbed dict74 word_521 cf_521 = true := by native_decide
def ms_521 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_521 : checkMarkedWordEmbed dict74 word_521 ms_521 [] [(0, 3)] cf_521 = true := by native_decide
theorem red_521 : tangleCReducible dict74 word_521 ms_521 cf_521.r = true := by native_decide
def entry_521 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 521 dict74 word_521 ms_521 cf_521 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_521 memb_521 red_521 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_533 : DCheck18.Conf :=
  { name := "222.22802", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[8], #[8, 9, 10], #[0, 12, 13], #[2, 3, 4], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2], #[2, 3], #[4, 5]] }
def word_533 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (2, true), (3, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 8],
             mTopMaps := #[#[8], #[8], #[8, 7, 6, 5, 4], #[4]], mBotMaps := #[#[1, 0], #[0], #[0], #[2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 7], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (5, 2), (3, 3), (0, 2)] } }
theorem emb_533 : checkWordEmbed dict74 word_533 cf_533 = true := by native_decide
def ms_533 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(3, 2)], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2), (2, 3)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_533 : checkMarkedWordEmbed dict74 word_533 ms_533 [(5, 2)] [(0, 2), (2, 7)] cf_533 = true := by native_decide
theorem red_533 : tangleCReducible dict74 word_533 ms_533 cf_533.r = true := by native_decide
def entry_533 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 533 dict74 word_533 ms_533 cf_533 [(5, 2)] [(0, 2), (2, 7)] [0, 1, 0, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_533 memb_533 red_533 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_550 : DCheck18.Conf :=
  { name := "8823.1024", r := 13, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[], #[], #[0, 11, 12], #[6, 7, 8], #[8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[2, 3, 7], #[3, 4, 6, 8], #[4, 5, 7, 9], #[5, 8]] }
def word_550 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(34, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 8, 9],
             mTopMaps := #[#[0, 1, 2]], mBotMaps := #[#[4, 5, 6, 7, 8]], mIntMaps := #[#[5, 8, 0, 2, 4, 7, 3, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 8), (0, 2)], owner := #[(1, 2), (2, 2), (1, 3), (1, 6), (1, 4), (0, 0), (1, 7), (1, 5), (0, 1), (0, 2)] } }
theorem emb_550 : checkWordEmbed dict74 word_550 cf_550 = true := by native_decide
def ms_550 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(2, 6)]],
    rEqR := [], rEqI := [] }
theorem memb_550 : checkMarkedWordEmbed dict74 word_550 ms_550 [] [(0, 3)] cf_550 = true := by native_decide
theorem red_550 : tangleCReducible dict74 word_550 ms_550 cf_550.r = true := by native_decide
def entry_550 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 550 dict74 word_550 ms_550 cf_550 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_550 memb_550 red_550 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_561 : DCheck18.Conf :=
  { name := "7564.159", r := 14, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[10, 11, 12], #[0, 12, 13], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4], #[3, 4, 7], #[4, 6]] }
def word_561 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (3, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 12], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[10], #[12, 13, 0, 1, 2], #[0]], mBotMaps := #[#[6], #[6], #[4, 5, 6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (2, 3), (0, 1), (0, 2)] } }
theorem emb_561 : checkWordEmbed dict74 word_561 cf_561 = true := by native_decide
def ms_561 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_561 : checkMarkedWordEmbed dict74 word_561 ms_561 [] [(0, 3)] cf_561 = true := by native_decide
theorem red_561 : tangleCReducible dict74 word_561 ms_561 cf_561.r = true := by native_decide
def entry_561 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 561 dict74 word_561 ms_561 cf_561 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_561 memb_561 red_561 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_570 : DCheck18.Conf :=
  { name := "439326.122", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_570 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_570 : checkWordEmbed dict74 word_570 cf_570 = true := by native_decide
theorem red_570 : tangleDReducible dict74 word_570 cf_570.r = true := by native_decide
def entry_570 : TangleDEntry :=
  mkLinearDEntry 570 dict74 word_570 cf_570 dict74_valid emb_570 red_570
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_572 : DCheck18.Conf :=
  { name := "439322.1306802", r := 12, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4], #[0, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_572 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 13, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[7, 6, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[7, 6, 0, 1, 2, 3, 4, 5],
             polePairs := #[(7, 6)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (0, 1), (0, 0), (0, 2)] } }
theorem emb_572 : checkWordEmbed dict74 word_572 cf_572 = true := by native_decide
theorem red_572 : tangleDReducible dict74 word_572 cf_572.r = true := by native_decide
def entry_572 : TangleDEntry :=
  mkLinearDEntry 572 dict74 word_572 cf_572 dict74_valid emb_572 red_572
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_592 : DCheck18.Conf :=
  { name := "454086.123", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[9, 10], #[10], #[0, 12], #[7, 8, 9], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_592 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (8, false), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 12]], mBotMaps := #[#[7, 6], #[10, 9, 8, 7], #[10], #[10]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[6, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2)] } }
theorem emb_592 : checkWordEmbed dict74 word_592 cf_592 = true := by native_decide
def ms_592 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_592 : checkMarkedWordEmbed dict74 word_592 ms_592 [] [(2, 3)] cf_592 = true := by native_decide
theorem red_592 : tangleCReducible dict74 word_592 ms_592 cf_592.r = true := by native_decide
def entry_592 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 592 dict74 word_592 ms_592 cf_592 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_592 memb_592 red_592 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_597 : DCheck18.Conf :=
  { name := "439322.140", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_597 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 11]], mBotMaps := #[#[6, 5], #[7, 6], #[9, 8, 7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[6, 5, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_597 : checkWordEmbed dict74 word_597 cf_597 = true := by native_decide
theorem red_597 : tangleDReducible dict74 word_597 cf_597.r = true := by native_decide
def entry_597 : TangleDEntry :=
  mkLinearDEntry 597 dict74 word_597 cf_597 dict74_valid emb_597 red_597
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_616 : DCheck18.Conf :=
  { name := "453747.123", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[], #[0, 12], #[9, 10, 11], #[11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_616 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[7, 6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 12, 11, 10, 9], rIntMap := #[0, 4, 5, 7, 6, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 4), (3, 3), (3, 5)] } }
theorem emb_616 : checkWordEmbed dict74 word_616 cf_616 = true := by native_decide
def ms_616 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_616 : checkMarkedWordEmbed dict74 word_616 ms_616 [] [(0, 3)] cf_616 = true := by native_decide
theorem red_616 : tangleCReducible dict74 word_616 ms_616 cf_616.r = true := by native_decide
def entry_616 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 616 dict74 word_616 ms_616 cf_616 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_616 memb_616 red_616 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def batch08_D_586 : List TangleDEntry := [entry_1, entry_6, entry_17, entry_29, entry_71, entry_84, entry_86, entry_110, entry_156, entry_273, entry_313, entry_351, entry_362, entry_391, entry_415, entry_486, entry_570, entry_572, entry_597]
def batch08_C_586 : List TangleCEntry := []
def batch08_CF_586 : List TangleCEntryF := [entry_51, entry_124, entry_143, entry_159, entry_179, entry_192, entry_209, entry_221, entry_236, entry_244, entry_286, entry_299, entry_333, entry_365, entry_384, entry_430, entry_445, entry_460, entry_464, entry_476, entry_501, entry_521, entry_533, entry_550, entry_561, entry_592, entry_616]
def batch08_CM_586 : List TangleCEntryM := [entry_65, entry_127, entry_258]

def batch08_D_585 : List TangleDEntry := [entry_1, entry_6, entry_17, entry_29, entry_71, entry_84, entry_86, entry_110, entry_156, entry_273, entry_313, entry_351, entry_362, entry_391, entry_415, entry_486, entry_570, entry_572, entry_597]
def batch08_C_585 : List TangleCEntry := []
def batch08_CF_585 : List TangleCEntryF := [entry_51, entry_124, entry_143, entry_159, entry_179, entry_192, entry_209, entry_221, entry_236, entry_244, entry_286, entry_299, entry_333, entry_365, entry_384, entry_430, entry_445, entry_460, entry_464, entry_476, entry_501, entry_521, entry_533, entry_550, entry_561, entry_592, entry_616]
def batch08_CM_585 : List TangleCEntryM := [entry_65, entry_127, entry_258]

end TangleCerts
