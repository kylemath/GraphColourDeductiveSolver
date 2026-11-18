import TangleTables74

/-! # TangleBatch03: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_2 : DCheck18.Conf :=
  { name := "3.442802", r := 8, m := 7,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[0, 7], #[1, 2, 3], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_2 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(13, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[4, 5]], mBotMaps := #[#[7, 0]], mIntMaps := #[#[2, 1, 3, 4, 0]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 1), (3, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_2 : checkWordEmbed dict74 word_2 cf_2 = true := by native_decide
theorem red_2 : tangleDReducible dict74 word_2 cf_2.r = true := by native_decide
def entry_2 : TangleDEntry :=
  mkLinearDEntry 2 dict74 word_2 cf_2 dict74_valid emb_2 red_2
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_12 : DCheck18.Conf :=
  { name := "2.22086", r := 10, m := 6,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_12 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[5]], mBotMaps := #[#[0], #[8, 9, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 4, 5],
             polePairs := #[(2, 0), (3, 0), (3, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2)] } }
theorem emb_12 : checkWordEmbed dict74 word_12 cf_12 = true := by native_decide
theorem red_12 : tangleDReducible dict74 word_12 cf_12.r = true := by native_decide
def entry_12 : TangleDEntry :=
  mkLinearDEntry 12 dict74 word_12 cf_12 dict74_valid emb_12 red_12
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_21 : DCheck18.Conf :=
  { name := "2.1551966", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_21 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[6], #[7, 8, 9]], mBotMaps := #[#[0], #[0], #[11, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[6, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (6, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_21 : checkWordEmbed dict74 word_21 cf_21 = true := by native_decide
theorem red_21 : tangleDReducible dict74 word_21 cf_21.r = true := by native_decide
def entry_21 : TangleDEntry :=
  mkLinearDEntry 21 dict74 word_21 cf_21 dict74_valid emb_21 red_21
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_36 : DCheck18.Conf :=
  { name := "128.126", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8], #[0, 8, 9], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3, 5], #[0, 2, 4, 5], #[0, 3], #[2, 3]] }
def word_36 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(8, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[8, 7, 6, 5]], mIntMaps := #[#[0, 2, 3, 5]],
             rRingMap := #[0, 9, 8], rIntMap := #[0, 3, 4],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (1, 3)] } }
theorem emb_36 : checkWordEmbed dict74 word_36 cf_36 = true := by native_decide
theorem red_36 : tangleDReducible dict74 word_36 cf_36.r = true := by native_decide
def entry_36 : TangleDEntry :=
  mkLinearDEntry 36 dict74 word_36 cf_36 dict74_valid emb_36 red_36
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_43 : DCheck18.Conf :=
  { name := "128.442806", r := 11, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 10], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_43 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(12, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7, 6, 5]], mBotMaps := #[#[3, 2, 1, 0]], mIntMaps := #[#[4, 5, 3, 2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (3, 2)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_43 : checkWordEmbed dict74 word_43 cf_43 = true := by native_decide
theorem red_43 : tangleDReducible dict74 word_43 cf_43.r = true := by native_decide
def entry_43 : TangleDEntry :=
  mkLinearDEntry 43 dict74 word_43 cf_43 dict74_valid emb_43 red_43
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_58 : DCheck18.Conf :=
  { name := "126.453962", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_58 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[5, 6, 7], #[7, 8, 9]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[9, 10, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_58 : checkWordEmbed dict74 word_58 cf_58 = true := by native_decide
theorem red_58 : tangleDReducible dict74 word_58 cf_58.r = true := by native_decide
def entry_58 : TangleDEntry :=
  mkLinearDEntry 58 dict74 word_58 cf_58 dict74_valid emb_58 red_58
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_75 : DCheck18.Conf :=
  { name := "126.453966", r := 12, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_75 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[8, 9, 10]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[10, 11, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_75 : checkWordEmbed dict74 word_75 cf_75 = true := by native_decide
theorem red_75 : tangleDReducible dict74 word_75 cf_75.r = true := by native_decide
def entry_75 : TangleDEntry :=
  mkLinearDEntry 75 dict74 word_75 cf_75 dict74_valid emb_75 red_75
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_97 : DCheck18.Conf :=
  { name := "2.209109966", r := 12, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7], #[5, 6]] }
def word_97 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 4, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 4), (1, 5), (1, 6), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_97 : checkWordEmbed dict74 word_97 cf_97 = true := by native_decide
theorem red_97 : tangleDReducible dict74 word_97 cf_97.r = true := by native_decide
def entry_97 : TangleDEntry :=
  mkLinearDEntry 97 dict74 word_97 cf_97 dict74_valid emb_97 red_97
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_102 : DCheck18.Conf :=
  { name := "126.1325166", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_102 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[8, 9], #[8]], mBotMaps := #[#[0], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_102 : checkWordEmbed dict74 word_102 cf_102 = true := by native_decide
def ms_102 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_102 : checkMarkedWordEmbed dict74 word_102 ms_102 [] [(0, 5)] cf_102 = true := by native_decide
theorem red_102 : tangleCReducible dict74 word_102 ms_102 cf_102.r = true := by native_decide
def entry_102 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 102 dict74 word_102 ms_102 cf_102 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_102 memb_102 red_102 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_119 : DCheck18.Conf :=
  { name := "122.1028", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_119 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 10, 9], #[0]], mBotMaps := #[#[6, 5], #[5], #[7, 6]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[9, 8, 7], rIntMap := #[4, 5, 6],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_119 : checkWordEmbed dict74 word_119 cf_119 = true := by native_decide
theorem red_119 : tangleDReducible dict74 word_119 cf_119.r = true := by native_decide
def entry_119 : TangleDEntry :=
  mkLinearDEntry 119 dict74 word_119 cf_119 dict74_valid emb_119 red_119
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_138 : DCheck18.Conf :=
  { name := "122.22806", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_138 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_138 : checkWordEmbed dict74 word_138 cf_138 = true := by native_decide
def ms_138 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_138 : checkMarkedWordEmbed dict74 word_138 ms_138 [] [(0, 5)] cf_138 = true := by native_decide
theorem red_138 : tangleCReducible dict74 word_138 ms_138 cf_138.r = true := by native_decide
def entry_138 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 138 dict74 word_138 ms_138 cf_138 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_138 memb_138 red_138 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_150 : DCheck18.Conf :=
  { name := "126.504126", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_150 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[7, 8, 9], #[7]], mBotMaps := #[#[0], #[0], #[0], #[11, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_150 : checkWordEmbed dict74 word_150 cf_150 = true := by native_decide
theorem red_150 : tangleDReducible dict74 word_150 cf_150.r = true := by native_decide
def entry_150 : TangleDEntry :=
  mkLinearDEntry 150 dict74 word_150 cf_150 dict74_valid emb_150 red_150
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_168 : DCheck18.Conf :=
  { name := "200.1324802", r := 13, m := 9,
    ringAdj := #[#[0, 7], #[0, 1], #[3, 4], #[6, 7], #[7, 8, 9], #[0, 11, 12], #[1, 2, 3], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2], #[2, 3], #[4, 5]] }
def word_168 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(19, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[3]], mBotMaps := #[#[6, 7, 8, 9, 10, 11, 12, 0]], mIntMaps := #[#[2, 1, 3, 0, 4, 5, 8]],
             rRingMap := #[4, 5, 6], rIntMap := #[2, 3, 7],
             polePairs := #[(2, 1), (2, 3)], owner := #[(1, 3), (0, 1), (0, 0), (1, 2), (1, 4), (1, 5), (0, 2), (2, 2), (1, 6)] } }
theorem emb_168 : checkWordEmbed dict74 word_168 cf_168 = true := by native_decide
def ms_168 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[(1, 4), (3, 4), (5, 5), (7, 5)]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_168 : checkMarkedWordEmbed dict74 word_168 ms_168 [(0, 5), (7, 4), (9, 4), (11, 5)] [] cf_168 = true := by native_decide
theorem red_168 : tangleCReducible dict74 word_168 ms_168 cf_168.r = true := by native_decide
def entry_168 : TangleCEntryM :=
  mkLinearCEntryM 168 dict74 word_168 ms_168 cf_168 [(0, 5), (7, 4), (9, 4), (11, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 14, 4, 15, 4, 16, 5, 17]
    dict74_valid emb_168 memb_168 red_168 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_176 : DCheck18.Conf :=
  { name := "197.1307280", r := 12, m := 10,
    ringAdj := #[#[0, 6], #[0, 1], #[4, 5, 6], #[6, 7, 8], #[], #[0, 10, 11], #[1, 2], #[8, 9], #[9, 10], #[2, 3, 4]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6, 9], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2, 9], #[3, 4, 8], #[4, 5, 7], #[2, 6]] }
def word_176 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 9, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 6, 9],
             mTopMaps := #[#[4]], mBotMaps := #[#[0, 1]], mIntMaps := #[#[2, 6, 1]],
             rRingMap := #[6, 7, 8, 9, 10, 11, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 8],
             polePairs := #[(2, 6), (2, 1)], owner := #[(2, 2), (1, 2), (0, 0), (2, 3), (2, 4), (2, 5), (0, 1), (2, 6), (2, 7), (0, 2)] } }
theorem emb_176 : checkWordEmbed dict74 word_176 cf_176 = true := by native_decide
theorem red_176 : tangleDReducible dict74 word_176 cf_176.r = true := by native_decide
def entry_176 : TangleDEntry :=
  mkLinearDEntry 176 dict74 word_176 cf_176 dict74_valid emb_176 red_176
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_187 : DCheck18.Conf :=
  { name := "126.61686", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_187 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_187 : checkWordEmbed dict74 word_187 cf_187 = true := by native_decide
def ms_187 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_187 : checkMarkedWordEmbed dict74 word_187 ms_187 [] [(0, 3)] cf_187 = true := by native_decide
theorem red_187 : tangleCReducible dict74 word_187 ms_187 cf_187.r = true := by native_decide
def entry_187 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 187 dict74 word_187 ms_187 cf_187 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_187 memb_187 red_187 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_200 : DCheck18.Conf :=
  { name := "496.428", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9], #[0, 12], #[4, 5, 6], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_200 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3, 4]], mBotMaps := #[#[8, 9], #[8], #[6, 7, 8], #[6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_200 : checkWordEmbed dict74 word_200 cf_200 = true := by native_decide
def ms_200 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(2, 2)], [], [(0, 1)]], mEqB := #[[(0, 2)], [(0, 0)], [(2, 1)], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_200 : checkMarkedWordEmbed dict74 word_200 ms_200 [(2, 0), (8, 3)] [(0, 2), (3, 4)] cf_200 = true := by native_decide
theorem red_200 : tangleCReducible dict74 word_200 ms_200 cf_200.r = true := by native_decide
def entry_200 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 200 dict74 word_200 ms_200 cf_200 [(2, 0), (8, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 2, 13, 14, 15, 16]
      dict74_valid emb_200 memb_200 red_200 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_212 : DCheck18.Conf :=
  { name := "124.1310477", r := 14, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8], #[0, 12, 13], #[2, 3, 4], #[8, 9, 10], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 9], #[0, 5, 7, 8], #[0, 4, 8], #[2, 3, 9], #[4, 8], #[4, 5, 7], #[3, 6]] }
def word_212 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (7, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12], lIntMap := #[8, 4, 7],
             mTopMaps := #[#[12, 13, 0], #[0, 1, 2], #[2, 3, 4]], mBotMaps := #[#[8], #[6, 7, 8], #[6]], mIntMaps := #[#[4, 8, 5], #[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 9],
             polePairs := #[(8, 4), (5, 4), (2, 3), (6, 3)], owner := #[(2, 4), (2, 5), (2, 2), (2, 3), (0, 1), (1, 2), (3, 2), (0, 2), (0, 0), (4, 2)] } }
theorem emb_212 : checkWordEmbed dict74 word_212 cf_212 = true := by native_decide
def ms_212 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_212 : checkMarkedWordEmbed dict74 word_212 ms_212 [] [(0, 1)] cf_212 = true := by native_decide
theorem red_212 : tangleCReducible dict74 word_212 ms_212 cf_212.r = true := by native_decide
def entry_212 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 212 dict74 word_212 ms_212 cf_212 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_212 memb_212 red_212 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_230 : DCheck18.Conf :=
  { name := "186.61866", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[2, 3, 4], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_230 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[5, 6, 7], #[7, 8], #[7], #[8, 9, 10]], mBotMaps := #[#[0, 1], #[0], #[0], #[12, 13, 0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[10, 11, 12], rIntMap := #[7, 5, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5), (7, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_230 : checkWordEmbed dict74 word_230 cf_230 = true := by native_decide
def ms_230 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_230 : checkMarkedWordEmbed dict74 word_230 ms_230 [] [(2, 3)] cf_230 = true := by native_decide
theorem red_230 : tangleCReducible dict74 word_230 ms_230 cf_230.r = true := by native_decide
def entry_230 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 230 dict74 word_230 ms_230 cf_230 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_230 memb_230 red_230 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_241 : DCheck18.Conf :=
  { name := "0.262728122", r := 11, m := 8,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[5, 6, 7], #[7, 8, 9], #[3, 4, 5], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 1, 4, 7], #[3, 4], #[1, 5]] }
def word_241 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(20, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2, 1], lIntMap := #[3, 4, 6],
             mTopMaps := #[#[1, 0]], mBotMaps := #[#[9, 8, 7]], mIntMaps := #[#[3, 4, 1, 5, 0, 2]],
             rRingMap := #[0, 10, 9], rIntMap := #[1, 5, 7],
             polePairs := #[(3, 4), (1, 5)], owner := #[(1, 4), (1, 2), (1, 5), (0, 0), (0, 1), (1, 3), (0, 2), (2, 2)] } }
theorem emb_241 : checkWordEmbed dict74 word_241 cf_241 = true := by native_decide
def ms_241 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_241 : checkMarkedWordEmbed dict74 word_241 ms_241 [] [(0, 1)] cf_241 = true := by native_decide
theorem red_241 : tangleCReducible dict74 word_241 ms_241 cf_241.r = true := by native_decide
def entry_241 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 241 dict74 word_241 ms_241 cf_241 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_241 memb_241 red_241 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_252 : DCheck18.Conf :=
  { name := "122.22820", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[8, 9], #[0, 11, 12], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_252 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1], #[0], #[0]], mBotMaps := #[#[8], #[4, 5, 6, 7, 8], #[3, 4]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (2, 3), (0, 2)] } }
theorem emb_252 : checkWordEmbed dict74 word_252 cf_252 = true := by native_decide
def ms_252 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_252 : checkMarkedWordEmbed dict74 word_252 ms_252 [] [(0, 4)] cf_252 = true := by native_decide
theorem red_252 : tangleCReducible dict74 word_252 ms_252 cf_252.r = true := by native_decide
def entry_252 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 252 dict74 word_252 ms_252 cf_252 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_252 memb_252 red_252 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_267 : DCheck18.Conf :=
  { name := "126.12842", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[0], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 8], #[0, 4, 6, 7], #[4, 5, 7, 8], #[5, 6], #[4, 6]] }
def word_267 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[6], #[6]], mBotMaps := #[#[0], #[0], #[0], #[9, 10, 11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6, 7]],
             rRingMap := #[7, 8, 9], rIntMap := #[4, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (4, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (4, 3), (5, 2)] } }
theorem emb_267 : checkWordEmbed dict74 word_267 cf_267 = true := by native_decide
def ms_267 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_267 : checkMarkedWordEmbed dict74 word_267 ms_267 [] [(0, 5)] cf_267 = true := by native_decide
theorem red_267 : tangleCReducible dict74 word_267 ms_267 cf_267.r = true := by native_decide
def entry_267 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 267 dict74 word_267 ms_267 cf_267 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_267 memb_267 red_267 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_279 : DCheck18.Conf :=
  { name := "197.504480", r := 14, m := 10,
    ringAdj := #[#[0, 6], #[0, 1], #[4, 5, 6], #[6, 7, 8], #[10, 11], #[0, 13], #[1, 2], #[8, 9, 10], #[11, 12, 13], #[2, 3, 4]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6, 9], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2, 9], #[3, 4], #[4, 5], #[2, 6]] }
def word_279 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (17, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 6, 9],
             mTopMaps := #[#[4], #[6, 7, 8]], mBotMaps := #[#[0, 1], #[10, 11, 12, 13, 0]], mIntMaps := #[#[2, 6, 1], #[2, 1, 3, 4, 0, 5, 8]],
             rRingMap := #[8, 9, 10], rIntMap := #[3, 4, 7],
             polePairs := #[(2, 6), (2, 1), (3, 4)], owner := #[(2, 4), (1, 2), (0, 0), (2, 2), (2, 3), (2, 5), (0, 1), (3, 2), (2, 6), (0, 2)] } }
theorem emb_279 : checkWordEmbed dict74 word_279 cf_279 = true := by native_decide
theorem red_279 : tangleDReducible dict74 word_279 cf_279.r = true := by native_decide
def entry_279 : TangleDEntry :=
  mkLinearDEntry 279 dict74 word_279 cf_279 dict74_valid emb_279 red_279
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_293 : DCheck18.Conf :=
  { name := "196.1091", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 13], #[3, 4, 5], #[8, 9, 10], #[10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_293 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 13, 0], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[0], #[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[8, 9, 10], #[7, 8], #[7], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 7, 6], #[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 7), (4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(3, 2), (5, 2), (4, 2), (2, 2), (0, 0), (6, 2), (1, 2), (0, 1), (0, 2)] } }
theorem emb_293 : checkWordEmbed dict74 word_293 cf_293 = true := by native_decide
def ms_293 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [(0, 2)], [(0, 0)], [(2, 1)], []], mEqI := #[[], [(1, 2)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_293 : checkMarkedWordEmbed dict74 word_293 ms_293 [(7, 3)] [(0, 3), (3, 6)] cf_293 = true := by native_decide
theorem red_293 : tangleCReducible dict74 word_293 ms_293 cf_293.r = true := by native_decide
def entry_293 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 293 dict74 word_293 ms_293 cf_293 [(7, 3)] [(0, 3), (3, 6)] [0, 1, 2, 0, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_293 memb_293 red_293 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_308 : DCheck18.Conf :=
  { name := "184.1368376", r := 14, m := 10,
    ringAdj := #[#[0], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[1, 2], #[2, 3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 4, 8], #[0, 3, 5], #[0, 4, 6, 9], #[0, 5, 9], #[1, 2, 8], #[2, 3, 7], #[5, 6]] }
def word_308 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (0, true)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 9],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3]],
             rRingMap := #[4, 3, 2, 1, 0], rIntMap := #[0, 3, 2, 8, 1, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0)], owner := #[(1, 2), (4, 4), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (4, 5), (4, 3), (0, 2)] } }
theorem emb_308 : checkWordEmbed dict74 word_308 cf_308 = true := by native_decide
def ms_308 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_308 : checkMarkedWordEmbed dict74 word_308 ms_308 [] [(0, 6)] cf_308 = true := by native_decide
theorem red_308 : tangleCReducible dict74 word_308 ms_308 cf_308.r = true := by native_decide
def entry_308 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 308 dict74 word_308 ms_308 cf_308 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_308 memb_308 red_308 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_322 : DCheck18.Conf :=
  { name := "140.1368963", r := 14, m := 10,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[4, 5], #[5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 5, 8], #[0, 4, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_322 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(9, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[12, 13, 0]], mIntMaps := #[#[0, 2, 4, 3, 7, 8], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 9],
             polePairs := #[(2, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 3), (1, 2), (2, 2), (3, 2), (1, 4), (1, 5), (4, 2)] } }
theorem emb_322 : checkWordEmbed dict74 word_322 cf_322 = true := by native_decide
def ms_322 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 3)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_322 : checkMarkedWordEmbed dict74 word_322 ms_322 [] [(0, 3)] cf_322 = true := by native_decide
theorem red_322 : tangleCReducible dict74 word_322 ms_322 cf_322.r = true := by native_decide
def entry_322 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 322 dict74 word_322 ms_322 cf_322 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_322 memb_322 red_322 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_327 : DCheck18.Conf :=
  { name := "7326.122", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_327 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[7, 6, 5], #[8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 9, 8], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_327 : checkWordEmbed dict74 word_327 cf_327 = true := by native_decide
def ms_327 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_327 : checkMarkedWordEmbed dict74 word_327 ms_327 [(1, 0)] [(0, 3)] cf_327 = true := by native_decide
theorem red_327 : tangleCReducible dict74 word_327 ms_327 cf_327.r = true := by native_decide
def entry_327 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 327 dict74 word_327 ms_327 cf_327 [(1, 0)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13]
      dict74_valid emb_327 memb_327 red_327 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_340 : DCheck18.Conf :=
  { name := "7562.7562", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_340 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[7, 8, 9]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[9, 10, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_340 : checkWordEmbed dict74 word_340 cf_340 = true := by native_decide
def ms_340 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_340 : checkMarkedWordEmbed dict74 word_340 ms_340 [] [(0, 3)] cf_340 = true := by native_decide
theorem red_340 : tangleCReducible dict74 word_340 ms_340 cf_340.r = true := by native_decide
def entry_340 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 340 dict74 word_340 ms_340 cf_340 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_340 memb_340 red_340 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_342 : DCheck18.Conf :=
  { name := "7322.1324802", r := 12, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_342 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 6, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7, 6], lIntMap := #[5, 6, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 6, 0, 4, 3, 2, 1],
             polePairs := #[(5, 6)], owner := #[(1, 2), (1, 6), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_342 : checkWordEmbed dict74 word_342 cf_342 = true := by native_decide
def ms_342 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 0), (6, 1)], rEqI := [] }
theorem memb_342 : checkMarkedWordEmbed dict74 word_342 ms_342 [(0, 6), (6, 5), (8, 5), (10, 6)] [] cf_342 = true := by native_decide
theorem red_342 : tangleCReducible dict74 word_342 ms_342 cf_342.r = true := by native_decide
def entry_342 : TangleCEntryM :=
  mkLinearCEntryM 342 dict74 word_342 ms_342 cf_342 [(0, 6), (6, 5), (8, 5), (10, 6)] [] [0, 1, 2, 3, 4, 5, 6, 7, 6, 8, 9, 10, 11, 12, 5, 13, 5, 14, 6, 15]
    dict74_valid emb_342 memb_342 red_342 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_359 : DCheck18.Conf :=
  { name := "7322.372", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[0, 10, 11], #[8, 9, 10], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_359 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[10, 11, 0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[6], #[6], #[5, 6], #[4, 5]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_359 : checkWordEmbed dict74 word_359 cf_359 = true := by native_decide
theorem red_359 : tangleDReducible dict74 word_359 cf_359.r = true := by native_decide
def entry_359 : TangleDEntry :=
  mkLinearDEntry 359 dict74 word_359 cf_359 dict74_valid emb_359 red_359
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_377 : DCheck18.Conf :=
  { name := "7326.431", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_377 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12], #[0]], mBotMaps := #[#[7, 6, 5], #[8, 7], #[7], #[10, 9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_377 : checkWordEmbed dict74 word_377 cf_377 = true := by native_decide
def ms_377 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_377 : checkMarkedWordEmbed dict74 word_377 ms_377 [] [(3, 4)] cf_377 = true := by native_decide
theorem red_377 : tangleCReducible dict74 word_377 ms_377 cf_377.r = true := by native_decide
def entry_377 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 377 dict74 word_377 ms_377 cf_377 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_377 memb_377 red_377 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_386 : DCheck18.Conf :=
  { name := "11046.368", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[], #[6, 7], #[7, 8], #[0, 10, 11], #[3, 4], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_386 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[7], #[6, 7]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6], rIntMap := #[0, 3, 2, 7, 1, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3)], owner := #[(1, 2), (3, 4), (3, 2), (2, 2), (0, 1), (0, 0), (3, 5), (3, 3), (0, 2)] } }
theorem emb_386 : checkWordEmbed dict74 word_386 cf_386 = true := by native_decide
theorem red_386 : tangleDReducible dict74 word_386 cf_386.r = true := by native_decide
def entry_386 : TangleDEntry :=
  mkLinearDEntry 386 dict74 word_386 cf_386 dict74_valid emb_386 red_386
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_410 : DCheck18.Conf :=
  { name := "7562.140", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_410 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[7], #[7, 6], #[6, 5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_410 : checkWordEmbed dict74 word_410 cf_410 = true := by native_decide
def ms_410 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_410 : checkMarkedWordEmbed dict74 word_410 ms_410 [] [(0, 3)] cf_410 = true := by native_decide
theorem red_410 : tangleCReducible dict74 word_410 ms_410 cf_410.r = true := by native_decide
def entry_410 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 410 dict74 word_410 ms_410 cf_410 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_410 memb_410 red_410 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_422 : DCheck18.Conf :=
  { name := "7340.128", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[9], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_422 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (4, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11]], mBotMaps := #[#[7, 6, 5], #[9, 8, 7], #[9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 6], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (2, 3), (4, 2)] } }
theorem emb_422 : checkWordEmbed dict74 word_422 cf_422 = true := by native_decide
theorem red_422 : tangleDReducible dict74 word_422 cf_422.r = true := by native_decide
def entry_422 : TangleDEntry :=
  mkLinearDEntry 422 dict74 word_422 cf_422 dict74_valid emb_422 red_422
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_424 : DCheck18.Conf :=
  { name := "7347.123", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 10], #[7, 8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_424 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 10, 9, 8, 7], rIntMap := #[0, 3, 4, 6, 5, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 4), (2, 3), (2, 5)] } }
theorem emb_424 : checkWordEmbed dict74 word_424 cf_424 = true := by native_decide
theorem red_424 : tangleDReducible dict74 word_424 cf_424.r = true := by native_decide
def entry_424 : TangleDEntry :=
  mkLinearDEntry 424 dict74 word_424 cf_424 dict74_valid emb_424 red_424
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_437 : DCheck18.Conf :=
  { name := "7326.511202", r := 13, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 12], #[11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7, 8], #[0, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_437 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 10, rTau := true,
    emb := { lRingMap := #[12, 11, 10, 9, 8, 7], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[7]], mBotMaps := #[#[0, 12]], mIntMaps := #[#[5, 7, 6]],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(5, 7), (5, 6)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_437 : checkWordEmbed dict74 word_437 cf_437 = true := by native_decide
def ms_437 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [(2, 3)] }
theorem memb_437 : checkMarkedWordEmbed dict74 word_437 ms_437 [] [(0, 1)] cf_437 = true := by native_decide
theorem red_437 : tangleCReducible dict74 word_437 ms_437 cf_437.r = true := by native_decide
def entry_437 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 437 dict74 word_437 ms_437 cf_437 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_437 memb_437 red_437 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_450 : DCheck18.Conf :=
  { name := "7340.364", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_450 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8, 7], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_450 : checkWordEmbed dict74 word_450 cf_450 = true := by native_decide
theorem red_450 : tangleDReducible dict74 word_450 cf_450.r = true := by native_decide
def entry_450 : TangleDEntry :=
  mkLinearDEntry 450 dict74 word_450 cf_450 dict74_valid emb_450 red_450
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_455 : DCheck18.Conf :=
  { name := "7562.1024", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_455 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_455 : checkWordEmbed dict74 word_455 cf_455 = true := by native_decide
def ms_455 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_455 : checkMarkedWordEmbed dict74 word_455 ms_455 [] [(0, 3)] cf_455 = true := by native_decide
theorem red_455 : tangleCReducible dict74 word_455 ms_455 cf_455.r = true := by native_decide
def entry_455 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 455 dict74 word_455 ms_455 cf_455 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_455 memb_455 red_455 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_470 : DCheck18.Conf :=
  { name := "11766.363", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8, 9], #[9], #[0, 11, 12], #[3, 4, 5], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_470 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[2, 3]], mBotMaps := #[#[9], #[7, 8, 9], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (5, 2), (0, 2)] } }
theorem emb_470 : checkWordEmbed dict74 word_470 cf_470 = true := by native_decide
def ms_470 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], [], []], mEqB := #[[(0, 0)], [(2, 1), (0, 2)], [(2, 1)], []], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_470 : checkMarkedWordEmbed dict74 word_470 ms_470 [(7, 3), (9, 4)] [(0, 3), (4, 5)] cf_470 = true := by native_decide
theorem red_470 : tangleCReducible dict74 word_470 ms_470 cf_470.r = true := by native_decide
def entry_470 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 470 dict74 word_470 ms_470 cf_470 [(7, 3), (9, 4)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 3, 14, 15, 16]
      dict74_valid emb_470 memb_470 red_470 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_496 : DCheck18.Conf :=
  { name := "7322.23346", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7, 8], #[0, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_496 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 13, 12], #[12, 11, 10]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[8, 7], #[7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6], #[5, 6, 7]],
             rRingMap := #[10, 9, 8], rIntMap := #[7, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5), (7, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_496 : checkWordEmbed dict74 word_496 cf_496 = true := by native_decide
def ms_496 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_496 : checkMarkedWordEmbed dict74 word_496 ms_496 [] [(0, 6)] cf_496 = true := by native_decide
theorem red_496 : tangleCReducible dict74 word_496 ms_496 cf_496.r = true := by native_decide
def entry_496 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 496 dict74 word_496 ms_496 cf_496 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_496 memb_496 red_496 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_510 : DCheck18.Conf :=
  { name := "28926.1028", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[4, 5, 6], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_510 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[2, 1, 0], #[0], #[0], #[0, 13, 12], #[0]], mBotMaps := #[#[6], #[8, 7, 6], #[9, 8], #[8], #[10, 9]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3), (0, 4), (5, 4), (5, 7)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_510 : checkWordEmbed dict74 word_510 cf_510 = true := by native_decide
def ms_510 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [(1, 2)], [(0, 0)], []], mEqI := #[[], [], [(0, 2)], [(0, 1)], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_510 : checkMarkedWordEmbed dict74 word_510 ms_510 [(8, 4)] [(0, 4), (4, 7)] cf_510 = true := by native_decide
theorem red_510 : tangleCReducible dict74 word_510 ms_510 cf_510.r = true := by native_decide
def entry_510 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 510 dict74 word_510 ms_510 cf_510 [(8, 4)] [(0, 4), (4, 7)] [0, 1, 2, 3, 0, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15, 16, 17, 18, 19]
      dict74_valid emb_510 memb_510 red_510 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_511 : DCheck18.Conf :=
  { name := "28947.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[], #[0, 11, 12], #[4, 5, 6], #[8, 9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_511 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false)], rIdx := 11, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[2, 1, 0], #[0]], mBotMaps := #[#[6], #[8, 7, 6]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[0, 12, 11, 10, 9, 8], rIntMap := #[0, 3, 4, 7, 5, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (3, 4), (0, 2), (3, 3), (3, 5)] } }
theorem emb_511 : checkWordEmbed dict74 word_511 cf_511 = true := by native_decide
theorem red_511 : tangleDReducible dict74 word_511 cf_511.r = true := by native_decide
def entry_511 : TangleDEntry :=
  mkLinearDEntry 511 dict74 word_511 cf_511 dict74_valid emb_511 red_511
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_527 : DCheck18.Conf :=
  { name := "7385.137", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[], #[9, 10], #[0, 10, 11], #[4, 5], #[5, 6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7, 8], #[0, 4], #[2, 3, 7], #[3, 4, 6, 8], #[4, 7]] }
def word_527 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(28, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6, 5], lIntMap := #[7, 4, 8],
             mTopMaps := #[#[5, 4]], mBotMaps := #[#[2, 1, 0, 11, 10]], mIntMaps := #[#[7, 4, 2, 0, 3, 5, 6]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(7, 4), (2, 0)], owner := #[(1, 3), (2, 2), (1, 2), (1, 4), (0, 1), (1, 5), (1, 6), (0, 0), (0, 2)] } }
theorem emb_527 : checkWordEmbed dict74 word_527 cf_527 = true := by native_decide
def ms_527 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [(1, 2)] }
theorem memb_527 : checkMarkedWordEmbed dict74 word_527 ms_527 [] [(0, 1)] cf_527 = true := by native_decide
theorem red_527 : tangleCReducible dict74 word_527 ms_527 cf_527.r = true := by native_decide
def entry_527 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 527 dict74 word_527 ms_527 cf_527 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_527 memb_527 red_527 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_536 : DCheck18.Conf :=
  { name := "7340.1024", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 11, 12], #[7, 8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7, 8], #[3, 4, 7], #[4, 5, 6, 8], #[5, 7]] }
def word_536 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(14, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[5, 6, 7, 8], #[4, 5]], mIntMaps := #[#[5, 7, 0, 3, 4, 6], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (0, 3), (0, 2)], owner := #[(1, 2), (3, 2), (2, 2), (1, 3), (1, 4), (0, 0), (1, 5), (0, 1), (0, 2)] } }
theorem emb_536 : checkWordEmbed dict74 word_536 cf_536 = true := by native_decide
theorem red_536 : tangleDReducible dict74 word_536 cf_536.r = true := by native_decide
def entry_536 : TangleDEntry :=
  mkLinearDEntry 536 dict74 word_536 cf_536 dict74_valid emb_536 red_536
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_548 : DCheck18.Conf :=
  { name := "229.22803", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[], #[9, 10], #[0, 12, 13], #[2, 3, 4], #[6, 7, 8], #[8, 9], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7, 8], #[0, 3, 5, 8, 9], #[0, 4, 9], #[1, 2], #[2, 3, 8], #[3, 4, 7], #[4, 5]] }
def word_548 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (6, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 4, 9],
             mTopMaps := #[#[0, 1], #[0], #[1, 2]], mBotMaps := #[#[9], #[4, 5, 6, 7, 8, 9], #[4]], mIntMaps := #[#[4, 5, 0], #[0, 4, 2, 3, 8, 7], #[2, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 4), (0, 4), (0, 2), (1, 2)], owner := #[(1, 2), (3, 2), (2, 2), (2, 3), (0, 1), (0, 0), (4, 2), (2, 5), (2, 4), (0, 2)] } }
theorem emb_548 : checkWordEmbed dict74 word_548 cf_548 = true := by native_decide
theorem red_548 : tangleDReducible dict74 word_548 cf_548.r = true := by native_decide
def entry_548 : TangleDEntry :=
  mkLinearDEntry 548 dict74 word_548 cf_548 dict74_valid emb_548 red_548
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_579 : DCheck18.Conf :=
  { name := "439562.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_579 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[8], #[7, 8], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_579 : checkWordEmbed dict74 word_579 cf_579 = true := by native_decide
theorem red_579 : tangleDReducible dict74 word_579 cf_579.r = true := by native_decide
def entry_579 : TangleDEntry :=
  mkLinearDEntry 579 dict74 word_579 cf_579 dict74_valid emb_579 red_579
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_585 : DCheck18.Conf :=
  { name := "453722.7566", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_585 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[7, 8, 9], #[9, 10, 11]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[11, 12, 0], rIntMap := #[6, 0, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (6, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_585 : checkWordEmbed dict74 word_585 cf_585 = true := by native_decide
def ms_585 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_585 : checkMarkedWordEmbed dict74 word_585 ms_585 [] [(0, 3)] cf_585 = true := by native_decide
theorem red_585 : tangleCReducible dict74 word_585 ms_585 cf_585.r = true := by native_decide
def entry_585 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 585 dict74 word_585 ms_585 cf_585 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_585 memb_585 red_585 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_604 : DCheck18.Conf :=
  { name := "439326.1023", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_604 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[8], #[8], #[6, 7, 8], #[5, 6], #[4, 5]], mIntMaps := #[#[6, 7, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 7), (6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_604 : checkWordEmbed dict74 word_604 cf_604 = true := by native_decide
theorem red_604 : tangleDReducible dict74 word_604 cf_604.r = true := by native_decide
def entry_604 : TangleDEntry :=
  mkLinearDEntry 604 dict74 word_604 cf_604 dict74_valid emb_604 red_604
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_617 : DCheck18.Conf :=
  { name := "453962.8402", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[8, 9], #[9, 10, 11], #[0, 13], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_617 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[9], #[9, 8], #[8, 7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0], #[0], #[0]], mIntMaps := #[#[6, 7, 0], #[0, 6, 5], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 7), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_617 : checkWordEmbed dict74 word_617 cf_617 = true := by native_decide
def ms_617 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_617 : checkMarkedWordEmbed dict74 word_617 ms_617 [] [(0, 4)] cf_617 = true := by native_decide
theorem red_617 : tangleCReducible dict74 word_617 ms_617 cf_617.r = true := by native_decide
def entry_617 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 617 dict74 word_617 ms_617 cf_617 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_617 memb_617 red_617 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_623 : DCheck18.Conf :=
  { name := "26359326.122", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_623 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[9, 8, 7], #[10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_623 : checkWordEmbed dict74 word_623 cf_623 = true := by native_decide
theorem red_623 : tangleDReducible dict74 word_623 cf_623.r = true := by native_decide
def entry_623 : TangleDEntry :=
  mkLinearDEntry 623 dict74 word_623 cf_623 dict74_valid emb_623 red_623
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch03_D_586 : List TangleDEntry := [entry_2, entry_12, entry_21, entry_36, entry_43, entry_58, entry_75, entry_97, entry_119, entry_150, entry_176, entry_279, entry_359, entry_386, entry_422, entry_424, entry_450, entry_511, entry_536, entry_548, entry_579, entry_604, entry_623]
def batch03_C_586 : List TangleCEntry := []
def batch03_CF_586 : List TangleCEntryF := [entry_102, entry_138, entry_187, entry_200, entry_212, entry_230, entry_241, entry_252, entry_267, entry_293, entry_308, entry_322, entry_327, entry_340, entry_377, entry_410, entry_437, entry_455, entry_470, entry_496, entry_510, entry_527, entry_585, entry_617]
def batch03_CM_586 : List TangleCEntryM := [entry_168, entry_342]

def batch03_D_585 : List TangleDEntry := [entry_2, entry_12, entry_21, entry_36, entry_43, entry_58, entry_75, entry_97, entry_119, entry_150, entry_176, entry_279, entry_359, entry_386, entry_422, entry_424, entry_450, entry_511, entry_536, entry_548, entry_579, entry_604, entry_623]
def batch03_C_585 : List TangleCEntry := []
def batch03_CF_585 : List TangleCEntryF := [entry_102, entry_138, entry_187, entry_200, entry_212, entry_230, entry_241, entry_252, entry_267, entry_293, entry_308, entry_322, entry_327, entry_340, entry_377, entry_410, entry_437, entry_455, entry_470, entry_496, entry_510, entry_527, entry_585, entry_617]
def batch03_CM_585 : List TangleCEntryM := [entry_168, entry_342]

end TangleCerts
