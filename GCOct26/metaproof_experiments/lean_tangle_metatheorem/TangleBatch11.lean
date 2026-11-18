import TangleTables74

/-! # TangleBatch11: Compositional Tangle Reducibility Certificates (48 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_25 : DCheck18.Conf :=
  { name := "122.126", r := 9, m := 5,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[0, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3]] }
def word_25 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 8, 7], rIntMap := #[0, 3, 4],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2)] } }
theorem emb_25 : checkWordEmbed dict74 word_25 cf_25 = true := by native_decide
def ms_25 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_25 : checkMarkedWordEmbed dict74 word_25 ms_25 [] [(0, 1)] cf_25 = true := by native_decide
theorem red_25 : tangleCReducible dict74 word_25 ms_25 cf_25.r = true := by native_decide
def entry_25 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 25 dict74 word_25 ms_25 cf_25 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
      dict74_valid emb_25 memb_25 red_25 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_32 : DCheck18.Conf :=
  { name := "122.7566", r := 10, m := 6,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_32 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 9, 8], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_32 : checkWordEmbed dict74 word_32 cf_32 = true := by native_decide
theorem red_32 : tangleDReducible dict74 word_32 cf_32.r = true := by native_decide
def entry_32 : TangleDEntry :=
  mkLinearDEntry 32 dict74 word_32 cf_32 dict74_valid emb_32 red_32
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_39 : DCheck18.Conf :=
  { name := "126.1306802", r := 11, m := 7,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_39 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 5, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (0, 1), (0, 0), (0, 2)] } }
theorem emb_39 : checkWordEmbed dict74 word_39 cf_39 = true := by native_decide
def ms_39 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_39 : checkMarkedWordEmbed dict74 word_39 ms_39 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_39 = true := by native_decide
theorem red_39 : tangleCReducible dict74 word_39 ms_39 cf_39.r = true := by native_decide
def entry_39 : TangleCEntryM :=
  mkLinearCEntryM 39 dict74 word_39 ms_39 cf_39 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 0, 7, 2, 8, 2, 9, 0, 10, 11, 12, 13]
    dict74_valid emb_39 memb_39 red_39 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_54 : DCheck18.Conf :=
  { name := "126.191", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_54 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[7, 6], #[6], #[6, 5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_54 : checkWordEmbed dict74 word_54 cf_54 = true := by native_decide
def ms_54 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_54 : checkMarkedWordEmbed dict74 word_54 ms_54 [] [(0, 3)] cf_54 = true := by native_decide
theorem red_54 : tangleCReducible dict74 word_54 ms_54 cf_54.r = true := by native_decide
def entry_54 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 54 dict74 word_54 ms_54 cf_54 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_54 memb_54 red_54 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_68 : DCheck18.Conf :=
  { name := "182.1325280", r := 12, m := 9,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[8], #[0, 10, 11], #[1, 2, 3], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4], #[4, 5]] }
def word_68 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(18, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1, 2, 3, 4, 5, 6]], mBotMaps := #[#[8]], mIntMaps := #[#[4, 5, 3, 0, 2, 1, 6]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 4, 7],
             polePairs := #[(5, 4), (3, 4)], owner := #[(1, 3), (1, 5), (1, 4), (1, 2), (0, 1), (0, 0), (1, 6), (2, 2), (0, 2)] } }
theorem emb_68 : checkWordEmbed dict74 word_68 cf_68 = true := by native_decide
theorem red_68 : tangleDReducible dict74 word_68 cf_68.r = true := by native_decide
def entry_68 : TangleDEntry :=
  mkLinearDEntry 68 dict74 word_68 cf_68 dict74_valid emb_68 red_68
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_89 : DCheck18.Conf :=
  { name := "483.1324806", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[2, 3], #[3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_89 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 9, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7, 6], lIntMap := #[4, 5, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1, 7, 6],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (1, 7), (1, 6), (0, 2)] } }
theorem emb_89 : checkWordEmbed dict74 word_89 cf_89 = true := by native_decide
def ms_89 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 0), (6, 1)], rEqI := [] }
theorem memb_89 : checkMarkedWordEmbed dict74 word_89 ms_89 [(0, 5), (6, 4), (8, 4), (10, 5)] [] cf_89 = true := by native_decide
theorem red_89 : tangleCReducible dict74 word_89 ms_89 cf_89.r = true := by native_decide
def entry_89 : TangleCEntryM :=
  mkLinearCEntryM 89 dict74 word_89 ms_89 cf_89 [(0, 5), (6, 4), (8, 4), (10, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 4, 14, 4, 15, 5, 16]
    dict74_valid emb_89 memb_89 red_89 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_94 : DCheck18.Conf :=
  { name := "2.1609566", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_94 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[6], #[8, 9, 10]], mBotMaps := #[#[0], #[0], #[12, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[6, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (6, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_94 : checkWordEmbed dict74 word_94 cf_94 = true := by native_decide
def ms_94 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_94 : checkMarkedWordEmbed dict74 word_94 ms_94 [] [(0, 5)] cf_94 = true := by native_decide
theorem red_94 : tangleCReducible dict74 word_94 ms_94 cf_94.r = true := by native_decide
def entry_94 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 94 dict74 word_94 ms_94 cf_94 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_94 memb_94 red_94 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_113 : DCheck18.Conf :=
  { name := "140.442802", r := 11, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0, 10], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_113 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(11, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7, 6]], mBotMaps := #[#[4, 3, 2, 1, 0]], mIntMaps := #[#[4, 5, 3, 2, 0, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (3, 2)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_113 : checkWordEmbed dict74 word_113 cf_113 = true := by native_decide
def ms_113 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_113 : checkMarkedWordEmbed dict74 word_113 ms_113 [] [(0, 3)] cf_113 = true := by native_decide
theorem red_113 : tangleCReducible dict74 word_113 ms_113 cf_113.r = true := by native_decide
def entry_113 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 113 dict74 word_113 ms_113 cf_113 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_113 memb_113 red_113 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_116 : DCheck18.Conf :=
  { name := "0.211701722", r := 10, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 1, 4, 6], #[4, 5]] }
def word_116 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 1, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8, 9, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4], rIntMap := #[5, 4, 0, 3, 1, 2],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 4), (1, 5), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_116 : checkWordEmbed dict74 word_116 cf_116 = true := by native_decide
def ms_116 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_116 : checkMarkedWordEmbed dict74 word_116 ms_116 [] [(0, 1)] cf_116 = true := by native_decide
theorem red_116 : tangleCReducible dict74 word_116 ms_116 cf_116.r = true := by native_decide
def entry_116 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 116 dict74 word_116 ms_116 cf_116 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      dict74_valid emb_116 memb_116 red_116 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_131 : DCheck18.Conf :=
  { name := "128.442817", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[6, 7, 8], #[8, 9], #[0, 11], #[3, 4], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_131 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(12, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6]], mBotMaps := #[#[3, 2, 1, 0], #[4, 3]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[3, 2, 6]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 6, 8],
             polePairs := #[(4, 5), (3, 2), (3, 6)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_131 : checkWordEmbed dict74 word_131 cf_131 = true := by native_decide
def ms_131 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(2, 4)], []],
    rEqR := [], rEqI := [] }
theorem memb_131 : checkMarkedWordEmbed dict74 word_131 ms_131 [] [(0, 3)] cf_131 = true := by native_decide
theorem red_131 : tangleCReducible dict74 word_131 ms_131 cf_131.r = true := by native_decide
def entry_131 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 131 dict74 word_131 ms_131 cf_131 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_131 memb_131 red_131 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_133 : DCheck18.Conf :=
  { name := "182.3683280", r := 11, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[], #[0, 9, 10], #[1, 2, 3], #[6, 7], #[7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[1, 2], #[3, 4, 8], #[4, 5, 7, 9], #[5, 8]] }
def word_133 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(16, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[0, 10, 9]], mBotMaps := #[#[7, 6, 5, 4]], mIntMaps := #[#[1, 2, 5, 8, 0, 4, 3, 7]],
             rRingMap := #[9, 8, 7], rIntMap := #[5, 8, 9],
             polePairs := #[(1, 2), (5, 8)], owner := #[(1, 4), (0, 0), (0, 1), (1, 6), (1, 5), (1, 2), (0, 2), (1, 7), (1, 3), (2, 2)] } }
theorem emb_133 : checkWordEmbed dict74 word_133 cf_133 = true := by native_decide
theorem red_133 : tangleDReducible dict74 word_133 cf_133.r = true := by native_decide
def entry_133 : TangleDEntry :=
  mkLinearDEntry 133 dict74 word_133 cf_133 dict74_valid emb_133 red_133
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_146 : DCheck18.Conf :=
  { name := "122.26822", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_146 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11], #[0]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[5], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_146 : checkWordEmbed dict74 word_146 cf_146 = true := by native_decide
theorem red_146 : tangleDReducible dict74 word_146 cf_146.r = true := by native_decide
def entry_146 : TangleDEntry :=
  mkLinearDEntry 146 dict74 word_146 cf_146 dict74_valid emb_146 red_146
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_163 : DCheck18.Conf :=
  { name := "128.3700802", r := 13, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[5, 6], #[6, 7, 8], #[0, 11, 12], #[3, 4, 5], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_163 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (10, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1, 2, 3]], mBotMaps := #[#[6, 7, 8], #[5, 6]], mIntMaps := #[#[5, 7, 4], #[4, 5, 3, 2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[2, 3, 6],
             polePairs := #[(5, 7), (5, 4), (2, 3)], owner := #[(2, 4), (2, 5), (2, 3), (2, 2), (1, 2), (0, 0), (3, 2), (0, 1), (0, 2)] } }
theorem emb_163 : checkWordEmbed dict74 word_163 cf_163 = true := by native_decide
def ms_163 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_163 : checkMarkedWordEmbed dict74 word_163 ms_163 [] [(4, 7)] cf_163 = true := by native_decide
theorem red_163 : tangleCReducible dict74 word_163 ms_163 cf_163.r = true := by native_decide
def entry_163 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 163 dict74 word_163 ms_163 cf_163 [] [(4, 7)] [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_163 memb_163 red_163 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_172 : DCheck18.Conf :=
  { name := "184.511206", r := 12, m := 10,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[0, 11], #[1, 2], #[2, 3, 4], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8, 9], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[4, 8]] }
def word_172 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 3, rTau := true,
    emb := { lRingMap := #[11, 10, 9, 8, 7, 6], lIntMap := #[4, 8, 9],
             mTopMaps := #[#[6]], mBotMaps := #[#[0, 11]], mIntMaps := #[#[4, 8, 5]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(4, 8), (4, 5)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (0, 0), (1, 2), (2, 6), (2, 7), (0, 1), (0, 2)] } }
theorem emb_172 : checkWordEmbed dict74 word_172 cf_172 = true := by native_decide
theorem red_172 : tangleDReducible dict74 word_172 cf_172.r = true := by native_decide
def entry_172 : TangleDEntry :=
  mkLinearDEntry 172 dict74 word_172 cf_172 dict74_valid emb_172 red_172
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_183 : DCheck18.Conf :=
  { name := "126.8172", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 7], #[0, 3, 5, 6], #[0, 4], #[3, 4, 7], #[3, 6]] }
def word_183 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5], #[5], #[5]], mBotMaps := #[#[0], #[9, 10, 11, 12, 0], #[7, 8, 9]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5], #[3, 4, 6]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 6, 7],
             polePairs := #[(2, 0), (3, 0), (3, 4), (3, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)] } }
theorem emb_183 : checkWordEmbed dict74 word_183 cf_183 = true := by native_decide
def ms_183 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_183 : checkMarkedWordEmbed dict74 word_183 ms_183 [] [(3, 4)] cf_183 = true := by native_decide
theorem red_183 : tangleCReducible dict74 word_183 ms_183 cf_183.r = true := by native_decide
def entry_183 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 183 dict74 word_183 ms_183 cf_183 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_183 memb_183 red_183 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_195 : DCheck18.Conf :=
  { name := "196.22086", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[2, 3, 4], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_195 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6, 7, 8], #[8, 9], #[8]], mBotMaps := #[#[0, 1], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 10, 11], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_195 : checkWordEmbed dict74 word_195 cf_195 = true := by native_decide
def ms_195 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_195 : checkMarkedWordEmbed dict74 word_195 ms_195 [] [(0, 4)] cf_195 = true := by native_decide
theorem red_195 : tangleCReducible dict74 word_195 ms_195 cf_195.r = true := by native_decide
def entry_195 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 195 dict74 word_195 ms_195 cf_195 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_195 memb_195 red_195 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_217 : DCheck18.Conf :=
  { name := "2.211701966", r := 13, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7], #[5, 6]] }
def word_217 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 4, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 4), (1, 5), (1, 6), (1, 3), (0, 1), (0, 0), (0, 2)] } }
theorem emb_217 : checkWordEmbed dict74 word_217 cf_217 = true := by native_decide
def ms_217 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_217 : checkMarkedWordEmbed dict74 word_217 ms_217 [] [(0, 1)] cf_217 = true := by native_decide
theorem red_217 : tangleCReducible dict74 word_217 ms_217 cf_217.r = true := by native_decide
def entry_217 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 217 dict74 word_217 ms_217 cf_217 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_217 memb_217 red_217 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_224 : DCheck18.Conf :=
  { name := "126.745566", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0], #[10, 11, 12], #[0, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_224 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (2, false), (0, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[7, 6, 8],
             mTopMaps := #[#[10, 9, 8], #[8], #[8, 7, 6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0], #[0]], mIntMaps := #[#[6, 7, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(7, 6), (5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_224 : checkWordEmbed dict74 word_224 cf_224 = true := by native_decide
theorem red_224 : tangleDReducible dict74 word_224 cf_224.r = true := by native_decide
def entry_224 : TangleDEntry :=
  mkLinearDEntry 224 dict74 word_224 cf_224 dict74_valid emb_224 red_224
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_240 : DCheck18.Conf :=
  { name := "122.174333962", r := 14, m := 11,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[8, 9, 10], #[0, 12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2, 7, 9], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7, 8], #[0, 1, 6, 8, 9, 10], #[6, 7, 10], #[1, 7, 10], #[7, 8, 9]] }
theorem red_240 : wheelDReducible cf_240 = true := by native_decide
def entry_240 : TangleDEntry :=
  mkWheelDEntry 240 cf_240 red_240 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_247 : DCheck18.Conf :=
  { name := "196.8402", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 11], #[2, 3, 4], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_247 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7], #[7, 6], #[6, 5, 4], #[4]], mBotMaps := #[#[1, 0], #[0], #[0], #[2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (5, 2), (0, 2)] } }
theorem emb_247 : checkWordEmbed dict74 word_247 cf_247 = true := by native_decide
theorem red_247 : tangleDReducible dict74 word_247 cf_247.r = true := by native_decide
def entry_247 : TangleDEntry :=
  mkLinearDEntry 247 dict74 word_247 cf_247 dict74_valid emb_247 red_247
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_261 : DCheck18.Conf :=
  { name := "196.1024", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7], #[0, 11, 12], #[3, 4, 5], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_261 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5], #[7], #[7], #[7, 8, 9]], mBotMaps := #[#[0, 1, 2], #[0], #[11, 12, 0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (3, 4), (6, 4)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_261 : checkWordEmbed dict74 word_261 cf_261 = true := by native_decide
def ms_261 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_261 : checkMarkedWordEmbed dict74 word_261 ms_261 [] [(0, 3)] cf_261 = true := by native_decide
theorem red_261 : tangleCReducible dict74 word_261 ms_261 cf_261.r = true := by native_decide
def entry_261 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 261 dict74 word_261 ms_261 cf_261 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_261 memb_261 red_261 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_284 : DCheck18.Conf :=
  { name := "126.7474", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[], #[0, 12], #[8, 9, 10], #[10, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7, 8], #[4, 5, 6], #[3, 6]] }
def word_284 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (6, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[5]], mBotMaps := #[#[0], #[8, 9, 10, 11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 6, 4, 5, 7]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 6, 8],
             polePairs := #[(2, 0), (3, 0), (3, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 3), (2, 4), (2, 2), (2, 5), (3, 2)] } }
theorem emb_284 : checkWordEmbed dict74 word_284 cf_284 = true := by native_decide
def ms_284 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(1, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_284 : checkMarkedWordEmbed dict74 word_284 ms_284 [] [(0, 4)] cf_284 = true := by native_decide
theorem red_284 : tangleCReducible dict74 word_284 ms_284 cf_284.r = true := by native_decide
def entry_284 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 284 dict74 word_284 ms_284 cf_284 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_284 memb_284 red_284 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_289 : DCheck18.Conf :=
  { name := "126.1368963", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_289 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(2, true), (3, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4], #[4, 5, 6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0], #[0], #[0], #[12, 13, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2)] } }
theorem emb_289 : checkWordEmbed dict74 word_289 cf_289 = true := by native_decide
def ms_289 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_289 : checkMarkedWordEmbed dict74 word_289 ms_289 [] [(0, 6)] cf_289 = true := by native_decide
theorem red_289 : tangleCReducible dict74 word_289 ms_289 cf_289.r = true := by native_decide
def entry_289 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 289 dict74 word_289 ms_289 cf_289 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_289 memb_289 red_289 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_303 : DCheck18.Conf :=
  { name := "1742.1024", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[8], #[8], #[0, 12, 13], #[6, 7, 8], #[8, 9, 10], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 8], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[1, 5]] }
def word_303 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (2, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3, 4], #[2]], mBotMaps := #[#[8], #[8], #[8], #[8], #[6, 7, 8]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[1, 2, 5]],
             rRingMap := #[4, 5, 6], rIntMap := #[1, 5, 8],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2), (1, 5)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2), (6, 2)] } }
theorem emb_303 : checkWordEmbed dict74 word_303 cf_303 = true := by native_decide
def ms_303 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_303 : checkMarkedWordEmbed dict74 word_303 ms_303 [] [(0, 2)] cf_303 = true := by native_decide
theorem red_303 : tangleCReducible dict74 word_303 ms_303 cf_303.r = true := by native_decide
def entry_303 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 303 dict74 word_303 ms_303 cf_303 [] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_303 memb_303 red_303 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_318 : DCheck18.Conf :=
  { name := "140.490802", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[10, 11, 12], #[0, 12, 13], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 6, 8], #[0, 5], #[2, 3], #[4, 5]] }
def word_318 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[5, 0, 6],
             mTopMaps := #[#[10, 9, 8, 7, 6], #[6], #[6]], mBotMaps := #[#[0], #[0], #[4, 3, 2, 1, 0]], mIntMaps := #[#[0, 5, 4, 8], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 2, 7],
             polePairs := #[(5, 0), (4, 0), (3, 0), (3, 2)], owner := #[(0, 1), (3, 3), (3, 2), (2, 2), (1, 2), (0, 0), (0, 2), (4, 2), (1, 3)] } }
theorem emb_318 : checkWordEmbed dict74 word_318 cf_318 = true := by native_decide
def ms_318 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_318 : checkMarkedWordEmbed dict74 word_318 ms_318 [] [(0, 3)] cf_318 = true := by native_decide
theorem red_318 : tangleCReducible dict74 word_318 ms_318 cf_318.r = true := by native_decide
def entry_318 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 318 dict74 word_318 ms_318 cf_318 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_318 memb_318 red_318 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_336 : DCheck18.Conf :=
  { name := "7326.363", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_336 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_336 : checkWordEmbed dict74 word_336 cf_336 = true := by native_decide
theorem red_336 : tangleDReducible dict74 word_336 cf_336.r = true := by native_decide
def entry_336 : TangleDEntry :=
  mkLinearDEntry 336 dict74 word_336 cf_336 dict74_valid emb_336 red_336
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_355 : DCheck18.Conf :=
  { name := "7562.7566", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_355 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8], #[8, 9, 10]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[10, 11, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_355 : checkWordEmbed dict74 word_355 cf_355 = true := by native_decide
def ms_355 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_355 : checkMarkedWordEmbed dict74 word_355 ms_355 [] [(0, 3)] cf_355 = true := by native_decide
theorem red_355 : tangleCReducible dict74 word_355 ms_355 cf_355.r = true := by native_decide
def entry_355 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 355 dict74 word_355 ms_355 cf_355 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_355 memb_355 red_355 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_370 : DCheck18.Conf :=
  { name := "7562.1307280", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[0, 10, 11], #[8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_370 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (37, true)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[8, 9, 10, 11, 0], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_370 : checkWordEmbed dict74 word_370 cf_370 = true := by native_decide
def ms_370 : MarkedSlotArgs :=
  { lEqR := [(2, 0), (4, 0), (0, 1)], lEqI := [],
    mEqT := #[[(0, 1)], [(0, 0)]], mEqB := #[[(0, 0)], [(0, 0)]], mEqI := #[[], []],
    rEqR := [(4, 1)], rEqI := [] }
theorem memb_370 : checkMarkedWordEmbed dict74 word_370 ms_370 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_370 = true := by native_decide
theorem red_370 : tangleCReducible dict74 word_370 ms_370 cf_370.r = true := by native_decide
def entry_370 : TangleCEntryM :=
  mkLinearCEntryM 370 dict74 word_370 ms_370 cf_370 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 2, 10, 2, 11, 0, 12, 13, 14, 15, 16]
    dict74_valid emb_370 memb_370 red_370 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_395 : DCheck18.Conf :=
  { name := "2.584517966", r := 13, m := 9,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 7, 8], #[1, 6, 8], #[6, 7]] }
def word_395 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false)], rIdx := 15, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[8]], mBotMaps := #[#[0]], mIntMaps := #[#[6, 7, 1]],
             rRingMap := #[8, 7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 1, 0, 2, 5, 4, 3],
             polePairs := #[(6, 7), (6, 1)], owner := #[(2, 2), (1, 2), (2, 3), (2, 6), (2, 5), (2, 4), (0, 0), (0, 1), (0, 2)] } }
theorem emb_395 : checkWordEmbed dict74 word_395 cf_395 = true := by native_decide
theorem red_395 : tangleDReducible dict74 word_395 cf_395.r = true := by native_decide
def entry_395 : TangleDEntry :=
  mkLinearDEntry 395 dict74 word_395 cf_395 dict74_valid emb_395 red_395
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_402 : DCheck18.Conf :=
  { name := "7323.136", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[7, 8, 9], #[0, 9, 10], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_402 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5], #[9, 8, 7, 6, 5]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 6]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (2, 3)] } }
theorem emb_402 : checkWordEmbed dict74 word_402 cf_402 = true := by native_decide
def ms_402 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_402 : checkMarkedWordEmbed dict74 word_402 ms_402 [] [(0, 1)] cf_402 = true := by native_decide
theorem red_402 : tangleCReducible dict74 word_402 ms_402 cf_402.r = true := by native_decide
def entry_402 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 402 dict74 word_402 ms_402 cf_402 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_402 memb_402 red_402 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_406 : DCheck18.Conf :=
  { name := "7322.3682920", r := 12, m := 9,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_406 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false)], rIdx := 12, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0]], mBotMaps := #[#[7]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 7), (6, 5)], owner := #[(2, 2), (2, 4), (2, 5), (2, 6), (2, 3), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_406 : checkWordEmbed dict74 word_406 cf_406 = true := by native_decide
theorem red_406 : tangleDReducible dict74 word_406 cf_406.r = true := by native_decide
def entry_406 : TangleDEntry :=
  mkLinearDEntry 406 dict74 word_406 cf_406 dict74_valid emb_406 red_406
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_418 : DCheck18.Conf :=
  { name := "7324.137", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[9, 10], #[0, 10, 11], #[5, 6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4], #[3, 4, 7], #[4, 6]] }
def word_418 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6, 5], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[5], #[5], #[5, 4]], mBotMaps := #[#[9], #[2, 1, 0, 11, 10], #[0]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (2, 3), (0, 0), (0, 2)] } }
theorem emb_418 : checkWordEmbed dict74 word_418 cf_418 = true := by native_decide
def ms_418 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(1, 2)] }
theorem memb_418 : checkMarkedWordEmbed dict74 word_418 ms_418 [] [(0, 1)] cf_418 = true := by native_decide
theorem red_418 : tangleCReducible dict74 word_418 ms_418 cf_418.r = true := by native_decide
def entry_418 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 418 dict74 word_418 ms_418 cf_418 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_418 memb_418 red_418 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_433 : DCheck18.Conf :=
  { name := "8406.123", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8, 9], #[9], #[0, 11], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_433 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5, 4], lIntMap := #[2, 3, 6],
             mTopMaps := #[#[4, 3, 2, 1, 0], #[0], #[0, 11]], mBotMaps := #[#[8], #[9], #[9]], mIntMaps := #[#[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(2, 3), (0, 3), (0, 4), (5, 4)], owner := #[(1, 2), (1, 3), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2)] } }
theorem emb_433 : checkWordEmbed dict74 word_433 cf_433 = true := by native_decide
def ms_433 : MarkedSlotArgs :=
  { lEqR := [(5, 0)], lEqI := [],
    mEqT := #[[(0, 1), (2, 2), (4, 2)], [(0, 0)], [(0, 1)]], mEqB := #[[], [], []], mEqI := #[[(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_433 : checkMarkedWordEmbed dict74 word_433 ms_433 [(0, 0), (2, 0), (4, 2)] [(0, 2)] cf_433 = true := by native_decide
theorem red_433 : tangleCReducible dict74 word_433 ms_433 cf_433.r = true := by native_decide
def entry_433 : TangleCEntryM :=
  mkLinearCEntryM 433 dict74 word_433 ms_433 cf_433 [(0, 0), (2, 0), (4, 2)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 0, 7, 0, 8, 0, 9, 10, 11, 12, 13, 14, 15]
    dict74_valid emb_433 memb_433 red_433 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_448 : DCheck18.Conf :=
  { name := "7328.380", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[8, 9], #[0, 11, 12], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_448 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (8, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11]], mBotMaps := #[#[6, 5], #[9, 8, 7, 6], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 6], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (2, 3), (4, 2)] } }
theorem emb_448 : checkWordEmbed dict74 word_448 cf_448 = true := by native_decide
def ms_448 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_448 : checkMarkedWordEmbed dict74 word_448 ms_448 [] [(0, 4)] cf_448 = true := by native_decide
theorem red_448 : tangleCReducible dict74 word_448 ms_448 cf_448.r = true := by native_decide
def entry_448 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 448 dict74 word_448 ms_448 cf_448 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_448 memb_448 red_448 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_466 : DCheck18.Conf :=
  { name := "7696.363", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_466 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (2, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11]], mBotMaps := #[#[9, 8, 7, 6, 5], #[9], #[9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_466 : checkWordEmbed dict74 word_466 cf_466 = true := by native_decide
def ms_466 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_466 : checkMarkedWordEmbed dict74 word_466 ms_466 [] [(0, 3)] cf_466 = true := by native_decide
theorem red_466 : tangleCReducible dict74 word_466 ms_466 cf_466.r = true := by native_decide
def entry_466 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 466 dict74 word_466 ms_466 cf_466 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_466 memb_466 red_466 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_479 : DCheck18.Conf :=
  { name := "10926.1028", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5], #[5, 6, 7], #[7, 8], #[0, 11, 12], #[3, 4, 5], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_479 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, false), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0], #[2, 3]], mBotMaps := #[#[7, 8], #[7], #[5, 6, 7], #[5], #[5]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (6, 2), (0, 1), (0, 2)] } }
theorem emb_479 : checkWordEmbed dict74 word_479 cf_479 = true := by native_decide
def ms_479 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[(0, 2)], [(0, 0)], [(2, 1)], [], []], mEqI := #[[(1, 2)], [(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_479 : checkMarkedWordEmbed dict74 word_479 ms_479 [(7, 4)] [(0, 4), (4, 7)] cf_479 = true := by native_decide
theorem red_479 : tangleCReducible dict74 word_479 ms_479 cf_479.r = true := by native_decide
def entry_479 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 479 dict74 word_479 ms_479 cf_479 [(7, 4)] [(0, 4), (4, 7)] [0, 1, 2, 3, 0, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18]
      dict74_valid emb_479 memb_479 red_479 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_484 : DCheck18.Conf :=
  { name := "28940.363", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[], #[0, 10, 11], #[4, 5, 6], #[8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_484 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[2, 1, 0], #[0]], mBotMaps := #[#[6], #[8, 7, 6]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8], rIntMap := #[3, 0, 4, 5, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (3, 3), (0, 2), (3, 4), (3, 5)] } }
theorem emb_484 : checkWordEmbed dict74 word_484 cf_484 = true := by native_decide
theorem red_484 : tangleDReducible dict74 word_484 cf_484.r = true := by native_decide
def entry_484 : TangleDEntry :=
  mkLinearDEntry 484 dict74 word_484 cf_484 dict74_valid emb_484 red_484
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_492 : DCheck18.Conf :=
  { name := "122.1483562", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 12, 13], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7, 8], #[0, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_492 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (2, false), (0, true), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[12, 11, 10, 9, 8, 7, 6], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[6], #[6], #[6, 5, 4], #[4, 3], #[3, 2]], mBotMaps := #[#[0, 13, 12], #[0], #[0], #[0], #[0]], mIntMaps := #[#[5, 7, 6], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 7), (5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_492 : checkWordEmbed dict74 word_492 cf_492 = true := by native_decide
def ms_492 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[(2, 2)], [(0, 2)], [(0, 0)], [(0, 0)], [(0, 0)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [(2, 1)], rEqI := [] }
theorem memb_492 : checkMarkedWordEmbed dict74 word_492 ms_492 [(0, 0), (12, 6)] [(0, 4), (5, 6)] cf_492 = true := by native_decide
theorem red_492 : tangleCReducible dict74 word_492 ms_492 cf_492.r = true := by native_decide
def entry_492 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 492 dict74 word_492 ms_492 cf_492 [(0, 0), (12, 6)] [(0, 4), (5, 6)] [0, 1, 2, 3, 0, 4, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 4, 18]
      dict74_valid emb_492 memb_492 red_492 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_504 : DCheck18.Conf :=
  { name := "7682.22806", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[2, 3], #[5, 6]] }
def word_504 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(4, false), (0, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 13, 12]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6], #[10, 9, 8], #[8]], mIntMaps := #[#[0, 2, 3, 7], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[6, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (5, 2)] } }
theorem emb_504 : checkWordEmbed dict74 word_504 cf_504 = true := by native_decide
def ms_504 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_504 : checkMarkedWordEmbed dict74 word_504 ms_504 [] [(0, 6)] cf_504 = true := by native_decide
theorem red_504 : tangleCReducible dict74 word_504 ms_504 cf_504.r = true := by native_decide
def entry_504 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 504 dict74 word_504 ms_504 cf_504 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_504 memb_504 red_504 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_525 : DCheck18.Conf :=
  { name := "196.9902", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 12], #[2, 3, 4], #[11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 7], #[1, 2], #[4, 5, 8], #[4, 7]] }
def word_525 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[12, 11, 10, 9, 8, 7], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[7], #[7], #[7, 6], #[6, 5, 4], #[4]], mBotMaps := #[#[0, 12], #[1, 0], #[0], #[0], #[2, 1]], mIntMaps := #[#[4, 7, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 7), (4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (6, 2), (0, 1), (0, 2)] } }
theorem emb_525 : checkWordEmbed dict74 word_525 cf_525 = true := by native_decide
theorem red_525 : tangleDReducible dict74 word_525 cf_525.r = true := by native_decide
def entry_525 : TangleDEntry :=
  mkLinearDEntry 525 dict74 word_525 cf_525 dict74_valid emb_525 red_525
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_541 : DCheck18.Conf :=
  { name := "7696.8402", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6, 7, 8], #[8, 9], #[9, 10, 11], #[0, 13], #[4, 5, 6], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[2, 3], #[5, 6]] }
def word_541 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 13]], mBotMaps := #[#[8, 7, 6, 5, 4], #[9, 8], #[11, 10, 9], #[9]], mIntMaps := #[#[0, 2, 3, 7], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[13, 12, 11], rIntMap := #[6, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (1, 3), (5, 2)] } }
theorem emb_541 : checkWordEmbed dict74 word_541 cf_541 = true := by native_decide
def ms_541 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_541 : checkMarkedWordEmbed dict74 word_541 ms_541 [] [(0, 3)] cf_541 = true := by native_decide
theorem red_541 : tangleCReducible dict74 word_541 ms_541 cf_541.r = true := by native_decide
def entry_541 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 541 dict74 word_541 ms_541 cf_541 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_541 memb_541 red_541 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_564 : DCheck18.Conf :=
  { name := "11082.364", r := 13, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[], #[6, 7, 8], #[], #[0, 11, 12], #[3, 4], #[4, 5, 6], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7, 8], #[0, 3, 5, 8, 9], #[0, 4, 9], #[1, 2, 7], #[2, 3, 6], #[3, 4, 9], #[4, 5, 8]] }
def word_564 : GluingWordSpec :=
  { lIdx := 5, lTau := false, mids := #[], rIdx := 1, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 12, 0, 1, 2], lIntMap := #[0, 3, 4, 5, 8, 9],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[2, 3, 4, 5, 6], rIntMap := #[0, 3, 2, 7, 1, 6],
             polePairs := #[(0, 3)], owner := #[(0, 0), (1, 4), (1, 2), (0, 1), (0, 2), (0, 3), (1, 5), (1, 3), (0, 4), (0, 5)] } }
theorem emb_564 : checkWordEmbed dict74 word_564 cf_564 = true := by native_decide
theorem red_564 : tangleDReducible dict74 word_564 cf_564.r = true := by native_decide
def entry_564 : TangleDEntry :=
  mkLinearDEntry 564 dict74 word_564 cf_564 dict74_valid emb_564 red_564
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_575 : DCheck18.Conf :=
  { name := "453722.126", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_575 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[7, 6], #[8, 7], #[10, 9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_575 : checkWordEmbed dict74 word_575 cf_575 = true := by native_decide
def ms_575 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_575 : checkMarkedWordEmbed dict74 word_575 ms_575 [] [(0, 3)] cf_575 = true := by native_decide
theorem red_575 : tangleCReducible dict74 word_575 ms_575 cf_575.r = true := by native_decide
def entry_575 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 575 dict74 word_575 ms_575 cf_575 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_575 memb_575 red_575 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_596 : DCheck18.Conf :=
  { name := "1735566.363", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7, 8], #[8, 9, 10], #[10], #[0, 12, 13], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 8], #[1, 2], #[5, 6]] }
def word_596 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (0, false), (2, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 7],
             mTopMaps := #[#[2, 1, 0], #[0], #[0], #[0], #[0, 13, 12]], mBotMaps := #[#[6], #[8, 7, 6], #[10, 9, 8], #[10], #[10]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[6, 5, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (4, 2), (5, 2), (0, 2), (6, 2)] } }
theorem emb_596 : checkWordEmbed dict74 word_596 cf_596 = true := by native_decide
def ms_596 : MarkedSlotArgs :=
  { lEqR := [(4, 0)], lEqI := [(0, 1)],
    mEqT := #[[(0, 1)], [], [], [], []], mEqB := #[[], [(0, 2)], [(2, 1)], [], []], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_596 : checkMarkedWordEmbed dict74 word_596 ms_596 [(2, 1), (8, 3)] [(0, 3), (1, 2)] cf_596 = true := by native_decide
theorem red_596 : tangleCReducible dict74 word_596 ms_596 cf_596.r = true := by native_decide
def entry_596 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 596 dict74 word_596 ms_596 cf_596 [(2, 1), (8, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18]
      dict74_valid emb_596 memb_596 red_596 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_600 : DCheck18.Conf :=
  { name := "439328.136", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_600 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[11, 10, 9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5, 7]],
             rRingMap := #[0, 12, 11], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (3, 3)] } }
theorem emb_600 : checkWordEmbed dict74 word_600 cf_600 = true := by native_decide
def ms_600 : MarkedSlotArgs :=
  { lEqR := [(3, 0), (5, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 0)], [(0, 0)]], mEqB := #[[], [], [(0, 2)]], mEqI := #[[], [], [(0, 2)]],
    rEqR := [(0, 0), (2, 1)], rEqI := [(0, 1)] }
theorem memb_600 : checkMarkedWordEmbed dict74 word_600 ms_600 [(0, 0), (2, 0), (11, 5)] [(0, 5)] cf_600 = true := by native_decide
theorem red_600 : tangleCReducible dict74 word_600 ms_600 cf_600.r = true := by native_decide
def entry_600 : TangleCEntryM :=
  mkLinearCEntryM 600 dict74 word_600 ms_600 cf_600 [(0, 0), (2, 0), (11, 5)] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 0, 7, 0, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16]
    dict74_valid emb_600 memb_600 red_600 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_605 : DCheck18.Conf :=
  { name := "439347.123", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[], #[0, 11], #[8, 9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_605 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 5], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 11, 10, 9, 8], rIntMap := #[0, 4, 5, 7, 6, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 4), (3, 3), (3, 5)] } }
theorem emb_605 : checkWordEmbed dict74 word_605 cf_605 = true := by native_decide
theorem red_605 : tangleDReducible dict74 word_605 cf_605.r = true := by native_decide
def entry_605 : TangleDEntry :=
  mkLinearDEntry 605 dict74 word_605 cf_605 dict74_valid emb_605 red_605
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_621 : DCheck18.Conf :=
  { name := "26359322.122", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8], #[8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_621 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[8, 7], #[9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_621 : checkWordEmbed dict74 word_621 cf_621 = true := by native_decide
theorem red_621 : tangleDReducible dict74 word_621 cf_621.r = true := by native_decide
def entry_621 : TangleDEntry :=
  mkLinearDEntry 621 dict74 word_621 cf_621 dict74_valid emb_621 red_621
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_626 : DCheck18.Conf :=
  { name := "27223322.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_626 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[7, 6], #[8, 7], #[9, 8], #[11, 10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 12, 11], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_626 : checkWordEmbed dict74 word_626 cf_626 = true := by native_decide
def ms_626 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_626 : checkMarkedWordEmbed dict74 word_626 ms_626 [] [(0, 3)] cf_626 = true := by native_decide
theorem red_626 : tangleCReducible dict74 word_626 ms_626 cf_626.r = true := by native_decide
def entry_626 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 626 dict74 word_626 ms_626 cf_626 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_626 memb_626 red_626 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def batch11_D_586 : List TangleDEntry := [entry_32, entry_68, entry_133, entry_146, entry_172, entry_224, entry_240, entry_247, entry_336, entry_395, entry_406, entry_484, entry_525, entry_564, entry_605, entry_621]
def batch11_C_586 : List TangleCEntry := []
def batch11_CF_586 : List TangleCEntryF := [entry_25, entry_54, entry_94, entry_113, entry_116, entry_131, entry_163, entry_183, entry_195, entry_217, entry_261, entry_284, entry_289, entry_303, entry_318, entry_355, entry_402, entry_418, entry_448, entry_466, entry_479, entry_492, entry_504, entry_541, entry_575, entry_596, entry_626]
def batch11_CM_586 : List TangleCEntryM := [entry_39, entry_89, entry_370, entry_433, entry_600]

def batch11_D_585 : List TangleDEntry := [entry_32, entry_68, entry_133, entry_146, entry_172, entry_224, entry_240, entry_247, entry_336, entry_395, entry_406, entry_484, entry_525, entry_564, entry_605, entry_621]
def batch11_C_585 : List TangleCEntry := []
def batch11_CF_585 : List TangleCEntryF := [entry_25, entry_54, entry_94, entry_113, entry_116, entry_131, entry_163, entry_183, entry_195, entry_217, entry_261, entry_284, entry_289, entry_303, entry_318, entry_355, entry_402, entry_418, entry_448, entry_466, entry_479, entry_492, entry_504, entry_541, entry_575, entry_596, entry_626]
def batch11_CM_585 : List TangleCEntryM := [entry_39, entry_89, entry_370, entry_433, entry_600]

end TangleCerts
