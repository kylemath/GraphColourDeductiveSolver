import TangleTables74

/-! # TangleBatch10: Compositional Tangle Reducibility Certificates (48 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_24 : DCheck18.Conf :=
  { name := "122.442802", r := 9, m := 7,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6], #[0, 8], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_24 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 8, rTau := false,
    emb := { lRingMap := #[0, 8, 7, 6, 5], lIntMap := #[4, 5, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_24 : checkWordEmbed dict74 word_24 cf_24 = true := by native_decide
theorem red_24 : tangleDReducible dict74 word_24 cf_24.r = true := by native_decide
def entry_24 : TangleDEntry :=
  mkLinearDEntry 24 dict74 word_24 cf_24 dict74_valid emb_24 red_24
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_31 : DCheck18.Conf :=
  { name := "122.368", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[0, 8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5], #[3, 4]] }
def word_31 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 9, 8]], mBotMaps := #[#[6, 5], #[5]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4]],
             rRingMap := #[8, 7, 6], rIntMap := #[4, 3, 5],
             polePairs := #[(0, 2), (0, 3), (4, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_31 : checkWordEmbed dict74 word_31 cf_31 = true := by native_decide
def ms_31 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_31 : checkMarkedWordEmbed dict74 word_31 ms_31 [] [(0, 3)] cf_31 = true := by native_decide
theorem red_31 : tangleCReducible dict74 word_31 ms_31 cf_31.r = true := by native_decide
def entry_31 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 31 dict74 word_31 ms_31 cf_31 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_31 memb_31 red_31 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_38 : DCheck18.Conf :=
  { name := "122.1324802", r := 11, m := 7,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_38 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 8, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7, 6, 5], lIntMap := #[4, 5, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_38 : checkWordEmbed dict74 word_38 cf_38 = true := by native_decide
def ms_38 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 0), (5, 1)], rEqI := [] }
theorem memb_38 : checkMarkedWordEmbed dict74 word_38 ms_38 [(0, 5), (5, 4), (7, 4), (9, 5)] [] cf_38 = true := by native_decide
theorem red_38 : tangleCReducible dict74 word_38 ms_38 cf_38.r = true := by native_decide
def entry_38 : TangleCEntryM :=
  mkLinearCEntryM 38 dict74 word_38 ms_38 cf_38 [(0, 5), (5, 4), (7, 4), (9, 5)] [] [0, 1, 2, 3, 4, 5, 6, 5, 7, 8, 9, 10, 4, 11, 4, 12, 5, 13]
    dict74_valid emb_38 memb_38 red_38 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_53 : DCheck18.Conf :=
  { name := "122.22086", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_53 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10, 9]], mBotMaps := #[#[6, 5, 4], #[7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 8, 7], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_53 : checkWordEmbed dict74 word_53 cf_53 = true := by native_decide
def ms_53 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_53 : checkMarkedWordEmbed dict74 word_53 ms_53 [] [(0, 4)] cf_53 = true := by native_decide
theorem red_53 : tangleCReducible dict74 word_53 ms_53 cf_53.r = true := by native_decide
def entry_53 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 53 dict74 word_53 ms_53 cf_53 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_53 memb_53 red_53 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_67 : DCheck18.Conf :=
  { name := "131.442807", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[7, 8], #[8, 9], #[0, 11], #[3, 4, 5], #[9, 10, 11], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_67 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(10, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8, 7], #[7]], mBotMaps := #[#[3, 2, 1, 0], #[5, 4, 3]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[3, 2, 6]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 6, 8],
             polePairs := #[(4, 5), (3, 2), (3, 6)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_67 : checkWordEmbed dict74 word_67 cf_67 = true := by native_decide
theorem red_67 : tangleDReducible dict74 word_67 cf_67.r = true := by native_decide
def entry_67 : TangleDEntry :=
  mkLinearDEntry 67 dict74 word_67 cf_67 dict74_valid emb_67 red_67
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_88 : DCheck18.Conf :=
  { name := "184.1324806", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[0, 10, 11], #[1, 2], #[2, 3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_88 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[], rIdx := 3, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (0, 1), (0, 0), (1, 6), (1, 7), (0, 2)] } }
theorem emb_88 : checkWordEmbed dict74 word_88 cf_88 = true := by native_decide
def ms_88 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 0), (6, 1)], rEqI := [] }
theorem memb_88 : checkMarkedWordEmbed dict74 word_88 ms_88 [(0, 5), (6, 4), (8, 4), (10, 5)] [] cf_88 = true := by native_decide
theorem red_88 : tangleCReducible dict74 word_88 ms_88 cf_88.r = true := by native_decide
def entry_88 : TangleCEntryM :=
  mkLinearCEntryM 88 dict74 word_88 ms_88 cf_88 [(0, 5), (6, 4), (8, 4), (10, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 4, 14, 4, 15, 5, 16]
    dict74_valid emb_88 memb_88 red_88 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_90 : DCheck18.Conf :=
  { name := "3.5439602", r := 13, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[0], #[1, 2, 3], #[6, 7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7, 8, 9], #[1, 2], #[3, 4, 8], #[4, 9], #[4, 6, 9], #[4, 7, 8]] }
def word_90 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, true), (0, true), (13, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[9, 4, 7],
             mTopMaps := #[#[9, 8], #[8, 7, 6], #[6, 5, 4], #[4, 3]], mBotMaps := #[#[0], #[0], #[0], #[1, 0]], mIntMaps := #[#[4, 9, 8], #[4, 8, 6], #[4, 6, 3], #[3, 4, 2, 1, 0]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 1, 5],
             polePairs := #[(9, 4), (8, 4), (6, 4), (3, 4), (2, 1)], owner := #[(4, 4), (4, 3), (4, 2), (3, 2), (0, 1), (5, 2), (2, 2), (0, 2), (1, 2), (0, 0)] } }
theorem emb_90 : checkWordEmbed dict74 word_90 cf_90 = true := by native_decide
theorem red_90 : tangleDReducible dict74 word_90 cf_90.r = true := by native_decide
def entry_90 : TangleDEntry :=
  mkLinearDEntry 90 dict74 word_90 cf_90 dict74_valid emb_90 red_90
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_104 : DCheck18.Conf :=
  { name := "2.44733966", r := 11, m := 9,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[8, 9, 10], #[0, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 8], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7, 8], #[5, 6, 8], #[1, 6, 7]] }
theorem red_104 : wheelDReducible cf_104 = true := by native_decide
def entry_104 : TangleDEntry :=
  mkWheelDEntry 104 cf_104 red_104 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_112 : DCheck18.Conf :=
  { name := "122.1023", r := 10, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[0, 8, 9], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_112 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 0], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[0], #[0, 1, 2], #[0]], mBotMaps := #[#[5], #[5], #[4, 5]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 5), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_112 : checkWordEmbed dict74 word_112 cf_112 = true := by native_decide
theorem red_112 : tangleDReducible dict74 word_112 cf_112.r = true := by native_decide
def entry_112 : TangleDEntry :=
  mkLinearDEntry 112 dict74 word_112 cf_112 dict74_valid emb_112 red_112
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_129 : DCheck18.Conf :=
  { name := "482.1023", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6], #[0, 9, 10], #[4, 5, 6], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_129 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (2, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 10, 9], #[0]], mBotMaps := #[#[6], #[6], #[6], #[7, 6]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_129 : checkWordEmbed dict74 word_129 cf_129 = true := by native_decide
theorem red_129 : tangleDReducible dict74 word_129 cf_129.r = true := by native_decide
def entry_129 : TangleDEntry :=
  mkLinearDEntry 129 dict74 word_129 cf_129 dict74_valid emb_129 red_129
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_130 : DCheck18.Conf :=
  { name := "124.442817", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9], #[0, 11], #[2, 3, 4], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_130 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(7, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[2, 3, 4]], mBotMaps := #[#[6, 7, 8], #[6]], mIntMaps := #[#[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 4), (2, 3), (6, 3)], owner := #[(1, 4), (1, 5), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_130 : checkWordEmbed dict74 word_130 cf_130 = true := by native_decide
def ms_130 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_130 : checkMarkedWordEmbed dict74 word_130 ms_130 [] [(0, 1)] cf_130 = true := by native_decide
theorem red_130 : tangleCReducible dict74 word_130 ms_130 cf_130.r = true := by native_decide
def entry_130 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 130 dict74 word_130 ms_130 cf_130 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_130 memb_130 red_130 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_145 : DCheck18.Conf :=
  { name := "2.3744362", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_145 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, true), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[5, 6, 7], #[5], #[3, 4, 5], #[2, 3]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[0, 1, 2], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_145 : checkWordEmbed dict74 word_145 cf_145 = true := by native_decide
def ms_145 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_145 : checkMarkedWordEmbed dict74 word_145 ms_145 [] [(0, 5)] cf_145 = true := by native_decide
theorem red_145 : tangleCReducible dict74 word_145 ms_145 cf_145.r = true := by native_decide
def entry_145 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 145 dict74 word_145 ms_145 cf_145 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_145 memb_145 red_145 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_158 : DCheck18.Conf :=
  { name := "496.188", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9], #[0], #[4, 5, 6], #[9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_158 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (1, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7, 8], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[6], #[8, 9], #[8], #[9, 10]], mBotMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[10, 11, 0], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (3, 4), (6, 4)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_158 : checkWordEmbed dict74 word_158 cf_158 = true := by native_decide
def ms_158 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2)], [(0, 0)], []], mEqB := #[[(2, 2)], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_158 : checkMarkedWordEmbed dict74 word_158 ms_158 [(2, 0), (8, 3)] [(0, 2), (3, 4)] cf_158 = true := by native_decide
theorem red_158 : tangleCReducible dict74 word_158 ms_158 cf_158.r = true := by native_decide
def entry_158 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 158 dict74 word_158 ms_158 cf_158 [(2, 0), (8, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 2, 13, 14, 15]
      dict74_valid emb_158 memb_158 red_158 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_162 : DCheck18.Conf :=
  { name := "128.1306817", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[3, 4], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_162 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(12, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2, 3], #[3, 4]], mBotMaps := #[#[6, 7, 8], #[6]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 4), (2, 3), (6, 3)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_162 : checkWordEmbed dict74 word_162 cf_162 = true := by native_decide
def ms_162 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(2, 4)], []],
    rEqR := [], rEqI := [] }
theorem memb_162 : checkMarkedWordEmbed dict74 word_162 ms_162 [] [(0, 3)] cf_162 = true := by native_decide
theorem red_162 : tangleCReducible dict74 word_162 ms_162 cf_162.r = true := by native_decide
def entry_162 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 162 dict74 word_162 ms_162 cf_162 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_162 memb_162 red_162 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_181 : DCheck18.Conf :=
  { name := "122.1368366", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_181 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8, 7], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[7], #[7, 6, 5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_181 : checkWordEmbed dict74 word_181 cf_181 = true := by native_decide
def ms_181 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_181 : checkMarkedWordEmbed dict74 word_181 ms_181 [] [(0, 6)] cf_181 = true := by native_decide
theorem red_181 : tangleCReducible dict74 word_181 ms_181 cf_181.r = true := by native_decide
def entry_181 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 181 dict74 word_181 ms_181 cf_181 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_181 memb_181 red_181 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_194 : DCheck18.Conf :=
  { name := "196.431", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 12], #[3, 4, 5], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_194 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[5], #[7, 8], #[7], #[8, 9, 10]], mBotMaps := #[#[0, 1, 2], #[0], #[12, 0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[6, 4, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (3, 4), (6, 4)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_194 : checkWordEmbed dict74 word_194 cf_194 = true := by native_decide
def ms_194 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_194 : checkMarkedWordEmbed dict74 word_194 ms_194 [] [(2, 3)] cf_194 = true := by native_decide
theorem red_194 : tangleCReducible dict74 word_194 ms_194 cf_194.r = true := by native_decide
def entry_194 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 194 dict74 word_194 ms_194 cf_194 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_194 memb_194 red_194 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_213 : DCheck18.Conf :=
  { name := "184.3686406", r := 13, m := 10,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[1, 2], #[2, 3, 4], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8, 9], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[5, 8]] }
def word_213 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false)], rIdx := 3, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12, 0], lIntMap := #[5, 8, 9],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[5, 8, 4]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(5, 8), (5, 4)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (1, 2), (0, 0), (2, 6), (2, 7), (0, 1), (0, 2)] } }
theorem emb_213 : checkWordEmbed dict74 word_213 cf_213 = true := by native_decide
def ms_213 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [(2, 3)] }
theorem memb_213 : checkMarkedWordEmbed dict74 word_213 ms_213 [] [(0, 1)] cf_213 = true := by native_decide
theorem red_213 : tangleCReducible dict74 word_213 ms_213 cf_213.r = true := by native_decide
def entry_213 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 213 dict74 word_213 ms_213 cf_213 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_213 memb_213 red_213 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_223 : DCheck18.Conf :=
  { name := "126.458826", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[12], #[0, 12, 13], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5], #[4, 5, 8], #[5, 7]] }
def word_223 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (4, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[12, 11, 10, 9, 8], lIntMap := #[7, 5, 8],
             mTopMaps := #[#[8, 7, 6], #[6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[12], #[0, 13, 12], #[0], #[0]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(7, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (2, 3), (0, 0), (0, 2)] } }
theorem emb_223 : checkWordEmbed dict74 word_223 cf_223 = true := by native_decide
theorem red_223 : tangleDReducible dict74 word_223 cf_223.r = true := by native_decide
def entry_223 : TangleDEntry :=
  mkLinearDEntry 223 dict74 word_223 cf_223 dict74_valid emb_223 red_223
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_239 : DCheck18.Conf :=
  { name := "126.469626", r := 14, m := 10,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[0, 13], #[8, 9, 10], #[12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8, 9], #[0, 5, 8], #[4, 5, 9], #[5, 6, 9], #[5, 7, 8]] }
def word_239 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true)], rIdx := 7, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[8, 9, 10, 11, 12, 13, 0], rIntMap := #[0, 4, 5, 7, 6, 8, 9],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 4), (3, 3), (3, 5), (3, 6)] } }
theorem emb_239 : checkWordEmbed dict74 word_239 cf_239 = true := by native_decide
theorem red_239 : tangleDReducible dict74 word_239 cf_239.r = true := by native_decide
def entry_239 : TangleDEntry :=
  mkLinearDEntry 239 dict74 word_239 cf_239 dict74_valid emb_239 red_239
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_246 : DCheck18.Conf :=
  { name := "196.1023", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7], #[0, 10, 11], #[3, 4, 5], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_246 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_246 : checkWordEmbed dict74 word_246 cf_246 = true := by native_decide
theorem red_246 : tangleDReducible dict74 word_246 cf_246.r = true := by native_decide
def entry_246 : TangleDEntry :=
  mkLinearDEntry 246 dict74 word_246 cf_246 dict74_valid emb_246 red_246
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_260 : DCheck18.Conf :=
  { name := "196.207", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8, 9], #[0], #[3, 4, 5], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_260 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[9, 8, 7], #[7], #[7, 6, 5], #[5]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[3, 2]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[2, 1, 5],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (0, 2)] } }
theorem emb_260 : checkWordEmbed dict74 word_260 cf_260 = true := by native_decide
def ms_260 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[(2, 2)], [(0, 0)], [(0, 1)], []], mEqB := #[[(0, 0)], [(2, 1)], [], []], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_260 : checkMarkedWordEmbed dict74 word_260 ms_260 [(7, 3), (0, 4)] [(0, 3), (4, 6)] cf_260 = true := by native_decide
theorem red_260 : tangleCReducible dict74 word_260 ms_260 cf_260.r = true := by native_decide
def entry_260 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 260 dict74 word_260 ms_260 cf_260 [(7, 3), (0, 4)] [(0, 3), (4, 6)] [0, 1, 2, 0, 3, 4, 3, 5, 3, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16]
      dict74_valid emb_260 memb_260 red_260 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_275 : DCheck18.Conf :=
  { name := "1322.1028", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[7], #[7, 8], #[0, 11, 12], #[6, 7], #[8, 9], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 8], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[1, 5]] }
def word_275 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[1, 5, 8],
             mTopMaps := #[#[2], #[2, 1, 0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[7], #[7], #[8, 7], #[7], #[9, 8]], mIntMaps := #[#[1, 5, 2], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 5), (1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(2, 2), (0, 0), (1, 2), (3, 2), (4, 2), (0, 1), (5, 2), (6, 2), (0, 2)] } }
theorem emb_275 : checkWordEmbed dict74 word_275 cf_275 = true := by native_decide
theorem red_275 : tangleDReducible dict74 word_275 cf_275.r = true := by native_decide
def entry_275 : TangleDEntry :=
  mkLinearDEntry 275 dict74 word_275 cf_275 dict74_valid emb_275 red_275
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_288 : DCheck18.Conf :=
  { name := "126.505206", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[10, 11], #[0, 13], #[8, 9, 10], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5], #[5, 6]] }
def word_288 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(2, false), (3, true), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[10], #[10, 9, 8, 7, 6], #[6, 5, 4], #[4, 3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4, 7], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (2, 3), (0, 2)] } }
theorem emb_288 : checkWordEmbed dict74 word_288 cf_288 = true := by native_decide
def ms_288 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_288 : checkMarkedWordEmbed dict74 word_288 ms_288 [] [(0, 4)] cf_288 = true := by native_decide
theorem red_288 : tangleCReducible dict74 word_288 ms_288 cf_288.r = true := by native_decide
def entry_288 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 288 dict74 word_288 ms_288 cf_288 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_288 memb_288 red_288 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_301 : DCheck18.Conf :=
  { name := "1326.207", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[7, 8], #[8, 9, 10], #[0], #[6, 7], #[10, 11, 12], #[0, 12, 13], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 8], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[1, 5]] }
def word_301 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[10, 9, 8], #[8], #[8, 7], #[7], #[7, 6]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[4, 3, 2], #[2]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[1, 2, 5]],
             rRingMap := #[6, 5, 4], rIntMap := #[5, 1, 8],
             polePairs := #[(6, 4), (3, 4), (3, 0), (2, 0), (2, 1), (5, 1)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 1), (5, 2), (0, 0), (0, 2), (6, 2)] } }
theorem emb_301 : checkWordEmbed dict74 word_301 cf_301 = true := by native_decide
def ms_301 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(0, 2)], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_301 : checkMarkedWordEmbed dict74 word_301 ms_301 [(8, 2)] [(0, 2), (2, 5)] cf_301 = true := by native_decide
theorem red_301 : tangleCReducible dict74 word_301 ms_301 cf_301.r = true := by native_decide
def entry_301 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 301 dict74 word_301 ms_301 cf_301 [(8, 2)] [(0, 2), (2, 5)] [0, 1, 0, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15, 16, 17, 18, 19]
      dict74_valid emb_301 memb_301 red_301 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_315 : DCheck18.Conf :=
  { name := "1328.1032", r := 14, m := 11,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[7], #[], #[0, 12, 13], #[6, 7], #[7, 8], #[9, 10], #[8, 9], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5, 10], #[0, 1, 3, 5, 6], #[0, 2, 4, 6, 7, 8], #[0, 3, 7, 9], #[1, 2, 10], #[2, 3, 8], #[3, 4, 8, 9], #[3, 6, 7], #[4, 7], #[1, 5]] }
def word_315 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (31, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[1, 5, 10],
             mTopMaps := #[#[2], #[2, 1, 0], #[0, 13, 12]], mBotMaps := #[#[7], #[7], #[10, 9, 8, 7]], mIntMaps := #[#[1, 5, 2], #[2, 1, 0], #[0, 2, 4, 7, 3, 6, 8]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 7, 9],
             polePairs := #[(1, 5), (1, 2), (0, 2), (4, 7)], owner := #[(2, 2), (0, 0), (1, 2), (3, 4), (3, 2), (0, 1), (3, 5), (3, 3), (3, 6), (4, 2), (0, 2)] } }
theorem emb_315 : checkWordEmbed dict74 word_315 cf_315 = true := by native_decide
theorem red_315 : tangleDReducible dict74 word_315 cf_315.r = true := by native_decide
def entry_315 : TangleDEntry :=
  mkLinearDEntry 315 dict74 word_315 cf_315 dict74_valid emb_315 red_315
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_335 : DCheck18.Conf :=
  { name := "7326.128", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_335 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[7], #[7, 6, 5], #[5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_335 : checkWordEmbed dict74 word_335 cf_335 = true := by native_decide
def ms_335 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_335 : checkMarkedWordEmbed dict74 word_335 ms_335 [] [(3, 4)] cf_335 = true := by native_decide
theorem red_335 : tangleCReducible dict74 word_335 ms_335 cf_335.r = true := by native_decide
def entry_335 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 335 dict74 word_335 ms_335 cf_335 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_335 memb_335 red_335 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_353 : DCheck18.Conf :=
  { name := "7568.442802", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8], #[8, 9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_353 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(21, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[4, 3, 7],
             mTopMaps := #[#[8, 9]], mBotMaps := #[#[11, 0, 1, 2, 3, 4]], mIntMaps := #[#[4, 3, 5, 6, 0, 2, 1]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 8],
             polePairs := #[(4, 3), (5, 6)], owner := #[(1, 4), (1, 6), (1, 5), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_353 : checkWordEmbed dict74 word_353 cf_353 = true := by native_decide
def ms_353 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(1, 5)]],
    rEqR := [], rEqI := [] }
theorem memb_353 : checkMarkedWordEmbed dict74 word_353 ms_353 [] [(2, 3)] cf_353 = true := by native_decide
theorem red_353 : tangleCReducible dict74 word_353 ms_353 cf_353.r = true := by native_decide
def entry_353 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 353 dict74 word_353 ms_353 cf_353 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_353 memb_353 red_353 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_369 : DCheck18.Conf :=
  { name := "7682.368", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7], #[7, 8], #[0, 10, 11], #[5, 6, 7], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_369 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10]], mBotMaps := #[#[7, 6, 5], #[8, 7], #[7]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_369 : checkWordEmbed dict74 word_369 cf_369 = true := by native_decide
theorem red_369 : tangleDReducible dict74 word_369 cf_369.r = true := by native_decide
def entry_369 : TangleDEntry :=
  mkLinearDEntry 369 dict74 word_369 cf_369 dict74_valid emb_369 red_369
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_394 : DCheck18.Conf :=
  { name := "2.507189966", r := 13, m := 9,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_394 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 4, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 8]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 7), (6, 5)], owner := #[(2, 2), (2, 4), (2, 5), (2, 6), (2, 3), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_394 : checkWordEmbed dict74 word_394 cf_394 = true := by native_decide
theorem red_394 : tangleDReducible dict74 word_394 cf_394.r = true := by native_decide
def entry_394 : TangleDEntry :=
  mkLinearDEntry 394 dict74 word_394 cf_394 dict74_valid emb_394 red_394
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_401 : DCheck18.Conf :=
  { name := "7322.140", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_401 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_401 : checkWordEmbed dict74 word_401 cf_401 = true := by native_decide
theorem red_401 : tangleDReducible dict74 word_401 cf_401.r = true := by native_decide
def entry_401 : TangleDEntry :=
  mkLinearDEntry 401 dict74 word_401 cf_401 dict74_valid emb_401 red_401
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_405 : DCheck18.Conf :=
  { name := "7322.3682802", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_405 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 6, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(6, 7), (6, 5)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_405 : checkWordEmbed dict74 word_405 cf_405 = true := by native_decide
theorem red_405 : tangleDReducible dict74 word_405 cf_405.r = true := by native_decide
def entry_405 : TangleDEntry :=
  mkLinearDEntry 405 dict74 word_405 cf_405 dict74_valid emb_405 red_405
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_417 : DCheck18.Conf :=
  { name := "7322.8406", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_417 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 11]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[9, 8, 7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[6, 5, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_417 : checkWordEmbed dict74 word_417 cf_417 = true := by native_decide
theorem red_417 : tangleDReducible dict74 word_417 cf_417.r = true := by native_decide
def entry_417 : TangleDEntry :=
  mkLinearDEntry 417 dict74 word_417 cf_417 dict74_valid emb_417 red_417
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_432 : DCheck18.Conf :=
  { name := "8402.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8], #[8], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_432 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[8], #[4, 5, 6, 7, 8]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_432 : checkWordEmbed dict74 word_432 cf_432 = true := by native_decide
def ms_432 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_432 : checkMarkedWordEmbed dict74 word_432 ms_432 [] [(0, 3)] cf_432 = true := by native_decide
theorem red_432 : tangleCReducible dict74 word_432 ms_432 cf_432.r = true := by native_decide
def entry_432 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 432 dict74 word_432 ms_432 cf_432 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_432 memb_432 red_432 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_447 : DCheck18.Conf :=
  { name := "7326.1024", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_447 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[7, 6, 5], #[7], #[7], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_447 : checkWordEmbed dict74 word_447 cf_447 = true := by native_decide
def ms_447 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_447 : checkMarkedWordEmbed dict74 word_447 ms_447 [] [(0, 4)] cf_447 = true := by native_decide
theorem red_447 : tangleCReducible dict74 word_447 ms_447 cf_447.r = true := by native_decide
def entry_447 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 447 dict74 word_447 ms_447 cf_447 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_447 memb_447 red_447 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_465 : DCheck18.Conf :=
  { name := "7696.128", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[9, 10], #[0, 12], #[5, 6, 7], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_465 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (1, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12]], mBotMaps := #[#[9, 8, 7, 6, 5], #[10, 9], #[9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_465 : checkWordEmbed dict74 word_465 cf_465 = true := by native_decide
def ms_465 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_465 : checkMarkedWordEmbed dict74 word_465 ms_465 [] [(3, 4)] cf_465 = true := by native_decide
theorem red_465 : tangleCReducible dict74 word_465 ms_465 cf_465.r = true := by native_decide
def entry_465 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 465 dict74 word_465 ms_465 cf_465 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_465 memb_465 red_465 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_478 : DCheck18.Conf :=
  { name := "10926.382", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5], #[5, 6, 7], #[7, 8], #[0, 11, 12], #[3, 4, 5], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 7], #[1, 2], #[4, 5, 8], #[4, 7]] }
def word_478 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (0, true), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[11, 10, 9, 8, 7], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[7], #[7], #[7, 6, 5], #[5], #[5]], mBotMaps := #[#[0, 12, 11], #[2, 1, 0], #[0], #[0], #[3, 2]], mIntMaps := #[#[4, 7, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 7), (4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (6, 2), (0, 1), (0, 2)] } }
theorem emb_478 : checkWordEmbed dict74 word_478 cf_478 = true := by native_decide
def ms_478 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(0, 2)], [], []], mEqB := #[[], [], [], [], [(1, 2)]], mEqI := #[[], [], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_478 : checkMarkedWordEmbed dict74 word_478 ms_478 [(2, 1), (7, 3)] [(0, 3), (1, 2)] cf_478 = true := by native_decide
theorem red_478 : tangleCReducible dict74 word_478 ms_478 cf_478.r = true := by native_decide
def entry_478 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 478 dict74 word_478 ms_478 cf_478 [(2, 1), (7, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 0, 13, 14, 15, 16, 17]
      dict74_valid emb_478 memb_478 red_478 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_483 : DCheck18.Conf :=
  { name := "11763.364", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7], #[], #[0, 10, 11], #[3, 4, 5], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_483 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, true)], rIdx := 2, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5], #[7]], mBotMaps := #[#[0, 1, 2], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[7, 8, 9, 10, 11, 0], rIntMap := #[3, 0, 4, 5, 7, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (3, 3), (0, 2), (3, 4), (3, 5)] } }
theorem emb_483 : checkWordEmbed dict74 word_483 cf_483 = true := by native_decide
theorem red_483 : tangleDReducible dict74 word_483 cf_483.r = true := by native_decide
def entry_483 : TangleDEntry :=
  mkLinearDEntry 483 dict74 word_483 cf_483 dict74_valid emb_483 red_483
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_489 : DCheck18.Conf :=
  { name := "11160.461763", r := 14, m := 10,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6], #[8, 9, 10], #[10, 11], #[0, 13], #[1, 2, 3], #[6, 7, 8], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 7], #[0, 4, 8], #[0, 3, 5, 8], #[0, 4, 6, 9], #[0, 5, 9], #[1, 2], #[3, 4], #[5, 6]] }
def word_489 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(30, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10], lIntMap := #[4, 3, 8],
             mTopMaps := #[#[10, 11]], mBotMaps := #[#[13, 0, 1, 2, 3, 4, 5]], mIntMaps := #[#[4, 3, 5, 6, 0, 1, 2, 7]],
             rRingMap := #[11, 12, 13], rIntMap := #[5, 6, 9],
             polePairs := #[(4, 3), (5, 6)], owner := #[(1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (1, 2), (1, 3), (1, 7), (0, 2), (2, 2)] } }
theorem emb_489 : checkWordEmbed dict74 word_489 cf_489 = true := by native_decide
def ms_489 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(0, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_489 : checkMarkedWordEmbed dict74 word_489 ms_489 [] [(4, 5)] cf_489 = true := by native_decide
theorem red_489 : tangleCReducible dict74 word_489 ms_489 cf_489.r = true := by native_decide
def entry_489 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 489 dict74 word_489 ms_489 cf_489 [] [(4, 5)] [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_489 memb_489 red_489 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_503 : DCheck18.Conf :=
  { name := "7566.22803", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[9, 10], #[0, 12, 13], #[7, 8, 9], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5], #[5, 6]] }
def word_503 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (4, false), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[6, 5, 8],
             mTopMaps := #[#[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[9], #[7, 8, 9], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4, 7], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (2, 3), (0, 2)] } }
theorem emb_503 : checkWordEmbed dict74 word_503 cf_503 = true := by native_decide
def ms_503 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_503 : checkMarkedWordEmbed dict74 word_503 ms_503 [] [(0, 4)] cf_503 = true := by native_decide
theorem red_503 : tangleCReducible dict74 word_503 ms_503 cf_503.r = true := by native_decide
def entry_503 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 503 dict74 word_503 ms_503 cf_503 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_503 memb_503 red_503 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_524 : DCheck18.Conf :=
  { name := "196.9723", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6], #[8, 9, 10], #[0, 12], #[2, 3, 4], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4], #[4, 5]] }
def word_524 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, true), (3, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6], #[6, 7, 8, 9, 10], #[8]], mBotMaps := #[#[0, 1], #[0], #[0], #[12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4, 7], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (3, 3), (5, 2)] } }
theorem emb_524 : checkWordEmbed dict74 word_524 cf_524 = true := by native_decide
theorem red_524 : tangleDReducible dict74 word_524 cf_524.r = true := by native_decide
def entry_524 : TangleDEntry :=
  mkLinearDEntry 524 dict74 word_524 cf_524 dict74_valid emb_524 red_524
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_540 : DCheck18.Conf :=
  { name := "7696.142", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[9, 10], #[0, 13], #[5, 6, 7], #[12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7, 8], #[0, 4, 7], #[2, 3], #[4, 5, 8], #[4, 7]] }
def word_540 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (1, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 13], #[13, 12]], mBotMaps := #[#[9, 8, 7, 6, 5], #[10, 9], #[9], #[9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5], #[4, 5, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[7, 4, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (7, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2), (5, 2)] } }
theorem emb_540 : checkWordEmbed dict74 word_540 cf_540 = true := by native_decide
def ms_540 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_540 : checkMarkedWordEmbed dict74 word_540 ms_540 [] [(0, 3)] cf_540 = true := by native_decide
theorem red_540 : tangleCReducible dict74 word_540 ms_540 cf_540.r = true := by native_decide
def entry_540 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 540 dict74 word_540 ms_540 cf_540 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_540 memb_540 red_540 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_558 : DCheck18.Conf :=
  { name := "7324.159", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[9, 10, 11], #[0, 11, 12], #[5, 6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4], #[3, 4, 7], #[4, 6]] }
def word_558 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (3, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 12, 11, 10, 9], #[9]], mBotMaps := #[#[5], #[5], #[7, 6, 5]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5], #[4, 3, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[4, 6, 7],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)] } }
theorem emb_558 : checkWordEmbed dict74 word_558 cf_558 = true := by native_decide
def ms_558 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [] }
theorem memb_558 : checkMarkedWordEmbed dict74 word_558 ms_558 [] [(0, 1)] cf_558 = true := by native_decide
theorem red_558 : tangleCReducible dict74 word_558 ms_558 cf_558.r = true := by native_decide
def entry_558 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 558 dict74 word_558 ms_558 cf_558 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_558 memb_558 red_558 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_563 : DCheck18.Conf :=
  { name := "7566.9723", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[9, 10, 11], #[0, 13], #[7, 8, 9], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5], #[5, 6]] }
def word_563 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (2, true), (3, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7], #[7], #[7, 8, 9, 10, 11], #[9]], mBotMaps := #[#[0], #[0], #[0], #[13, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5, 7], #[5, 0, 6]],
             rRingMap := #[11, 12, 13], rIntMap := #[5, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (3, 3), (5, 2)] } }
theorem emb_563 : checkWordEmbed dict74 word_563 cf_563 = true := by native_decide
def ms_563 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(0, 2), (2, 2)], [(0, 1)], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_563 : checkMarkedWordEmbed dict74 word_563 ms_563 [(7, 3), (5, 3)] [(0, 3)] cf_563 = true := by native_decide
theorem red_563 : tangleCReducible dict74 word_563 ms_563 cf_563.r = true := by native_decide
def entry_563 : TangleCEntryM :=
  mkLinearCEntryM 563 dict74 word_563 ms_563 cf_563 [(7, 3), (5, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16, 17, 18, 19]
    dict74_valid emb_563 memb_563 red_563 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_574 : DCheck18.Conf :=
  { name := "439326.126", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_574 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[10, 9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_574 : checkWordEmbed dict74 word_574 cf_574 = true := by native_decide
def ms_574 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(0, 2), (2, 2)], [(2, 1)]], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_574 : checkMarkedWordEmbed dict74 word_574 ms_574 [(6, 4), (8, 4)] [(0, 4)] cf_574 = true := by native_decide
theorem red_574 : tangleCReducible dict74 word_574 ms_574 cf_574.r = true := by native_decide
def entry_574 : TangleCEntryM :=
  mkLinearCEntryM 574 dict74 word_574 ms_574 cf_574 [(6, 4), (8, 4)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 0, 13, 14, 15]
    dict74_valid emb_574 memb_574 red_574 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_582 : DCheck18.Conf :=
  { name := "439323.364", r := 11, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_582 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 5], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 10, 9, 8, 7, 6], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_582 : checkWordEmbed dict74 word_582 cf_582 = true := by native_decide
theorem red_582 : tangleDReducible dict74 word_582 cf_582.r = true := by native_decide
def entry_582 : TangleDEntry :=
  mkLinearDEntry 582 dict74 word_582 cf_582 dict74_valid emb_582 red_582
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_595 : DCheck18.Conf :=
  { name := "453963.364", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_595 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[8, 7, 6], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 12, 11, 10, 9, 8], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_595 : checkWordEmbed dict74 word_595 cf_595 = true := by native_decide
def ms_595 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[(0, 2), (2, 2)], [(0, 1)]], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_595 : checkMarkedWordEmbed dict74 word_595 ms_595 [(8, 3), (6, 3)] [(0, 3)] cf_595 = true := by native_decide
theorem red_595 : tangleCReducible dict74 word_595 ms_595 cf_595.r = true := by native_decide
def entry_595 : TangleCEntryM :=
  mkLinearCEntryM 595 dict74 word_595 ms_595 cf_595 [(8, 3), (6, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 0, 15, 16, 17, 18]
    dict74_valid emb_595 memb_595 red_595 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_599 : DCheck18.Conf :=
  { name := "439396.122", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[7, 8, 9], #[9, 10], #[0, 10, 11], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6], #[0, 5], #[3, 4]] }
def word_599 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (3, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[5], #[9, 8, 7, 6, 5], #[10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3)] } }
theorem emb_599 : checkWordEmbed dict74 word_599 cf_599 = true := by native_decide
theorem red_599 : tangleDReducible dict74 word_599 cf_599.r = true := by native_decide
def entry_599 : TangleDEntry :=
  mkLinearDEntry 599 dict74 word_599 cf_599 dict74_valid emb_599 red_599
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_625 : DCheck18.Conf :=
  { name := "26373722.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[8, 9], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_625 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[7, 6, 5], #[8, 7], #[9, 8], #[11, 10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 12, 11], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_625 : checkWordEmbed dict74 word_625 cf_625 = true := by native_decide
def ms_625 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_625 : checkMarkedWordEmbed dict74 word_625 ms_625 [] [(0, 4)] cf_625 = true := by native_decide
theorem red_625 : tangleCReducible dict74 word_625 ms_625 cf_625.r = true := by native_decide
def entry_625 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 625 dict74 word_625 ms_625 cf_625 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_625 memb_625 red_625 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def batch10_D_586 : List TangleDEntry := [entry_24, entry_67, entry_90, entry_104, entry_112, entry_129, entry_223, entry_239, entry_246, entry_275, entry_315, entry_369, entry_394, entry_401, entry_405, entry_417, entry_483, entry_524, entry_582, entry_599]
def batch10_C_586 : List TangleCEntry := []
def batch10_CF_586 : List TangleCEntryF := [entry_31, entry_53, entry_130, entry_145, entry_158, entry_162, entry_181, entry_194, entry_213, entry_260, entry_288, entry_301, entry_335, entry_353, entry_432, entry_447, entry_465, entry_478, entry_489, entry_503, entry_540, entry_558, entry_625]
def batch10_CM_586 : List TangleCEntryM := [entry_38, entry_88, entry_563, entry_574, entry_595]

def batch10_D_585 : List TangleDEntry := [entry_24, entry_67, entry_90, entry_104, entry_112, entry_129, entry_223, entry_239, entry_246, entry_275, entry_315, entry_369, entry_394, entry_401, entry_405, entry_417, entry_483, entry_524, entry_582, entry_599]
def batch10_C_585 : List TangleCEntry := []
def batch10_CF_585 : List TangleCEntryF := [entry_31, entry_53, entry_130, entry_145, entry_158, entry_162, entry_181, entry_194, entry_213, entry_260, entry_288, entry_301, entry_335, entry_353, entry_432, entry_447, entry_465, entry_478, entry_489, entry_503, entry_540, entry_558, entry_625]
def batch10_CM_585 : List TangleCEntryM := [entry_38, entry_88, entry_563, entry_574, entry_595]

end TangleCerts
