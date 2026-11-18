import TangleTables74

/-! # TangleBatch07: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_5 : DCheck18.Conf :=
  { name := "3.1306802", r := 9, m := 7,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[0, 7, 8], #[1, 2, 3], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_5 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(5, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 5],
             mTopMaps := #[#[4, 5]], mBotMaps := #[#[7, 8, 0]], mIntMaps := #[#[2, 1, 3, 4, 0]],
             rRingMap := #[5, 6, 7], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 1), (3, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_5 : checkWordEmbed dict74 word_5 cf_5 = true := by native_decide
theorem red_5 : tangleDReducible dict74 word_5 cf_5.r = true := by native_decide
def entry_5 : TangleDEntry :=
  mkLinearDEntry 5 dict74 word_5 cf_5 dict74_valid emb_5 red_5
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_16 : DCheck18.Conf :=
  { name := "2.25866", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[0, 10], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_16 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[5], #[6, 7, 8]], mBotMaps := #[#[0], #[10, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[8, 9, 10], rIntMap := #[5, 4, 6],
             polePairs := #[(2, 0), (3, 0), (3, 4), (5, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_16 : checkWordEmbed dict74 word_16 cf_16 = true := by native_decide
theorem red_16 : tangleDReducible dict74 word_16 cf_16.r = true := by native_decide
def entry_16 : TangleDEntry :=
  mkLinearDEntry 16 dict74 word_16 cf_16 dict74_valid emb_16 red_16
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_23 : DCheck18.Conf :=
  { name := "122.122", r := 8, m := 5,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[0, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3]] }
def word_23 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 0, 1, 2], lIntMap := #[0, 3, 4],
             mTopMaps := #[#[0]], mBotMaps := #[#[4, 5]], mIntMaps := #[#[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 3), (0, 2)], owner := #[(0, 0), (2, 2), (1, 2), (0, 1), (0, 2)] } }
theorem emb_23 : checkWordEmbed dict74 word_23 cf_23 = true := by native_decide
theorem red_23 : tangleDReducible dict74 word_23 cf_23.r = true := by native_decide
def entry_23 : TangleDEntry :=
  mkLinearDEntry 23 dict74 word_23 cf_23 dict74_valid emb_23 red_23
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_28 : DCheck18.Conf :=
  { name := "126.442802", r := 10, m := 7,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 9], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_28 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 5, rTau := false,
    emb := { lRingMap := #[0, 9, 8, 7, 6], lIntMap := #[4, 5, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1],
             polePairs := #[(4, 5)], owner := #[(1, 2), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_28 : checkWordEmbed dict74 word_28 cf_28 = true := by native_decide
def ms_28 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_28 : checkMarkedWordEmbed dict74 word_28 ms_28 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_28 = true := by native_decide
theorem red_28 : tangleCReducible dict74 word_28 ms_28 cf_28.r = true := by native_decide
def entry_28 : TangleCEntryM :=
  mkLinearCEntryM 28 dict74 word_28 ms_28 cf_28 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 0, 7, 2, 8, 2, 9, 0, 10, 11, 12]
    dict74_valid emb_28 memb_28 red_28 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_50 : DCheck18.Conf :=
  { name := "2.504366", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_50 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[6]], mBotMaps := #[#[0], #[0], #[10, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 5, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_50 : checkWordEmbed dict74 word_50 cf_50 = true := by native_decide
theorem red_50 : tangleDReducible dict74 word_50 cf_50.r = true := by native_decide
def entry_50 : TangleDEntry :=
  mkLinearDEntry 50 dict74 word_50 cf_50 dict74_valid emb_50 red_50
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_64 : DCheck18.Conf :=
  { name := "128.1306806", r := 12, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_64 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(12, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2, 3]], mBotMaps := #[#[5, 6, 7]], mIntMaps := #[#[4, 5, 3, 2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[2, 3, 6],
             polePairs := #[(5, 4), (2, 3)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_64 : checkWordEmbed dict74 word_64 cf_64 = true := by native_decide
theorem red_64 : tangleDReducible dict74 word_64 cf_64.r = true := by native_decide
def entry_64 : TangleDEntry :=
  mkLinearDEntry 64 dict74 word_64 cf_64 dict74_valid emb_64 red_64
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_70 : DCheck18.Conf :=
  { name := "184.1306806", r := 11, m := 9,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7], #[0, 9, 10], #[1, 2], #[2, 3, 4], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_70 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 3, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3, 6, 7],
             polePairs := #[(5, 4)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (0, 1), (0, 0), (1, 6), (1, 7), (0, 2)] } }
theorem emb_70 : checkWordEmbed dict74 word_70 cf_70 = true := by native_decide
theorem red_70 : tangleDReducible dict74 word_70 cf_70.r = true := by native_decide
def entry_70 : TangleDEntry :=
  mkLinearDEntry 70 dict74 word_70 cf_70 dict74_valid emb_70 red_70
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_76 : DCheck18.Conf :=
  { name := "0.57693962", r := 10, m := 8,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 1, 4, 6, 7], #[4, 5, 7], #[1, 5, 6]] }
def bword_76 : BowtieWordSpec :=
  { rIdx1 := 0, tau1 := false, rIdx2 := 17, tau2 := false,
    rRingMap1 := #[4, 5, 6], rIntMap1 := #[0, 0, 4],
    rRingMap2 := #[4, 3, 2, 1, 0, 9, 8, 7, 6], rIntMap2 := #[0, 0, 4, 3, 0, 5, 6, 2, 1, 7],
    pinchGlobal := 4, owner := #[(1, 4), (1, 8), (1, 7), (1, 3), (0, 2), (1, 5), (1, 6), (1, 9)] }
theorem emb_76 : checkBowtieEmbed dict74 bword_76 cf_76 = true := by native_decide
theorem red_76 : bowtieDReducible dict74 bword_76 cf_76.r = true := by native_decide
def entry_76 : TangleDEntry :=
  mkBowtieDEntry 76 dict74 bword_76 cf_76 dict74_valid emb_76 red_76
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_82 : DCheck18.Conf :=
  { name := "126.1551602", r := 13, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_82 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true)], rIdx := 5, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[0]], mIntMaps := #[#[5, 6, 4]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[4, 5, 0, 3, 2, 1],
             polePairs := #[(6, 5), (4, 5)], owner := #[(2, 2), (2, 5), (2, 4), (2, 3), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_82 : checkWordEmbed dict74 word_82 cf_82 = true := by native_decide
def ms_82 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_82 : checkMarkedWordEmbed dict74 word_82 ms_82 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_82 = true := by native_decide
theorem red_82 : tangleCReducible dict74 word_82 ms_82 cf_82.r = true := by native_decide
def entry_82 : TangleCEntryM :=
  mkLinearCEntryM 82 dict74 word_82 ms_82 cf_82 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 2, 9, 2, 10, 0, 11, 12, 13, 14, 15, 16]
    dict74_valid emb_82 memb_82 red_82 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_83 : DCheck18.Conf :=
  { name := "482.431", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 11], #[4, 5, 6], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_83 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 11], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[9, 8, 7]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[4, 6, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (5, 2)] } }
theorem emb_83 : checkWordEmbed dict74 word_83 cf_83 = true := by native_decide
theorem red_83 : tangleDReducible dict74 word_83 cf_83.r = true := by native_decide
def entry_83 : TangleDEntry :=
  mkLinearDEntry 83 dict74 word_83 cf_83 dict74_valid emb_83 red_83
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_123 : DCheck18.Conf :=
  { name := "126.200", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0], #[8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_123 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[8, 7, 6], #[6], #[9, 8]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[0, 10, 9], rIntMap := #[4, 5, 6],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_123 : checkWordEmbed dict74 word_123 cf_123 = true := by native_decide
def ms_123 : MarkedSlotArgs :=
  { lEqR := [(0, 1)], lEqI := [(0, 1)],
    mEqT := #[[], [], []], mEqB := #[[(2, 1), (0, 2)], [], [(1, 1)]], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_123 : checkMarkedWordEmbed dict74 word_123 ms_123 [(6, 2), (8, 3)] [(0, 2), (3, 4)] cf_123 = true := by native_decide
theorem red_123 : tangleCReducible dict74 word_123 ms_123 cf_123.r = true := by native_decide
def entry_123 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 123 dict74 word_123 ms_123 cf_123 [(6, 2), (8, 3)] [(0, 2), (3, 4)] [0, 1, 0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 2, 12, 13]
      dict74_valid emb_123 memb_123 red_123 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_126 : DCheck18.Conf :=
  { name := "122.3700802", r := 12, m := 8,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_126 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 8, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0]], mBotMaps := #[#[5, 6, 7]], mIntMaps := #[#[5, 6, 4]],
             rRingMap := #[0, 1, 2, 3, 4, 5], rIntMap := #[5, 4, 0, 1, 2, 3],
             polePairs := #[(5, 6), (5, 4)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_126 : checkWordEmbed dict74 word_126 cf_126 = true := by native_decide
def ms_126 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_126 : checkMarkedWordEmbed dict74 word_126 ms_126 [] [(4, 6)] cf_126 = true := by native_decide
theorem red_126 : tangleCReducible dict74 word_126 ms_126 cf_126.r = true := by native_decide
def entry_126 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 126 dict74 word_126 ms_126 cf_126 [] [(4, 6)] [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_126 memb_126 red_126 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_142 : DCheck18.Conf :=
  { name := "126.8168", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_142 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[5]], mBotMaps := #[#[0], #[8, 9, 10, 11, 0]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4, 5]],
             rRingMap := #[6, 7, 8], rIntMap := #[3, 4, 6],
             polePairs := #[(2, 0), (3, 0), (3, 4)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (2, 3), (3, 2)] } }
theorem emb_142 : checkWordEmbed dict74 word_142 cf_142 = true := by native_decide
def ms_142 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(0, 2)], [(0, 0)]], mEqB := #[[], [(0, 2), (2, 2)]], mEqI := #[[], [(0, 2)]],
    rEqR := [(2, 1)], rEqI := [(0, 1)] }
theorem memb_142 : checkMarkedWordEmbed dict74 word_142 ms_142 [(5, 3), (8, 4), (10, 4)] [(3, 4)] cf_142 = true := by native_decide
theorem red_142 : tangleCReducible dict74 word_142 ms_142 cf_142.r = true := by native_decide
def entry_142 : TangleCEntryM :=
  mkLinearCEntryM 142 dict74 word_142 ms_142 cf_142 [(5, 3), (8, 4), (10, 4)] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3, 11, 12, 3, 13, 3, 14]
    dict74_valid emb_142 memb_142 red_142 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_151 : DCheck18.Conf :=
  { name := "126.3686402", r := 13, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_151 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false)], rIdx := 5, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[5, 6, 4]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[5, 4, 0, 1, 2, 3],
             polePairs := #[(5, 6), (5, 4)], owner := #[(2, 2), (2, 3), (2, 4), (2, 5), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_151 : checkWordEmbed dict74 word_151 cf_151 = true := by native_decide
def ms_151 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [(0, 2), (6, 2), (2, 4), (4, 4)], rEqI := [] }
theorem memb_151 : checkMarkedWordEmbed dict74 word_151 ms_151 [(0, 0), (6, 0), (2, 2), (4, 2)] [] cf_151 = true := by native_decide
theorem red_151 : tangleCReducible dict74 word_151 ms_151 cf_151.r = true := by native_decide
def entry_151 : TangleCEntryM :=
  mkLinearCEntryM 151 dict74 word_151 ms_151 cf_151 [(0, 0), (6, 0), (2, 2), (4, 2)] [] [0, 1, 2, 3, 4, 5, 6, 7, 0, 8, 2, 9, 2, 10, 0, 11, 12, 13, 14, 15, 16]
    dict74_valid emb_151 memb_151 red_151 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_155 : DCheck18.Conf :=
  { name := "196.22082", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8], #[0, 10, 11], #[2, 3, 4], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_155 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6, 7], #[7, 8], #[7]], mBotMaps := #[#[0, 1], #[0], #[0], #[10, 11, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_155 : checkWordEmbed dict74 word_155 cf_155 = true := by native_decide
theorem red_155 : tangleDReducible dict74 word_155 cf_155.r = true := by native_decide
def entry_155 : TangleDEntry :=
  mkLinearDEntry 155 dict74 word_155 cf_155 dict74_valid emb_155 red_155
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_177 : DCheck18.Conf :=
  { name := "2.1325780", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_177 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (0, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[2, 3, 4, 5, 6]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[0, 1, 2], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_177 : checkWordEmbed dict74 word_177 cf_177 = true := by native_decide
def ms_177 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(0, 2)] }
theorem memb_177 : checkMarkedWordEmbed dict74 word_177 ms_177 [] [(0, 1)] cf_177 = true := by native_decide
theorem red_177 : tangleCReducible dict74 word_177 ms_177 cf_177.r = true := by native_decide
def entry_177 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 177 dict74 word_177 ms_177 cf_177 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_177 memb_177 red_177 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_191 : DCheck18.Conf :=
  { name := "126.1368362", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_191 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (0, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[5, 6, 7], #[7, 8, 9], #[7]], mBotMaps := #[#[0], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_191 : checkWordEmbed dict74 word_191 cf_191 = true := by native_decide
def ms_191 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_191 : checkMarkedWordEmbed dict74 word_191 ms_191 [] [(0, 6)] cf_191 = true := by native_decide
theorem red_191 : tangleCReducible dict74 word_191 ms_191 cf_191.r = true := by native_decide
def entry_191 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 191 dict74 word_191 ms_191 cf_191 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_191 memb_191 red_191 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_207 : DCheck18.Conf :=
  { name := "188.22096", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[2, 3, 4], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2], #[2, 3], #[4, 5]] }
def word_207 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (4, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1], #[0], #[0], #[1, 2]], mBotMaps := #[#[8], #[6, 7, 8], #[4, 5, 6], #[4]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 7], #[2, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (5, 2), (3, 3), (0, 2)] } }
theorem emb_207 : checkWordEmbed dict74 word_207 cf_207 = true := by native_decide
theorem red_207 : tangleDReducible dict74 word_207 cf_207.r = true := by native_decide
def entry_207 : TangleDEntry :=
  mkLinearDEntry 207 dict74 word_207 cf_207 dict74_valid emb_207 red_207
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_220 : DCheck18.Conf :=
  { name := "122.3711966", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_220 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (2, true), (0, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0], #[0], #[0], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[5, 6, 7], #[3, 4, 5], #[2, 3]], mIntMaps := #[#[6, 7, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[0, 1, 2], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 7), (6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_220 : checkWordEmbed dict74 word_220 cf_220 = true := by native_decide
def ms_220 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_220 : checkMarkedWordEmbed dict74 word_220 ms_220 [] [(0, 5)] cf_220 = true := by native_decide
theorem red_220 : tangleCReducible dict74 word_220 ms_220 cf_220.r = true := by native_decide
def entry_220 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 220 dict74 word_220 ms_220 cf_220 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_220 memb_220 red_220 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_234 : DCheck18.Conf :=
  { name := "667.1028", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[8], #[8, 9], #[0, 12, 13], #[4, 5, 6], #[9, 10], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 7], #[0, 2, 4, 6], #[0, 3, 6, 8], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[4, 6]] }
def word_234 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (1, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 7, 6, 5, 4], lIntMap := #[5, 2, 7],
             mTopMaps := #[#[4, 3, 2], #[2, 1, 0], #[0], #[0, 13, 12], #[0]], mBotMaps := #[#[8], #[8], #[9, 8], #[8], #[10, 9]], mIntMaps := #[#[2, 5, 1], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[4, 6, 8],
             polePairs := #[(5, 2), (1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(2, 2), (1, 2), (0, 1), (3, 2), (4, 2), (0, 0), (5, 2), (0, 2), (6, 2)] } }
theorem emb_234 : checkWordEmbed dict74 word_234 cf_234 = true := by native_decide
def ms_234 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_234 : checkMarkedWordEmbed dict74 word_234 ms_234 [] [(2, 3)] cf_234 = true := by native_decide
theorem red_234 : tangleCReducible dict74 word_234 ms_234 cf_234.r = true := by native_decide
def entry_234 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 234 dict74 word_234 ms_234 cf_234 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_234 memb_234 red_234 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_243 : DCheck18.Conf :=
  { name := "122.62402", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_243 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10], #[0]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[5], #[8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_243 : checkWordEmbed dict74 word_243 cf_243 = true := by native_decide
theorem red_243 : tangleDReducible dict74 word_243 cf_243.r = true := by native_decide
def entry_243 : TangleDEntry :=
  mkLinearDEntry 243 dict74 word_243 cf_243 dict74_valid emb_243 red_243
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_256 : DCheck18.Conf :=
  { name := "128.8416", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_256 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12]], mBotMaps := #[#[8, 7, 6, 5, 4], #[10, 9, 8], #[8]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_256 : checkWordEmbed dict74 word_256 cf_256 = true := by native_decide
def ms_256 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_256 : checkMarkedWordEmbed dict74 word_256 ms_256 [] [(0, 3)] cf_256 = true := by native_decide
theorem red_256 : tangleCReducible dict74 word_256 ms_256 cf_256.r = true := by native_decide
def entry_256 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 256 dict74 word_256 ms_256 cf_256 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_256 memb_256 red_256 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_272 : DCheck18.Conf :=
  { name := "196.61682", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8], #[0, 11, 12], #[2, 3, 4], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7, 8], #[1, 2], #[4, 5, 8], #[5, 7]] }
def word_272 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0], #[1, 2]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[4, 5, 6], #[4]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[1, 2, 6],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (6, 2), (0, 1), (0, 2)] } }
theorem emb_272 : checkWordEmbed dict74 word_272 cf_272 = true := by native_decide
theorem red_272 : tangleDReducible dict74 word_272 cf_272.r = true := by native_decide
def entry_272 : TangleDEntry :=
  mkLinearDEntry 272 dict74 word_272 cf_272 dict74_valid emb_272 red_272
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_285 : DCheck18.Conf :=
  { name := "126.12846", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0], #[10, 11, 12], #[0, 12, 13], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 8], #[0, 4, 6, 7], #[4, 5, 7, 8], #[5, 6], #[4, 6]] }
def word_285 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7], #[7, 8], #[7], #[7]], mBotMaps := #[#[0], #[0], #[0], #[10, 11, 12, 13, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6, 7]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (4, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (4, 3), (5, 2)] } }
theorem emb_285 : checkWordEmbed dict74 word_285 cf_285 = true := by native_decide
def ms_285 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_285 : checkMarkedWordEmbed dict74 word_285 ms_285 [] [(0, 5)] cf_285 = true := by native_decide
theorem red_285 : tangleCReducible dict74 word_285 ms_285 cf_285.r = true := by native_decide
def entry_285 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 285 dict74 word_285 ms_285 cf_285 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_285 memb_285 red_285 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_297 : DCheck18.Conf :=
  { name := "257.22802", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3, 4], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 8], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2, 8], #[4, 5], #[2, 6]] }
def word_297 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[6, 2, 8],
             mTopMaps := #[#[2, 1], #[1, 0], #[0], #[0], #[0, 13, 12]], mBotMaps := #[#[6], #[6], #[8, 7], #[10, 9, 8], #[8]], mIntMaps := #[#[2, 6, 1], #[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 4, 7],
             polePairs := #[(6, 2), (1, 2), (0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(2, 2), (1, 2), (0, 1), (3, 2), (4, 2), (5, 2), (0, 0), (6, 2), (0, 2)] } }
theorem emb_297 : checkWordEmbed dict74 word_297 cf_297 = true := by native_decide
def ms_297 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(1, 2)], [(0, 1)], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_297 : checkMarkedWordEmbed dict74 word_297 ms_297 [(1, 1)] [(0, 3), (1, 2)] cf_297 = true := by native_decide
theorem red_297 : tangleCReducible dict74 word_297 ms_297 cf_297.r = true := by native_decide
def entry_297 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 297 dict74 word_297 ms_297 cf_297 [(1, 1)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_297 memb_297 red_297 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_312 : DCheck18.Conf :=
  { name := "3.520036", r := 14, m := 11,
    ringAdj := #[#[0], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 13], #[1, 2, 3], #[7, 8, 9], #[12, 13], #[9, 10, 11], #[11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8, 9, 10], #[0, 4, 8], #[1, 2], #[3, 4, 9], #[4, 5, 10], #[4, 7, 10], #[4, 8, 9]] }
def word_312 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true)], rIdx := 20, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[3], #[5, 6, 7]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[7, 8, 9, 10, 11, 12, 13, 0], rIntMap := #[0, 3, 4, 7, 5, 8, 10, 9],
             polePairs := #[(2, 1), (2, 0), (3, 0)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (3, 4), (0, 2), (3, 3), (3, 5), (3, 7), (3, 6)] } }
theorem emb_312 : checkWordEmbed dict74 word_312 cf_312 = true := by native_decide
theorem red_312 : tangleDReducible dict74 word_312 cf_312.r = true := by native_decide
def entry_312 : TangleDEntry :=
  mkLinearDEntry 312 dict74 word_312 cf_312 dict74_valid emb_312 red_312
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_332 : DCheck18.Conf :=
  { name := "7323.442806", r := 11, m := 9,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3], #[5, 6, 7], #[7, 8], #[0, 10], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_332 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(15, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[5, 6, 8],
             mTopMaps := #[#[7, 6, 5]], mBotMaps := #[#[3, 2, 1, 0]], mIntMaps := #[#[5, 6, 4, 3, 0, 2, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[4, 3, 7],
             polePairs := #[(5, 6), (4, 3)], owner := #[(1, 4), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_332 : checkWordEmbed dict74 word_332 cf_332 = true := by native_decide
theorem red_332 : tangleDReducible dict74 word_332 cf_332.r = true := by native_decide
def entry_332 : TangleDEntry :=
  mkLinearDEntry 332 dict74 word_332 cf_332 dict74_valid emb_332 red_332
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_347 : DCheck18.Conf :=
  { name := "7322.687602", r := 12, m := 9,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7, 8], #[0], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_347 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true)], rIdx := 6, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[7, 6, 8],
             mTopMaps := #[#[8, 7, 6]], mBotMaps := #[#[0]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 6, 0, 4, 3, 2, 1],
             polePairs := #[(7, 6), (5, 6)], owner := #[(2, 2), (2, 6), (2, 5), (2, 4), (2, 3), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_347 : checkWordEmbed dict74 word_347 cf_347 = true := by native_decide
theorem red_347 : tangleDReducible dict74 word_347 cf_347.r = true := by native_decide
def entry_347 : TangleDEntry :=
  mkLinearDEntry 347 dict74 word_347 cf_347 dict74_valid emb_347 red_347
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_354 : DCheck18.Conf :=
  { name := "7384.442806", r := 11, m := 10,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2], #[], #[5, 6, 7], #[7, 8], #[0, 10], #[2, 3], #[3, 4, 5], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 8], #[0, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_354 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 14, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[6, 5, 9],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 1, 2, 3, 4, 7, 8],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (1, 7), (1, 8), (0, 2)] } }
theorem emb_354 : checkWordEmbed dict74 word_354 cf_354 = true := by native_decide
theorem red_354 : tangleDReducible dict74 word_354 cf_354.r = true := by native_decide
def entry_354 : TangleDEntry :=
  mkLinearDEntry 354 dict74 word_354 cf_354 dict74_valid emb_354 red_354
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_364 : DCheck18.Conf :=
  { name := "7386.368", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7], #[7, 8], #[0, 10, 11], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_364 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, false), (4, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (3, 3), (0, 2)] } }
theorem emb_364 : checkWordEmbed dict74 word_364 cf_364 = true := by native_decide
def ms_364 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_364 : checkMarkedWordEmbed dict74 word_364 ms_364 [] [(3, 4)] cf_364 = true := by native_decide
theorem red_364 : tangleCReducible dict74 word_364 ms_364 cf_364.r = true := by native_decide
def entry_364 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 364 dict74 word_364 ms_364 cf_364 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_364 memb_364 red_364 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_383 : DCheck18.Conf :=
  { name := "7322.611", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 8], #[5, 8], #[5, 6, 7]] }
def word_383 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[8, 5, 7],
             mTopMaps := #[#[9, 8, 7], #[7, 6], #[6], #[6, 5], #[5, 4]], mBotMaps := #[#[0], #[0], #[2, 1, 0], #[0], #[0]], mIntMaps := #[#[5, 8, 6], #[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(8, 5), (6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(3, 2), (6, 2), (5, 2), (4, 2), (2, 2), (0, 1), (1, 2), (0, 2), (0, 0)] } }
theorem emb_383 : checkWordEmbed dict74 word_383 cf_383 = true := by native_decide
theorem red_383 : tangleDReducible dict74 word_383 cf_383.r = true := by native_decide
def entry_383 : TangleDEntry :=
  mkLinearDEntry 383 dict74 word_383 cf_383 dict74_valid emb_383 red_383
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_390 : DCheck18.Conf :=
  { name := "11046.443460", r := 12, m := 11,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7, 8], #[], #[0, 11], #[1, 2], #[2, 3, 4], #[8, 9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 8], #[0, 5, 9], #[0, 4, 6, 9, 10], #[0, 5, 10], #[1, 2, 8], #[2, 3, 7], #[4, 5, 10], #[5, 6, 9]] }
def bword_390 : BowtieWordSpec :=
  { rIdx1 := 3, tau1 := false, rIdx2 := 3, tau2 := false,
    rRingMap1 := #[0, 1, 2, 3, 4, 5, 6], rIntMap1 := #[0, 0, 0, 1, 2, 3, 7, 8],
    rRingMap2 := #[0, 11, 10, 9, 8, 7, 6], rIntMap2 := #[0, 0, 0, 6, 5, 4, 10, 9],
    pinchGlobal := 0, owner := #[(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 4), (1, 3), (0, 6), (0, 7), (1, 7), (1, 6)] }
theorem emb_390 : checkBowtieEmbed dict74 bword_390 cf_390 = true := by native_decide
theorem red_390 : bowtieDReducible dict74 bword_390 cf_390.r = true := by native_decide
def entry_390 : TangleDEntry :=
  mkBowtieDEntry 390 dict74 bword_390 cf_390 dict74_valid emb_390 red_390
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_400 : DCheck18.Conf :=
  { name := "11586.368", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[], #[8, 9], #[9, 10], #[0, 12, 13], #[3, 4], #[6, 7, 8], #[10, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7, 9], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2, 9], #[2, 3, 9], #[4, 5], #[2, 6, 7]] }
def word_400 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, false)], rIdx := 7, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[9], #[8, 9]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6, 7, 8], rIntMap := #[0, 3, 2, 7, 1, 6, 9],
             polePairs := #[(5, 4), (0, 4), (0, 3)], owner := #[(1, 2), (3, 4), (3, 2), (2, 2), (0, 1), (0, 0), (3, 5), (3, 3), (0, 2), (3, 6)] } }
theorem emb_400 : checkWordEmbed dict74 word_400 cf_400 = true := by native_decide
theorem red_400 : tangleDReducible dict74 word_400 cf_400.r = true := by native_decide
def entry_400 : TangleDEntry :=
  mkLinearDEntry 400 dict74 word_400 cf_400 dict74_valid emb_400 red_400
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_414 : DCheck18.Conf :=
  { name := "7322.1024", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_414 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10], #[0]], mBotMaps := #[#[6, 5], #[6], #[6], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_414 : checkWordEmbed dict74 word_414 cf_414 = true := by native_decide
def ms_414 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_414 : checkMarkedWordEmbed dict74 word_414 ms_414 [] [(0, 1)] cf_414 = true := by native_decide
theorem red_414 : tangleCReducible dict74 word_414 ms_414 cf_414.r = true := by native_decide
def entry_414 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 414 dict74 word_414 ms_414 cf_414 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_414 memb_414 red_414 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_429 : DCheck18.Conf :=
  { name := "7562.1023", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_429 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_429 : checkWordEmbed dict74 word_429 cf_429 = true := by native_decide
def ms_429 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_429 : checkMarkedWordEmbed dict74 word_429 ms_429 [] [(0, 3)] cf_429 = true := by native_decide
theorem red_429 : tangleCReducible dict74 word_429 ms_429 cf_429.r = true := by native_decide
def entry_429 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 429 dict74 word_429 ms_429 cf_429 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_429 memb_429 red_429 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_444 : DCheck18.Conf :=
  { name := "7322.1031", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_444 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_444 : checkWordEmbed dict74 word_444 cf_444 = true := by native_decide
def ms_444 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_444 : checkMarkedWordEmbed dict74 word_444 ms_444 [] [(4, 6)] cf_444 = true := by native_decide
theorem red_444 : tangleCReducible dict74 word_444 ms_444 cf_444.r = true := by native_decide
def entry_444 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 444 dict74 word_444 ms_444 cf_444 [] [(4, 6)] [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_444 memb_444 red_444 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_459 : DCheck18.Conf :=
  { name := "7566.1023", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_459 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_459 : checkWordEmbed dict74 word_459 cf_459 = true := by native_decide
def ms_459 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[(0, 2)], [(0, 0)], [(2, 1)], [(2, 2)]], mEqI := #[[(0, 2)], [(0, 1)], [], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_459 : checkMarkedWordEmbed dict74 word_459 ms_459 [(6, 2), (8, 4)] [(0, 2), (4, 5)] cf_459 = true := by native_decide
theorem red_459 : tangleCReducible dict74 word_459 ms_459 cf_459.r = true := by native_decide
def entry_459 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 459 dict74 word_459 ms_459 cf_459 [(6, 2), (8, 4)] [(0, 2), (4, 5)] [0, 1, 0, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 3, 13, 14, 15, 16]
      dict74_valid emb_459 memb_459 red_459 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_462 : DCheck18.Conf :=
  { name := "7587.123", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[], #[0, 11], #[8, 9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_462 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[8, 7, 6]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8], rIntMap := #[0, 3, 4, 6, 5, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 4), (2, 3), (2, 5)] } }
theorem emb_462 : checkWordEmbed dict74 word_462 cf_462 = true := by native_decide
def ms_462 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[(0, 2), (2, 2)]], mEqI := #[[(0, 2)]],
    rEqR := [(4, 1)], rEqI := [(0, 1)] }
theorem memb_462 : checkMarkedWordEmbed dict74 word_462 ms_462 [(6, 3), (8, 3)] [(0, 3)] cf_462 = true := by native_decide
theorem red_462 : tangleCReducible dict74 word_462 ms_462 cf_462.r = true := by native_decide
def entry_462 : TangleCEntryM :=
  mkLinearCEntryM 462 dict74 word_462 ms_462 cf_462 [(6, 3), (8, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16]
    dict74_valid emb_462 memb_462 red_462 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_475 : DCheck18.Conf :=
  { name := "7562.61682", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 11, 12], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_475 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[6, 7, 5], #[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 7), (6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_475 : checkWordEmbed dict74 word_475 cf_475 = true := by native_decide
def ms_475 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_475 : checkMarkedWordEmbed dict74 word_475 ms_475 [] [(0, 3)] cf_475 = true := by native_decide
theorem red_475 : tangleCReducible dict74 word_475 ms_475 cf_475.r = true := by native_decide
def entry_475 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 475 dict74 word_475 ms_475 cf_475 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_475 memb_475 red_475 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_500 : DCheck18.Conf :=
  { name := "7562.1091", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[0, 13], #[8, 9, 10], #[10, 11], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_500 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 13, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8, 9, 10], #[7, 8], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 7, 6], #[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (5, 6), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(3, 2), (6, 2), (5, 2), (4, 2), (2, 2), (0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_500 : checkWordEmbed dict74 word_500 cf_500 = true := by native_decide
def ms_500 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_500 : checkMarkedWordEmbed dict74 word_500 ms_500 [] [(0, 3)] cf_500 = true := by native_decide
theorem red_500 : tangleCReducible dict74 word_500 ms_500 cf_500.r = true := by native_decide
def entry_500 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 500 dict74 word_500 ms_500 cf_500 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_500 memb_500 red_500 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_520 : DCheck18.Conf :=
  { name := "7342.136", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[9, 10, 11], #[0, 11, 12], #[8, 9], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 7], #[0, 3, 5, 6], #[0, 4], #[3, 4, 7], #[3, 6]] }
def word_520 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (3, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5], lIntMap := #[3, 6, 7],
             mTopMaps := #[#[5], #[5], #[5, 4]], mBotMaps := #[#[11, 10, 9], #[2, 1, 0, 12, 11], #[0]], mIntMaps := #[#[3, 6, 4], #[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 6), (3, 4), (3, 0), (2, 0)], owner := #[(2, 2), (4, 2), (3, 2), (0, 0), (1, 2), (2, 3), (0, 1), (0, 2)] } }
theorem emb_520 : checkWordEmbed dict74 word_520 cf_520 = true := by native_decide
def ms_520 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(0, 2)], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [(2, 1)], rEqI := [] }
theorem memb_520 : checkMarkedWordEmbed dict74 word_520 ms_520 [(2, 0)] [(0, 4)] cf_520 = true := by native_decide
theorem red_520 : tangleCReducible dict74 word_520 ms_520 cf_520.r = true := by native_decide
def entry_520 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 520 dict74 word_520 ms_520 cf_520 [(2, 0)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_520 memb_520 red_520 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_532 : DCheck18.Conf :=
  { name := "219.22802", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[5, 6, 7], #[7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3], #[10, 11, 12], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 8], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2, 8], #[4, 5], #[2, 6]] }
def word_532 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[2, 6, 8],
             mTopMaps := #[#[5], #[5], #[7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[1, 2], #[0, 1], #[0], #[0], #[12, 13, 0]], mIntMaps := #[#[2, 6, 1], #[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 6), (2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(2, 2), (1, 2), (0, 0), (3, 2), (4, 2), (5, 2), (0, 1), (6, 2), (0, 2)] } }
theorem emb_532 : checkWordEmbed dict74 word_532 cf_532 = true := by native_decide
def ms_532 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(0, 0)], [(1, 2)], [(0, 1)], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_532 : checkMarkedWordEmbed dict74 word_532 ms_532 [(5, 2), (8, 3)] [(0, 2)] cf_532 = true := by native_decide
theorem red_532 : tangleCReducible dict74 word_532 ms_532 cf_532.r = true := by native_decide
def entry_532 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 532 dict74 word_532 ms_532 cf_532 [(5, 2), (8, 3)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 2, 15, 16, 17, 18, 19]
      dict74_valid emb_532 memb_532 red_532 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_544 : DCheck18.Conf :=
  { name := "11780.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8, 9], #[], #[0, 11, 12], #[3, 4, 5], #[9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_544 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (0, true)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5], #[7, 8, 9]], mBotMaps := #[#[0, 1, 2], #[0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[9, 10, 11, 12, 0], rIntMap := #[3, 0, 4, 5, 7, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (3, 3), (0, 2), (3, 4), (3, 5)] } }
theorem emb_544 : checkWordEmbed dict74 word_544 cf_544 = true := by native_decide
def ms_544 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2), (2, 2)]], mEqB := #[[], []], mEqI := #[[], [(0, 2)]],
    rEqR := [(0, 0)], rEqI := [(0, 1)] }
theorem memb_544 : checkMarkedWordEmbed dict74 word_544 ms_544 [(7, 3), (9, 3)] [(0, 3)] cf_544 = true := by native_decide
theorem red_544 : tangleCReducible dict74 word_544 ms_544 cf_544.r = true := by native_decide
def entry_544 : TangleCEntryM :=
  mkLinearCEntryM 544 dict74 word_544 ms_544 cf_544 [(7, 3), (9, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15, 0, 16, 17, 18]
    dict74_valid emb_544 memb_544 red_544 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_554 : DCheck18.Conf :=
  { name := "8403.8416", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[], #[7, 8, 9], #[9, 10, 11], #[0, 13], #[5, 6], #[6, 7], #[11, 12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 5, 8], #[0, 4, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_554 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (9, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9], lIntMap := #[5, 6, 9],
             mTopMaps := #[#[9], #[9, 8, 7], #[7, 6, 5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 2, 3, 8, 7]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (3, 3), (2, 2), (0, 0), (0, 1), (3, 5), (3, 4), (0, 2)] } }
theorem emb_554 : checkWordEmbed dict74 word_554 cf_554 = true := by native_decide
def ms_554 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(0, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_554 : checkMarkedWordEmbed dict74 word_554 ms_554 [] [(0, 3)] cf_554 = true := by native_decide
theorem red_554 : tangleCReducible dict74 word_554 ms_554 cf_554.r = true := by native_decide
def entry_554 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 554 dict74 word_554 ms_554 cf_554 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_554 memb_554 red_554 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_560 : DCheck18.Conf :=
  { name := "7372.123", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 11], #[9, 10], #[10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7, 8], #[4, 5, 6], #[3, 6]] }
def word_560 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(9, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6, 5], lIntMap := #[3, 6, 8],
             mTopMaps := #[#[5], #[5, 4]], mBotMaps := #[#[2, 1, 0, 11, 10], #[0]], mIntMaps := #[#[3, 6, 0, 4, 7, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 6), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (1, 3), (1, 5), (0, 1), (1, 4), (0, 2)] } }
theorem emb_560 : checkWordEmbed dict74 word_560 cf_560 = true := by native_decide
theorem red_560 : tangleDReducible dict74 word_560 cf_560.r = true := by native_decide
def entry_560 : TangleDEntry :=
  mkLinearDEntry 560 dict74 word_560 cf_560 dict74_valid emb_560 red_560
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_569 : DCheck18.Conf :=
  { name := "439322.126", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5]] }
def word_569 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5]],
             rRingMap := #[0, 10, 9], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_569 : checkWordEmbed dict74 word_569 cf_569 = true := by native_decide
def ms_569 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [] }
theorem memb_569 : checkMarkedWordEmbed dict74 word_569 ms_569 [] [(0, 1)] cf_569 = true := by native_decide
theorem red_569 : tangleCReducible dict74 word_569 ms_569 cf_569.r = true := by native_decide
def entry_569 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 569 dict74 word_569 ms_569 cf_569 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_569 memb_569 red_569 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_589 : DCheck18.Conf :=
  { name := "439322.22086", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_589 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (1, false), (0, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0], #[0, 12, 11]], mBotMaps := #[#[5, 4], #[6, 5], #[8, 7, 6], #[9, 8], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6], #[6, 0, 7]],
             rRingMap := #[11, 10, 9], rIntMap := #[7, 6, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (7, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_589 : checkWordEmbed dict74 word_589 cf_589 = true := by native_decide
theorem red_589 : tangleDReducible dict74 word_589 cf_589.r = true := by native_decide
def entry_589 : TangleDEntry :=
  mkLinearDEntry 589 dict74 word_589 cf_589 dict74_valid emb_589 red_589
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_591 : DCheck18.Conf :=
  { name := "453723.364", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7], #[], #[0, 10, 11], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_591 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[7, 6], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 11, 10, 9, 8, 7], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_591 : checkWordEmbed dict74 word_591 cf_591 = true := by native_decide
def ms_591 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_591 : checkMarkedWordEmbed dict74 word_591 ms_591 [] [(0, 3)] cf_591 = true := by native_decide
theorem red_591 : tangleCReducible dict74 word_591 ms_591 cf_591.r = true := by native_decide
def entry_591 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 591 dict74 word_591 ms_591 cf_591 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_591 memb_591 red_591 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_615 : DCheck18.Conf :=
  { name := "440823.126", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[10, 11], #[0, 11, 12], #[7, 8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6, 8], #[0, 5], #[3, 4, 8], #[4, 5, 7]] }
def word_615 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(6, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[5, 6, 7, 8, 9, 10], #[4, 5]], mIntMaps := #[#[0, 5, 3, 4, 8, 7], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 3), (0, 2)], owner := #[(0, 0), (3, 2), (2, 2), (1, 2), (1, 3), (0, 1), (0, 2), (1, 5), (1, 4)] } }
theorem emb_615 : checkWordEmbed dict74 word_615 cf_615 = true := by native_decide
theorem red_615 : tangleDReducible dict74 word_615 cf_615.r = true := by native_decide
def entry_615 : TangleDEntry :=
  mkLinearDEntry 615 dict74 word_615 cf_615 dict74_valid emb_615 red_615
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch07_D_586 : List TangleDEntry := [entry_5, entry_16, entry_23, entry_50, entry_64, entry_70, entry_76, entry_83, entry_155, entry_207, entry_243, entry_272, entry_312, entry_332, entry_347, entry_354, entry_383, entry_390, entry_400, entry_560, entry_589, entry_615]
def batch07_C_586 : List TangleCEntry := []
def batch07_CF_586 : List TangleCEntryF := [entry_123, entry_126, entry_177, entry_191, entry_220, entry_234, entry_256, entry_285, entry_297, entry_364, entry_414, entry_429, entry_444, entry_459, entry_475, entry_500, entry_520, entry_532, entry_554, entry_569, entry_591]
def batch07_CM_586 : List TangleCEntryM := [entry_28, entry_82, entry_142, entry_151, entry_462, entry_544]

def batch07_D_585 : List TangleDEntry := [entry_5, entry_16, entry_23, entry_50, entry_64, entry_70, entry_76, entry_83, entry_155, entry_207, entry_243, entry_272, entry_312, entry_332, entry_347, entry_354, entry_383, entry_390, entry_400, entry_560, entry_589, entry_615]
def batch07_C_585 : List TangleCEntry := []
def batch07_CF_585 : List TangleCEntryF := [entry_123, entry_126, entry_177, entry_191, entry_220, entry_234, entry_256, entry_285, entry_297, entry_364, entry_414, entry_429, entry_444, entry_459, entry_475, entry_500, entry_520, entry_532, entry_554, entry_569, entry_591]
def batch07_CM_585 : List TangleCEntryM := [entry_28, entry_82, entry_142, entry_151, entry_462, entry_544]

end TangleCerts
