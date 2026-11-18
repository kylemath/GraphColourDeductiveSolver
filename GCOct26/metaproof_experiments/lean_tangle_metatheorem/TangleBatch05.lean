import TangleTables74

/-! # TangleBatch05: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_4 : DCheck18.Conf :=
  { name := "0.453962", r := 8, m := 5,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[0, 6, 7]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3]] }
def word_4 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6]], mBotMaps := #[#[0]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[6, 7, 0], rIntMap := #[3, 0, 4],
             polePairs := #[(2, 0), (3, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2)] } }
theorem emb_4 : checkWordEmbed dict74 word_4 cf_4 = true := by native_decide
theorem red_4 : tangleDReducible dict74 word_4 cf_4.r = true := by native_decide
def entry_4 : TangleDEntry :=
  mkLinearDEntry 4 dict74 word_4 cf_4 dict74_valid emb_4 red_4
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_14 : DCheck18.Conf :=
  { name := "3.1324806", r := 11, m := 7,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[0, 9, 10], #[1, 2, 3], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_14 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(5, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10, 0], lIntMap := #[4, 3, 6],
             mTopMaps := #[#[0, 1]], mBotMaps := #[#[3, 4, 5]], mIntMaps := #[#[4, 3, 1, 2, 0]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 3), (1, 2)], owner := #[(1, 4), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_14 : checkWordEmbed dict74 word_14 cf_14 = true := by native_decide
def ms_14 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)]], mEqB := #[[(2, 1)]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_14 : checkMarkedWordEmbed dict74 word_14 ms_14 [(0, 4), (5, 3), (7, 3), (9, 4)] [] cf_14 = true := by native_decide
theorem red_14 : tangleCReducible dict74 word_14 ms_14 cf_14.r = true := by native_decide
def entry_14 : TangleCEntryM :=
  mkLinearCEntryM 14 dict74 word_14 ms_14 cf_14 [(0, 4), (5, 3), (7, 3), (9, 4)] [] [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 3, 11, 3, 12, 4, 13]
    dict74_valid emb_14 memb_14 red_14 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_18 : DCheck18.Conf :=
  { name := "2.79077962", r := 10, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5]] }
def bword_18 : BowtieWordSpec :=
  { rIdx1 := 0, tau1 := false, rIdx2 := 24, tau2 := false,
    rRingMap1 := #[2, 3, 4], rIntMap1 := #[0, 0, 3],
    rRingMap2 := #[2, 1, 0, 9, 8, 7, 6, 5, 4], rIntMap2 := #[0, 0, 3, 2, 0, 4, 1, 6, 5],
    pinchGlobal := 3, owner := #[(1, 4), (1, 6), (1, 3), (0, 2), (1, 5), (1, 8), (1, 7)] }
theorem emb_18 : checkBowtieEmbed dict74 bword_18 cf_18 = true := by native_decide
theorem red_18 : bowtieDReducible dict74 bword_18 cf_18.r = true := by native_decide
def entry_18 : TangleDEntry :=
  mkBowtieDEntry 18 dict74 bword_18 cf_18 dict74_valid emb_18 red_18
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_45 : DCheck18.Conf :=
  { name := "182.1310580", r := 10, m := 9,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5], #[], #[0, 8, 9], #[1, 2, 3], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_45 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 3, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 0], rIntMap := #[2, 1, 0, 3, 4, 5, 7, 8],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5), (0, 2), (1, 6), (1, 7)] } }
theorem emb_45 : checkWordEmbed dict74 word_45 cf_45 = true := by native_decide
theorem red_45 : tangleDReducible dict74 word_45 cf_45.r = true := by native_decide
def entry_45 : TangleDEntry :=
  mkLinearDEntry 45 dict74 word_45 cf_45 dict74_valid emb_45 red_45
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_48 : DCheck18.Conf :=
  { name := "2.454806", r := 11, m := 7,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[8, 9], #[0, 9, 10], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_48 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5, 4], lIntMap := #[3, 4, 6],
             mTopMaps := #[#[4], #[4, 3, 2]], mBotMaps := #[#[0, 10, 9], #[0]], mIntMaps := #[#[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 4), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (0, 1), (1, 3), (0, 2)] } }
theorem emb_48 : checkWordEmbed dict74 word_48 cf_48 = true := by native_decide
def ms_48 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_48 : checkMarkedWordEmbed dict74 word_48 ms_48 [] [(0, 3)] cf_48 = true := by native_decide
theorem red_48 : tangleCReducible dict74 word_48 ms_48 cf_48.r = true := by native_decide
def entry_48 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 48 dict74 word_48 ms_48 cf_48 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_48 memb_48 red_48 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_60 : DCheck18.Conf :=
  { name := "482.368", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0, 9, 10], #[4, 5, 6], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_60 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0, 10, 9]], mBotMaps := #[#[6], #[7, 6], #[6]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4]],
             rRingMap := #[9, 8, 7], rIntMap := #[4, 3, 6],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2)] } }
theorem emb_60 : checkWordEmbed dict74 word_60 cf_60 = true := by native_decide
theorem red_60 : tangleDReducible dict74 word_60 cf_60.r = true := by native_decide
def entry_60 : TangleDEntry :=
  mkLinearDEntry 60 dict74 word_60 cf_60 dict74_valid emb_60 red_60
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_62 : DCheck18.Conf :=
  { name := "3.3700806", r := 12, m := 8,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[0, 10, 11], #[1, 2, 3], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_62 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (5, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1]], mBotMaps := #[#[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 6, 3], #[4, 3, 1, 2, 0]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (1, 2)], owner := #[(2, 4), (2, 2), (2, 3), (1, 2), (0, 0), (3, 2), (0, 1), (0, 2)] } }
theorem emb_62 : checkWordEmbed dict74 word_62 cf_62 = true := by native_decide
def ms_62 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_62 : checkMarkedWordEmbed dict74 word_62 ms_62 [] [(3, 6)] cf_62 = true := by native_decide
theorem red_62 : tangleCReducible dict74 word_62 ms_62 cf_62.r = true := by native_decide
def entry_62 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 62 dict74 word_62 ms_62 cf_62 [] [(3, 6)] [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_62 memb_62 red_62 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_79 : DCheck18.Conf :=
  { name := "2.1609562", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 11], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_79 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (2, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[7, 6, 5], #[5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_79 : checkWordEmbed dict74 word_79 cf_79 = true := by native_decide
def ms_79 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_79 : checkMarkedWordEmbed dict74 word_79 ms_79 [] [(0, 5)] cf_79 = true := by native_decide
theorem red_79 : tangleCReducible dict74 word_79 ms_79 cf_79.r = true := by native_decide
def entry_79 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 79 dict74 word_79 ms_79 cf_79 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_79 memb_79 red_79 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_99 : DCheck18.Conf :=
  { name := "122.79077966", r := 12, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 1, 6]] }
theorem red_99 : wheelDReducible cf_99 = true := by native_decide
def entry_99 : TangleDEntry :=
  mkWheelDEntry 99 cf_99 red_99 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_105 : DCheck18.Conf :=
  { name := "482.611", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6], #[6, 7], #[0], #[4, 5, 6], #[7, 8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 8], #[4, 8], #[4, 6, 7]] }
def word_105 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (2, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[2, 1, 0], #[0], #[0], #[0], #[0]], mBotMaps := #[#[6], #[7, 6], #[6], #[9, 8, 7], #[11, 10, 9]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6], #[4, 6, 8]],
             rRingMap := #[0, 12, 11], rIntMap := #[4, 8, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (4, 3), (4, 6), (4, 8)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (0, 2), (4, 2), (6, 2), (5, 2)] } }
theorem emb_105 : checkWordEmbed dict74 word_105 cf_105 = true := by native_decide
theorem red_105 : tangleDReducible dict74 word_105 cf_105.r = true := by native_decide
def entry_105 : TangleDEntry :=
  mkLinearDEntry 105 dict74 word_105 cf_105 dict74_valid emb_105 red_105
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_121 : DCheck18.Conf :=
  { name := "122.22802", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_121 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10, 9]], mBotMaps := #[#[5, 4], #[7, 6, 5], #[5]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 8, 7], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_121 : checkWordEmbed dict74 word_121 cf_121 = true := by native_decide
def ms_121 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [] }
theorem memb_121 : checkMarkedWordEmbed dict74 word_121 ms_121 [] [(0, 1)] cf_121 = true := by native_decide
theorem red_121 : tangleCReducible dict74 word_121 ms_121 cf_121.r = true := by native_decide
def entry_121 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 121 dict74 word_121 ms_121 cf_121 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_121 memb_121 red_121 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_140 : DCheck18.Conf :=
  { name := "126.1024", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_140 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 11, 0], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[0], #[0, 1, 2], #[0]], mBotMaps := #[#[6], #[6], #[4, 5, 6]], mIntMaps := #[#[4, 5, 3], #[3, 4, 0], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(4, 5), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_140 : checkWordEmbed dict74 word_140 cf_140 = true := by native_decide
def ms_140 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_140 : checkMarkedWordEmbed dict74 word_140 ms_140 [] [(0, 3)] cf_140 = true := by native_decide
theorem red_140 : tangleCReducible dict74 word_140 ms_140 cf_140.r = true := by native_decide
def entry_140 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 140 dict74 word_140 ms_140 cf_140 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_140 memb_140 red_140 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_153 : DCheck18.Conf :=
  { name := "196.428", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8], #[0, 11], #[3, 4, 5], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_153 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[7, 8], #[7], #[5, 6, 7], #[5]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_153 : checkWordEmbed dict74 word_153 cf_153 = true := by native_decide
theorem red_153 : tangleDReducible dict74 word_153 cf_153.r = true := by native_decide
def entry_153 : TangleDEntry :=
  mkLinearDEntry 153 dict74 word_153 cf_153 dict74_valid emb_153 red_153
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_170 : DCheck18.Conf :=
  { name := "182.3701280", r := 13, m := 10,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[8], #[0, 11, 12], #[1, 2, 3], #[6, 7, 8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[1, 2], #[3, 4], #[4, 5, 9], #[5, 8]] }
def word_170 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(18, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 7, 6, 5, 4], lIntMap := #[3, 4, 7],
             mTopMaps := #[#[4, 3, 2, 1, 0, 12, 11], #[0]], mBotMaps := #[#[8], #[9, 8]], mIntMaps := #[#[4, 3, 5, 0, 1, 2, 6], #[5, 4, 8]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 8, 9],
             polePairs := #[(3, 4), (5, 4), (5, 8)], owner := #[(1, 3), (1, 4), (1, 5), (0, 0), (0, 1), (1, 2), (1, 6), (0, 2), (2, 2), (3, 2)] } }
theorem emb_170 : checkWordEmbed dict74 word_170 cf_170 = true := by native_decide
theorem red_170 : tangleDReducible dict74 word_170 cf_170.r = true := by native_decide
def entry_170 : TangleDEntry :=
  mkLinearDEntry 170 dict74 word_170 cf_170 dict74_valid emb_170 red_170
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_189 : DCheck18.Conf :=
  { name := "126.490086", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_189 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7], #[6]], mBotMaps := #[#[0], #[0], #[9, 10, 11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5, 6]],
             rRingMap := #[7, 8, 9], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (4, 2)] } }
theorem emb_189 : checkWordEmbed dict74 word_189 cf_189 = true := by native_decide
def ms_189 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_189 : checkMarkedWordEmbed dict74 word_189 ms_189 [] [(0, 5)] cf_189 = true := by native_decide
theorem red_189 : tangleCReducible dict74 word_189 ms_189 cf_189.r = true := by native_decide
def entry_189 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 189 dict74 word_189 ms_189 cf_189 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_189 memb_189 red_189 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_204 : DCheck18.Conf :=
  { name := "128.22156", r := 13, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[6, 7, 8], #[8], #[0, 11, 12], #[4, 5, 6], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7, 8], #[0, 4, 7], #[2, 3], #[4, 5, 8], #[4, 7]] }
def word_204 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (2, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[11, 10]], mBotMaps := #[#[8, 7, 6, 5, 4], #[8], #[8], #[8]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5], #[4, 5, 7]],
             rRingMap := #[10, 9, 8], rIntMap := #[7, 4, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (7, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2), (5, 2)] } }
theorem emb_204 : checkWordEmbed dict74 word_204 cf_204 = true := by native_decide
def ms_204 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_204 : checkMarkedWordEmbed dict74 word_204 ms_204 [] [(0, 3)] cf_204 = true := by native_decide
theorem red_204 : tangleCReducible dict74 word_204 ms_204 cf_204.r = true := by native_decide
def entry_204 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 204 dict74 word_204 ms_204 cf_204 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_204 memb_204 red_204 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_216 : DCheck18.Conf :=
  { name := "209.1324802", r := 14, m := 10,
    ringAdj := #[#[0, 8], #[0, 1], #[3], #[7, 8], #[8, 9, 10], #[0, 12, 13], #[1, 2, 3], #[5, 6, 7], #[10, 11, 12], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7, 9], #[0, 2, 7], #[0, 5, 8], #[0, 4, 8], #[1, 2], #[2, 3, 9], #[4, 5], #[2, 7]] }
def word_216 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (19, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[3, 4, 5, 6, 7], lIntMap := #[7, 2, 9],
             mTopMaps := #[#[7, 8], #[8, 9, 10, 11, 12, 13, 0, 1]], mBotMaps := #[#[3], #[3]], mIntMaps := #[#[2, 7, 3], #[2, 3, 1, 0, 5, 4, 8]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 6],
             polePairs := #[(7, 2), (3, 2), (1, 2)], owner := #[(2, 3), (2, 2), (0, 1), (1, 2), (2, 5), (2, 4), (3, 2), (0, 0), (2, 6), (0, 2)] } }
theorem emb_216 : checkWordEmbed dict74 word_216 cf_216 = true := by native_decide
def ms_216 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(4, 4), (6, 4), (0, 5), (2, 5)]], mEqB := #[[], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_216 : checkMarkedWordEmbed dict74 word_216 ms_216 [(0, 5), (8, 4), (10, 4), (12, 5)] [] cf_216 = true := by native_decide
theorem red_216 : tangleCReducible dict74 word_216 ms_216 cf_216.r = true := by native_decide
def entry_216 : TangleCEntryM :=
  mkLinearCEntryM 216 dict74 word_216 ms_216 cf_216 [(0, 5), (8, 4), (10, 4), (12, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 15, 16, 4, 17, 4, 18, 5, 19]
    dict74_valid emb_216 memb_216 red_216 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_232 : DCheck18.Conf :=
  { name := "486.22926", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[3, 4, 5], #[11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 7], #[1, 2], #[4, 5, 8], #[4, 7]] }
def word_232 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[12, 11, 10, 9, 8], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[8], #[8], #[8, 7, 6], #[6, 5], #[5]], mBotMaps := #[#[0, 13, 12], #[1, 0], #[0], #[0], #[3, 2, 1]], mIntMaps := #[#[4, 7, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[5, 4, 3], rIntMap := #[2, 1, 6],
             polePairs := #[(4, 7), (4, 5), (4, 0), (3, 0), (2, 0), (2, 1)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (6, 2), (0, 1), (0, 2)] } }
theorem emb_232 : checkWordEmbed dict74 word_232 cf_232 = true := by native_decide
def ms_232 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_232 : checkMarkedWordEmbed dict74 word_232 ms_232 [] [(0, 1)] cf_232 = true := by native_decide
theorem red_232 : tangleCReducible dict74 word_232 ms_232 cf_232.r = true := by native_decide
def entry_232 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 232 dict74 word_232 ms_232 cf_232 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_232 memb_232 red_232 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_235 : DCheck18.Conf :=
  { name := "0.174369782", r := 12, m := 10,
    ringAdj := #[#[], #[0], #[0], #[2, 3, 4], #[4, 5, 6], #[], #[0, 1, 2], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 8], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 1, 4, 7, 8, 9], #[2, 3], #[4, 5, 9], #[1, 5, 9], #[5, 7, 8]] }
def word_235 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[], rIdx := 25, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[3, 2, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 6, 7, 8, 9, 10, 11, 0], rIntMap := #[2, 3, 0, 4, 1, 5, 7, 8, 9],
             polePairs := #[(3, 2)], owner := #[(1, 2), (1, 4), (0, 1), (0, 0), (1, 3), (1, 5), (0, 2), (1, 6), (1, 7), (1, 8)] } }
theorem emb_235 : checkWordEmbed dict74 word_235 cf_235 = true := by native_decide
theorem red_235 : tangleDReducible dict74 word_235 cf_235.r = true := by native_decide
def entry_235 : TangleDEntry :=
  mkLinearDEntry 235 dict74 word_235 cf_235 dict74_valid emb_235 red_235
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_254 : DCheck18.Conf :=
  { name := "122.454580", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[7, 8, 9], #[9, 10, 11], #[0, 11, 12], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6], #[0, 5], #[3, 4]] }
def word_254 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (3, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[5, 0, 6],
             mTopMaps := #[#[9, 8, 7], #[7, 6, 5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 5, 4], #[0, 4, 3, 7], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(0, 1), (4, 2), (3, 2), (2, 2), (1, 2), (0, 0), (0, 2), (2, 3)] } }
theorem emb_254 : checkWordEmbed dict74 word_254 cf_254 = true := by native_decide
def ms_254 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_254 : checkMarkedWordEmbed dict74 word_254 ms_254 [] [(0, 4)] cf_254 = true := by native_decide
theorem red_254 : tangleCReducible dict74 word_254 ms_254 cf_254.r = true := by native_decide
def entry_254 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 254 dict74 word_254 ms_254 cf_254 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_254 memb_254 red_254 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_270 : DCheck18.Conf :=
  { name := "182.1107", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5], #[5, 6, 7], #[0, 12], #[3, 4, 5], #[7, 8, 9], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_270 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (0, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[0], #[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[7, 8, 9], #[5, 6, 7], #[5], #[5], #[5]], mIntMaps := #[#[4, 7, 6], #[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 7), (4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(3, 2), (5, 2), (4, 2), (2, 2), (0, 0), (6, 2), (1, 2), (0, 1), (0, 2)] } }
theorem emb_270 : checkWordEmbed dict74 word_270 cf_270 = true := by native_decide
def ms_270 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(0, 2)], [(0, 0)], [(0, 2)]], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_270 : checkMarkedWordEmbed dict74 word_270 ms_270 [(0, 0), (2, 1)] [(0, 3), (1, 2)] cf_270 = true := by native_decide
theorem red_270 : tangleCReducible dict74 word_270 ms_270 cf_270.r = true := by native_decide
def entry_270 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 270 dict74 word_270 ms_270 cf_270 [(0, 0), (2, 1)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 0, 7, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_270 memb_270 red_270 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_282 : DCheck18.Conf :=
  { name := "122.62946", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 12, 13], #[9, 10], #[10, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 8], #[0, 4, 6, 7], #[4, 5, 7, 8], #[5, 6], #[4, 6]] }
def word_282 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6], lIntMap := #[4, 6, 8],
             mTopMaps := #[#[6], #[6], #[6, 5, 4], #[4, 3]], mBotMaps := #[#[0, 13, 12, 11, 10], #[1, 0], #[0], #[0]], mIntMaps := #[#[4, 6, 5, 7], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 6), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (0, 1), (1, 3), (0, 2)] } }
theorem emb_282 : checkWordEmbed dict74 word_282 cf_282 = true := by native_decide
def ms_282 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_282 : checkMarkedWordEmbed dict74 word_282 ms_282 [] [(0, 5)] cf_282 = true := by native_decide
theorem red_282 : tangleCReducible dict74 word_282 ms_282 cf_282.r = true := by native_decide
def entry_282 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 282 dict74 word_282 ms_282 cf_282 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_282 memb_282 red_282 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_295 : DCheck18.Conf :=
  { name := "197.22806", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3], #[10, 11, 12], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 8], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2, 8], #[4, 5], #[2, 6]] }
def word_295 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (1, false), (0, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6], lIntMap := #[2, 6, 8],
             mTopMaps := #[#[5], #[5], #[6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[1, 2], #[0, 1], #[0], #[0], #[12, 13, 0]], mIntMaps := #[#[2, 6, 1], #[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 6), (2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(2, 2), (1, 2), (0, 0), (3, 2), (4, 2), (5, 2), (0, 1), (6, 2), (0, 2)] } }
theorem emb_295 : checkWordEmbed dict74 word_295 cf_295 = true := by native_decide
def ms_295 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_295 : checkMarkedWordEmbed dict74 word_295 ms_295 [] [(0, 5)] cf_295 = true := by native_decide
theorem red_295 : tangleCReducible dict74 word_295 ms_295 cf_295.r = true := by native_decide
def entry_295 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 295 dict74 word_295 ms_295 cf_295 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_295 memb_295 red_295 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_310 : DCheck18.Conf :=
  { name := "483.1368376", r := 14, m := 10,
    ringAdj := #[#[0], #[0, 1, 2], #[], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3], #[3, 4], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 4, 8], #[0, 3, 5], #[0, 4, 6, 9], #[0, 5, 9], #[1, 2, 8], #[2, 3, 7], #[5, 6]] }
def word_310 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (0, true)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 9],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3]],
             rRingMap := #[4, 3, 2, 1, 0], rIntMap := #[3, 0, 2, 1, 8, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0)], owner := #[(1, 2), (4, 3), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (4, 5), (4, 4), (0, 2)] } }
theorem emb_310 : checkWordEmbed dict74 word_310 cf_310 = true := by native_decide
def ms_310 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_310 : checkMarkedWordEmbed dict74 word_310 ms_310 [] [(0, 6)] cf_310 = true := by native_decide
theorem red_310 : tangleCReducible dict74 word_310 ms_310 cf_310.r = true := by native_decide
def entry_310 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 310 dict74 word_310 ms_310 cf_310 [] [(0, 6)] [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_310 memb_310 red_310 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_330 : DCheck18.Conf :=
  { name := "7322.1306802", r := 11, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_330 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 6, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (0, 2)] } }
theorem emb_330 : checkWordEmbed dict74 word_330 cf_330 = true := by native_decide
theorem red_330 : tangleDReducible dict74 word_330 cf_330.r = true := by native_decide
def entry_330 : TangleDEntry :=
  mkLinearDEntry 330 dict74 word_330 cf_330 dict74_valid emb_330 red_330
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_343 : DCheck18.Conf :=
  { name := "7323.364", r := 10, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[], #[0, 8, 9], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_343 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 9, 8, 7, 6, 5], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_343 : checkWordEmbed dict74 word_343 cf_343 = true := by native_decide
theorem red_343 : tangleDReducible dict74 word_343 cf_343.r = true := by native_decide
def entry_343 : TangleDEntry :=
  mkLinearDEntry 343 dict74 word_343 cf_343 dict74_valid emb_343 red_343
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_345 : DCheck18.Conf :=
  { name := "7326.1306802", r := 12, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3], #[0, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_345 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 10, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 1, 2, 3, 4],
             polePairs := #[(6, 5)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (0, 1), (0, 0), (0, 2)] } }
theorem emb_345 : checkWordEmbed dict74 word_345 cf_345 = true := by native_decide
def ms_345 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 3)] }
theorem memb_345 : checkMarkedWordEmbed dict74 word_345 ms_345 [] [(0, 1)] cf_345 = true := by native_decide
theorem red_345 : tangleCReducible dict74 word_345 ms_345 cf_345.r = true := by native_decide
def entry_345 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 345 dict74 word_345 ms_345 cf_345 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_345 memb_345 red_345 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_348 : DCheck18.Conf :=
  { name := "7322.1307280", r := 11, m := 9,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[], #[0, 9, 10], #[7, 8], #[8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5, 7], #[0, 4, 6, 7, 8], #[0, 5, 8], #[4, 5, 8], #[5, 6, 7]] }
def word_348 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(0, true), (37, true)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[3, 4, 5], #[5, 6, 7]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[7, 8, 9, 10, 0], rIntMap := #[4, 0, 5, 6, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (3, 4), (3, 5)] } }
theorem emb_348 : checkWordEmbed dict74 word_348 cf_348 = true := by native_decide
theorem red_348 : tangleDReducible dict74 word_348 cf_348.r = true := by native_decide
def entry_348 : TangleDEntry :=
  mkLinearDEntry 348 dict74 word_348 cf_348 dict74_valid emb_348 red_348
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_361 : DCheck18.Conf :=
  { name := "7326.369", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[0, 10, 11], #[9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_361 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (2, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10], #[10, 9]], mBotMaps := #[#[7, 6, 5], #[7], #[7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_361 : checkWordEmbed dict74 word_361 cf_361 = true := by native_decide
def ms_361 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_361 : checkMarkedWordEmbed dict74 word_361 ms_361 [] [(3, 4)] cf_361 = true := by native_decide
theorem red_361 : tangleCReducible dict74 word_361 ms_361 cf_361.r = true := by native_decide
def entry_361 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 361 dict74 word_361 ms_361 cf_361 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_361 memb_361 red_361 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_380 : DCheck18.Conf :=
  { name := "7566.22082", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_380 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1], #[0], #[0], #[0]], mBotMaps := #[#[8], #[7, 8], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_380 : checkWordEmbed dict74 word_380 cf_380 = true := by native_decide
def ms_380 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_380 : checkMarkedWordEmbed dict74 word_380 ms_380 [] [(0, 4)] cf_380 = true := by native_decide
theorem red_380 : tangleCReducible dict74 word_380 ms_380 cf_380.r = true := by native_decide
def entry_380 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 380 dict74 word_380 ms_380 cf_380 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_380 memb_380 red_380 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_388 : DCheck18.Conf :=
  { name := "29163.364", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7], #[7], #[], #[0, 10, 11], #[4, 5, 6], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4, 8], #[4, 5, 7]] }
def word_388 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[7, 6, 5, 4, 3, 2], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[2, 1, 0], #[0]], mBotMaps := #[#[6], #[7]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8, 7], rIntMap := #[3, 0, 4, 5, 7, 8],
             polePairs := #[(1, 2), (0, 2), (0, 3)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (3, 3), (0, 2), (3, 4), (3, 5)] } }
theorem emb_388 : checkWordEmbed dict74 word_388 cf_388 = true := by native_decide
theorem red_388 : tangleDReducible dict74 word_388 cf_388.r = true := by native_decide
def entry_388 : TangleDEntry :=
  mkLinearDEntry 388 dict74 word_388 cf_388 dict74_valid emb_388 red_388
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_397 : DCheck18.Conf :=
  { name := "7326.611", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0], #[8, 9, 10], #[0, 12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7, 8], #[4, 5, 8], #[5, 8], #[5, 6, 7]] }
def word_397 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, true), (0, false), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[8, 5, 7],
             mTopMaps := #[#[10, 9, 8], #[8, 7], #[7], #[7, 6, 5], #[5, 4]], mBotMaps := #[#[0], #[0], #[2, 1, 0], #[0], #[0]], mIntMaps := #[#[5, 8, 6], #[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(8, 5), (6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(3, 2), (6, 2), (5, 2), (4, 2), (2, 2), (0, 1), (1, 2), (0, 2), (0, 0)] } }
theorem emb_397 : checkWordEmbed dict74 word_397 cf_397 = true := by native_decide
theorem red_397 : tangleDReducible dict74 word_397 cf_397.r = true := by native_decide
def entry_397 : TangleDEntry :=
  mkLinearDEntry 397 dict74 word_397 cf_397 dict74_valid emb_397 red_397
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_412 : DCheck18.Conf :=
  { name := "7322.149", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 11], #[9, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_412 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11], #[11, 10, 9]], mBotMaps := #[#[6, 5], #[7, 6], #[6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[9, 8, 7], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_412 : checkWordEmbed dict74 word_412 cf_412 = true := by native_decide
def ms_412 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_412 : checkMarkedWordEmbed dict74 word_412 ms_412 [] [(0, 5)] cf_412 = true := by native_decide
theorem red_412 : tangleCReducible dict74 word_412 ms_412 cf_412.r = true := by native_decide
def entry_412 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 412 dict74 word_412 ms_412 cf_412 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_412 memb_412 red_412 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_427 : DCheck18.Conf :=
  { name := "7396.128", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8, 9], #[0, 11], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_427 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, false), (1, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11]], mBotMaps := #[#[8, 7, 6, 5, 4], #[9, 8], #[8]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_427 : checkWordEmbed dict74 word_427 cf_427 = true := by native_decide
def ms_427 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_427 : checkMarkedWordEmbed dict74 word_427 ms_427 [] [(3, 4)] cf_427 = true := by native_decide
theorem red_427 : tangleCReducible dict74 word_427 ms_427 cf_427.r = true := by native_decide
def entry_427 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 427 dict74 word_427 ms_427 cf_427 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_427 memb_427 red_427 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_439 : DCheck18.Conf :=
  { name := "7696.442802", r := 13, m := 9,
    ringAdj := #[#[0, 9], #[0, 1, 2], #[2, 3], #[5, 6, 7], #[7, 8, 9], #[9, 10], #[0, 12], #[3, 4, 5], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3], #[0, 6, 8], #[0, 5, 8], #[2, 3], #[5, 6]] }
def word_439 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(25, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6, 7], lIntMap := #[3, 2, 7],
             mTopMaps := #[#[7, 8, 9, 10]], mBotMaps := #[#[12, 0, 1, 2]], mIntMaps := #[#[3, 2, 5, 6, 0, 1, 4]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 6, 8],
             polePairs := #[(3, 2), (5, 6)], owner := #[(1, 4), (1, 5), (0, 1), (0, 0), (1, 6), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_439 : checkWordEmbed dict74 word_439 cf_439 = true := by native_decide
def ms_439 : MarkedSlotArgs :=
  { lEqR := [(5, 0)], lEqI := [],
    mEqT := #[[(0, 0), (2, 4)]], mEqB := #[[(1, 4)]], mEqI := #[[(0, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_439 : checkMarkedWordEmbed dict74 word_439 ms_439 [(0, 0), (9, 0), (7, 3)] [(0, 3)] cf_439 = true := by native_decide
theorem red_439 : tangleCReducible dict74 word_439 ms_439 cf_439.r = true := by native_decide
def entry_439 : TangleCEntryM :=
  mkLinearCEntryM 439 dict74 word_439 ms_439 cf_439 [(0, 0), (9, 0), (7, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 0, 8, 9, 10, 11, 12, 13, 0, 14, 0, 15, 16, 17]
    dict74_valid emb_439 memb_439 red_439 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_452 : DCheck18.Conf :=
  { name := "7347.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 10, 11], #[7, 8, 9], #[9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_452 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 11, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 11, 10, 9, 8, 7], rIntMap := #[0, 3, 4, 6, 5, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 4), (2, 3), (2, 5)] } }
theorem emb_452 : checkWordEmbed dict74 word_452 cf_452 = true := by native_decide
theorem red_452 : tangleDReducible dict74 word_452 cf_452.r = true := by native_decide
def entry_452 : TangleDEntry :=
  mkLinearDEntry 452 dict74 word_452 cf_452 dict74_valid emb_452 red_452
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_457 : DCheck18.Conf :=
  { name := "7562.7580", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[10, 11], #[0, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_457 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 0, 1], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 7, 8, 9, 10], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[0, 5, 4, 7], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (1, 3)] } }
theorem emb_457 : checkWordEmbed dict74 word_457 cf_457 = true := by native_decide
def ms_457 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_457 : checkMarkedWordEmbed dict74 word_457 ms_457 [] [(0, 3)] cf_457 = true := by native_decide
theorem red_457 : tangleCReducible dict74 word_457 ms_457 cf_457.r = true := by native_decide
def entry_457 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 457 dict74 word_457 ms_457 cf_457 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_457 memb_457 red_457 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_473 : DCheck18.Conf :=
  { name := "7386.1028", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7], #[7, 8], #[0, 11, 12], #[4, 5, 6], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_473 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (1, false), (4, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (4, 3), (0, 1), (0, 2)] } }
theorem emb_473 : checkWordEmbed dict74 word_473 cf_473 = true := by native_decide
def ms_473 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_473 : checkMarkedWordEmbed dict74 word_473 ms_473 [] [(3, 4)] cf_473 = true := by native_decide
theorem red_473 : tangleCReducible dict74 word_473 ms_473 cf_473.r = true := by native_decide
def entry_473 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 473 dict74 word_473 ms_473 cf_473 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_473 memb_473 red_473 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_498 : DCheck18.Conf :=
  { name := "7349.7566", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[9, 10], #[10, 11, 12], #[0, 12, 13], #[7, 8, 9], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7, 8], #[0, 3, 5, 7], #[0, 4, 6], #[0, 5], #[3, 4, 8], #[3, 7]] }
def word_498 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (26, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8, 9], lIntMap := #[7, 3, 8],
             mTopMaps := #[#[9, 10], #[10, 11, 12, 13, 0, 1], #[0]], mBotMaps := #[#[4], #[4], #[3, 4]], mIntMaps := #[#[3, 7, 4], #[3, 4, 0, 5, 6], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(7, 3), (4, 3), (0, 3), (0, 2)], owner := #[(2, 2), (4, 2), (3, 2), (0, 1), (1, 2), (2, 3), (2, 4), (0, 0), (0, 2)] } }
theorem emb_498 : checkWordEmbed dict74 word_498 cf_498 = true := by native_decide
def ms_498 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_498 : checkMarkedWordEmbed dict74 word_498 ms_498 [] [(0, 4)] cf_498 = true := by native_decide
theorem red_498 : tangleCReducible dict74 word_498 ms_498 cf_498.r = true := by native_decide
def entry_498 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 498 dict74 word_498 ms_498 cf_498 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_498 memb_498 red_498 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_517 : DCheck18.Conf :=
  { name := "10920.3686591", r := 13, m := 12,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[], #[], #[0, 11, 12], #[1, 2, 3], #[6, 7, 8], #[8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 7], #[0, 4, 8], #[0, 3, 5, 8, 9], #[0, 4, 6, 9, 10], #[0, 5, 10, 11], #[1, 2], #[3, 4, 9], #[4, 5, 8, 10], #[5, 6, 9, 11], #[6, 10]] }
def word_517 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(35, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[1, 2, 7],
             mTopMaps := #[#[0, 12, 11]], mBotMaps := #[#[9, 8, 7, 6, 5, 4]], mIntMaps := #[#[1, 2, 6, 10, 0, 5, 4, 3, 9, 8]],
             rRingMap := #[11, 10, 9], rIntMap := #[6, 10, 11],
             polePairs := #[(1, 2), (6, 10)], owner := #[(1, 4), (0, 0), (0, 1), (1, 7), (1, 6), (1, 5), (1, 2), (0, 2), (1, 9), (1, 8), (1, 3), (2, 2)] } }
theorem emb_517 : checkWordEmbed dict74 word_517 cf_517 = true := by native_decide
theorem red_517 : tangleDReducible dict74 word_517 cf_517.r = true := by native_decide
def entry_517 : TangleDEntry :=
  mkLinearDEntry 517 dict74 word_517 cf_517 dict74_valid emb_517 red_517
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_518 : DCheck18.Conf :=
  { name := "28986.389", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[], #[6, 7], #[7, 8], #[0, 12, 13], #[4, 5], #[5, 6], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8, 9], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[4, 8]] }
def word_518 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (0, true), (1, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[8, 4, 9],
             mTopMaps := #[#[12, 13, 0], #[0, 1, 2], #[0]], mBotMaps := #[#[7], #[7], #[6, 7]], mIntMaps := #[#[4, 8, 5], #[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6], rIntMap := #[3, 0, 2, 1, 7, 6],
             polePairs := #[(8, 4), (5, 4), (0, 4), (0, 3)], owner := #[(2, 2), (4, 3), (4, 2), (3, 2), (0, 1), (1, 2), (4, 5), (4, 4), (0, 0), (0, 2)] } }
theorem emb_518 : checkWordEmbed dict74 word_518 cf_518 = true := by native_decide
def ms_518 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_518 : checkMarkedWordEmbed dict74 word_518 ms_518 [] [(0, 5)] cf_518 = true := by native_decide
theorem red_518 : tangleCReducible dict74 word_518 ms_518 cf_518.r = true := by native_decide
def entry_518 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 518 dict74 word_518 ms_518 cf_518 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_518 memb_518 red_518 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_538 : DCheck18.Conf :=
  { name := "7354.363", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[], #[0, 11, 12], #[8, 9, 10], #[10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7, 8], #[4, 5, 6], #[3, 6]] }
def word_538 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(6, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 6, 7, 8, 9, 10], lIntMap := #[6, 3, 8],
             mTopMaps := #[#[10, 11, 12, 0, 1, 2], #[0]], mBotMaps := #[#[5], #[4, 5]], mIntMaps := #[#[3, 6, 0, 4, 7, 5], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 3), (0, 3), (0, 2)], owner := #[(1, 2), (3, 2), (2, 2), (0, 1), (1, 3), (1, 5), (0, 0), (1, 4), (0, 2)] } }
theorem emb_538 : checkWordEmbed dict74 word_538 cf_538 = true := by native_decide
def ms_538 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(2, 3)], []],
    rEqR := [], rEqI := [] }
theorem memb_538 : checkMarkedWordEmbed dict74 word_538 ms_538 [] [(0, 4)] cf_538 = true := by native_decide
theorem red_538 : tangleCReducible dict74 word_538 ms_538 cf_538.r = true := by native_decide
def entry_538 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 538 dict74 word_538 ms_538 cf_538 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_538 memb_538 red_538 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_551 : DCheck18.Conf :=
  { name := "11057.380", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[], #[7, 8], #[8, 9, 10], #[0, 12, 13], #[3, 4], #[4, 5], #[10, 11, 12], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7, 9], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6, 9], #[4, 5], #[3, 7]] }
def word_551 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(9, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[3, 7, 9],
             mTopMaps := #[#[7], #[8, 9, 10], #[8]], mBotMaps := #[#[0, 1, 2, 3, 4], #[0], #[12, 13, 0]], mIntMaps := #[#[3, 7, 0, 2, 6, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 8],
             polePairs := #[(3, 7), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (1, 5), (1, 3), (0, 0), (2, 2), (3, 2), (1, 4), (0, 1), (4, 2), (0, 2)] } }
theorem emb_551 : checkWordEmbed dict74 word_551 cf_551 = true := by native_decide
def ms_551 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[(2, 2)], [], [(2, 2)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_551 : checkMarkedWordEmbed dict74 word_551 ms_551 [(2, 0), (0, 5)] [(0, 3), (4, 5)] cf_551 = true := by native_decide
theorem red_551 : tangleCReducible dict74 word_551 ms_551 cf_551.r = true := by native_decide
def entry_551 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 551 dict74 word_551 ms_551 cf_551 [(2, 0), (0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 3, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_551 memb_551 red_551 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_556 : DCheck18.Conf :=
  { name := "7323.162", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[7, 8, 9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_556 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (3, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11]], mBotMaps := #[#[5], #[9, 8, 7, 6, 5], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 6], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (2, 3), (4, 2)] } }
theorem emb_556 : checkWordEmbed dict74 word_556 cf_556 = true := by native_decide
def ms_556 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(1, 2)], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_556 : checkMarkedWordEmbed dict74 word_556 ms_556 [(8, 4)] [(0, 4)] cf_556 = true := by native_decide
theorem red_556 : tangleCReducible dict74 word_556 ms_556 cf_556.r = true := by native_decide
def entry_556 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 556 dict74 word_556 ms_556 cf_556 [(8, 4)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15, 16, 17]
      dict74_valid emb_556 memb_556 red_556 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_567 : DCheck18.Conf :=
  { name := "439320.439322", r := 11, m := 8,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_567 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(0, true), (37, true), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[3, 4, 5], #[5, 6, 7], #[7, 8], #[8, 9]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[9, 10, 0], rIntMap := #[6, 0, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (6, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_567 : checkWordEmbed dict74 word_567 cf_567 = true := by native_decide
theorem red_567 : tangleDReducible dict74 word_567 cf_567.r = true := by native_decide
def entry_567 : TangleDEntry :=
  mkLinearDEntry 567 dict74 word_567 cf_567 dict74_valid emb_567 red_567
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_581 : DCheck18.Conf :=
  { name := "453722.363", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_581 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[8], #[7, 8], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_581 : checkWordEmbed dict74 word_581 cf_581 = true := by native_decide
def ms_581 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_581 : checkMarkedWordEmbed dict74 word_581 ms_581 [] [(0, 3)] cf_581 = true := by native_decide
theorem red_581 : tangleCReducible dict74 word_581 ms_581 cf_581.r = true := by native_decide
def entry_581 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 581 dict74 word_581 ms_581 cf_581 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_581 memb_581 red_581 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_587 : DCheck18.Conf :=
  { name := "453786.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[8, 9], #[9, 10, 11], #[0, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6], #[0, 5], #[3, 4]] }
def word_587 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (4, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0, 1, 2], lIntMap := #[0, 5, 6],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[8, 9], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[0, 5, 4], #[0, 4, 3, 7], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (2, 3)] } }
theorem emb_587 : checkWordEmbed dict74 word_587 cf_587 = true := by native_decide
def ms_587 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_587 : checkMarkedWordEmbed dict74 word_587 ms_587 [] [(4, 5)] cf_587 = true := by native_decide
theorem red_587 : tangleCReducible dict74 word_587 ms_587 cf_587.r = true := by native_decide
def entry_587 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 587 dict74 word_587 ms_587 cf_587 [] [(4, 5)] [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_587 memb_587 red_587 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_607 : DCheck18.Conf :=
  { name := "439682.140", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[8], #[8, 9, 10], #[0, 12], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7], #[0, 4, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_607 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (4, false), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0, 12]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[10, 9, 8], #[8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7], #[0, 4, 5], #[5, 0, 6]],
             rRingMap := #[12, 11, 10], rIntMap := #[6, 5, 8],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (6, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (5, 2)] } }
theorem emb_607 : checkWordEmbed dict74 word_607 cf_607 = true := by native_decide
theorem red_607 : tangleDReducible dict74 word_607 cf_607.r = true := by native_decide
def entry_607 : TangleDEntry :=
  mkLinearDEntry 607 dict74 word_607 cf_607 dict74_valid emb_607 red_607
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_629 : DCheck18.Conf :=
  { name := "26373786.126", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[9, 10], #[10, 11, 12], #[0, 12, 13], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 8], #[0, 4, 6, 8], #[0, 5, 7], #[0, 6], #[4, 5]] }
def word_629 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (4, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 13, 0, 1, 2], lIntMap := #[0, 6, 7],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[9, 10], #[7, 8, 9], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[0, 6, 5], #[0, 5, 4, 8], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(0, 6), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(0, 0), (5, 2), (4, 2), (3, 2), (2, 2), (1, 2), (0, 1), (0, 2), (2, 3)] } }
theorem emb_629 : checkWordEmbed dict74 word_629 cf_629 = true := by native_decide
def ms_629 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_629 : checkMarkedWordEmbed dict74 word_629 ms_629 [] [(5, 6)] cf_629 = true := by native_decide
theorem red_629 : tangleCReducible dict74 word_629 ms_629 cf_629.r = true := by native_decide
def entry_629 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 629 dict74 word_629 ms_629 cf_629 [] [(5, 6)] [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_629 memb_629 red_629 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def batch05_D_586 : List TangleDEntry := [entry_4, entry_18, entry_45, entry_60, entry_99, entry_105, entry_153, entry_170, entry_235, entry_330, entry_343, entry_348, entry_388, entry_397, entry_452, entry_517, entry_567, entry_607]
def batch05_C_586 : List TangleCEntry := []
def batch05_CF_586 : List TangleCEntryF := [entry_48, entry_62, entry_79, entry_121, entry_140, entry_189, entry_204, entry_232, entry_254, entry_270, entry_282, entry_295, entry_310, entry_345, entry_361, entry_380, entry_412, entry_427, entry_457, entry_473, entry_498, entry_518, entry_538, entry_551, entry_556, entry_581, entry_587, entry_629]
def batch05_CM_586 : List TangleCEntryM := [entry_14, entry_216, entry_439]

def batch05_D_585 : List TangleDEntry := [entry_4, entry_18, entry_45, entry_60, entry_99, entry_105, entry_153, entry_170, entry_235, entry_330, entry_343, entry_348, entry_388, entry_397, entry_452, entry_517, entry_567, entry_607]
def batch05_C_585 : List TangleCEntry := []
def batch05_CF_585 : List TangleCEntryF := [entry_48, entry_62, entry_79, entry_121, entry_140, entry_189, entry_204, entry_232, entry_254, entry_270, entry_282, entry_295, entry_310, entry_345, entry_361, entry_380, entry_412, entry_427, entry_457, entry_473, entry_498, entry_518, entry_538, entry_551, entry_556, entry_581, entry_587, entry_629]
def batch05_CM_585 : List TangleCEntryM := [entry_14, entry_216, entry_439]

end TangleCerts
