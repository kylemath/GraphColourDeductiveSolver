import TangleTables74

/-! # TangleBatch09: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_0 : DCheck18.Conf :=
  { name := "0.7322", r := 6, m := 4,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[0, 4, 5]],
    intAdj := #[#[1, 2, 3], #[0, 2], #[0, 1, 3], #[0, 2]] }
def word_0 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[4, 5, 0], rIntMap := #[2, 0, 3],
             polePairs := #[(2, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2)] } }
theorem emb_0 : checkWordEmbed dict74 word_0 cf_0 = true := by native_decide
theorem red_0 : tangleDReducible dict74 word_0 cf_0.r = true := by native_decide
def entry_0 : TangleDEntry :=
  mkLinearDEntry 0 dict74 word_0 cf_0 dict74_valid emb_0 red_0
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_11 : DCheck18.Conf :=
  { name := "0.79077962", r := 9, m := 6,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[0, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 1, 4]] }
theorem red_11 : wheelDReducible cf_11 = true := by native_decide
def entry_11 : TangleDEntry :=
  mkWheelDEntry 11 cf_11 red_11 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_20 : DCheck18.Conf :=
  { name := "2.79077966", r := 11, m := 7,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5]] }
theorem red_20 : wheelDReducible cf_20 = true := by native_decide
def entry_20 : TangleDEntry :=
  mkWheelDEntry 20 cf_20 red_20 (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_30 : DCheck18.Conf :=
  { name := "123.442806", r := 10, m := 8,
    ringAdj := #[#[0, 6], #[0, 1, 2], #[2], #[4, 5, 6], #[6, 7], #[0, 9], #[2, 3, 4], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_30 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(7, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2]], mBotMaps := #[#[4, 5, 6]], mIntMaps := #[#[5, 4, 2, 3, 0, 1]],
             rRingMap := #[2, 3, 4], rIntMap := #[2, 3, 6],
             polePairs := #[(5, 4), (2, 3)], owner := #[(1, 4), (1, 5), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_30 : checkWordEmbed dict74 word_30 cf_30 = true := by native_decide
theorem red_30 : tangleDReducible dict74 word_30 cf_30.r = true := by native_decide
def entry_30 : TangleDEntry :=
  mkLinearDEntry 30 dict74 word_30 cf_30 dict74_valid emb_30 red_30
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_52 : DCheck18.Conf :=
  { name := "122.431", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[0, 10], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_52 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 10], #[0]], mBotMaps := #[#[6, 5], #[5], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[4, 5, 6],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_52 : checkWordEmbed dict74 word_52 cf_52 = true := by native_decide
theorem red_52 : tangleDReducible dict74 word_52 cf_52.r = true := by native_decide
def entry_52 : TangleDEntry :=
  mkLinearDEntry 52 dict74 word_52 cf_52 dict74_valid emb_52 red_52
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_66 : DCheck18.Conf :=
  { name := "3.3927602", r := 12, m := 9,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[0, 11], #[1, 2, 3], #[6, 7, 8], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_66 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(5, false), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[1, 2, 5],
             mTopMaps := #[#[0, 11], #[0], #[0]], mBotMaps := #[#[6, 5, 4], #[8, 7, 6], #[9, 8]], mIntMaps := #[#[1, 2, 4, 3, 0], #[4, 3, 6], #[4, 6, 7]],
             rRingMap := #[11, 10, 9], rIntMap := #[4, 7, 8],
             polePairs := #[(1, 2), (4, 3), (4, 6), (4, 7)], owner := #[(1, 4), (0, 0), (0, 1), (1, 3), (1, 2), (0, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_66 : checkWordEmbed dict74 word_66 cf_66 = true := by native_decide
theorem red_66 : tangleDReducible dict74 word_66 cf_66.r = true := by native_decide
def entry_66 : TangleDEntry :=
  mkLinearDEntry 66 dict74 word_66 cf_66 dict74_valid emb_66 red_66
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_81 : DCheck18.Conf :=
  { name := "2.260517962", r := 11, m := 8,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 7], #[1, 6]] }
def word_81 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[], rIdx := 4, rTau := true,
    emb := { lRingMap := #[0, 10, 9, 8, 7], lIntMap := #[6, 1, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[1, 6, 0, 5, 2, 3, 4],
             polePairs := #[(6, 1)], owner := #[(1, 2), (0, 1), (1, 4), (1, 5), (1, 6), (1, 3), (0, 0), (0, 2)] } }
theorem emb_81 : checkWordEmbed dict74 word_81 cf_81 = true := by native_decide
theorem red_81 : tangleDReducible dict74 word_81 cf_81.r = true := by native_decide
def entry_81 : TangleDEntry :=
  mkLinearDEntry 81 dict74 word_81 cf_81 dict74_valid emb_81 red_81
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_85 : DCheck18.Conf :=
  { name := "486.428", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0, 11], #[4, 5, 6], #[8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_85 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3, 4]], mBotMaps := #[#[7, 8], #[7], #[6, 7], #[6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_85 : checkWordEmbed dict74 word_85 cf_85 = true := by native_decide
theorem red_85 : tangleDReducible dict74 word_85 cf_85.r = true := by native_decide
def entry_85 : TangleDEntry :=
  mkLinearDEntry 85 dict74 word_85 cf_85 dict74_valid emb_85 red_85
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_87 : DCheck18.Conf :=
  { name := "3.3927606", r := 13, m := 9,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[0, 12], #[1, 2, 3], #[7, 8, 9], #[9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7, 8], #[1, 2], #[3, 4, 7], #[4, 6, 8], #[4, 7]] }
def word_87 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (5, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 0], lIntMap := #[4, 7, 8],
             mTopMaps := #[#[0], #[0], #[0, 1]], mBotMaps := #[#[7, 8, 9], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 7, 6], #[4, 6, 3], #[4, 3, 1, 2, 0]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 7), (4, 6), (4, 3), (1, 2)], owner := #[(3, 4), (3, 2), (3, 3), (2, 2), (0, 0), (4, 2), (1, 2), (0, 1), (0, 2)] } }
theorem emb_87 : checkWordEmbed dict74 word_87 cf_87 = true := by native_decide
theorem red_87 : tangleDReducible dict74 word_87 cf_87.r = true := by native_decide
def entry_87 : TangleDEntry :=
  mkLinearDEntry 87 dict74 word_87 cf_87 dict74_valid emb_87 red_87
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_111 : DCheck18.Conf :=
  { name := "123.136", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[0, 8, 9], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3, 5], #[0, 2, 4, 5], #[0, 3], #[2, 3]] }
def word_111 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[3, 2, 5],
             mTopMaps := #[#[6]], mBotMaps := #[#[0, 1, 2, 3, 4]], mIntMaps := #[#[3, 2, 0, 1]],
             rRingMap := #[8, 9, 0], rIntMap := #[3, 0, 4],
             polePairs := #[(3, 2), (3, 0)], owner := #[(1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_111 : checkWordEmbed dict74 word_111 cf_111 = true := by native_decide
def ms_111 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(2, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_111 : checkMarkedWordEmbed dict74 word_111 ms_111 [] [(0, 1)] cf_111 = true := by native_decide
theorem red_111 : tangleCReducible dict74 word_111 ms_111 cf_111.r = true := by native_decide
def entry_111 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 111 dict74 word_111 ms_111 cf_111 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_111 memb_111 red_111 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_125 : DCheck18.Conf :=
  { name := "126.8402", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[0, 10], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_125 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 10, 9, 8, 7, 6], lIntMap := #[4, 5, 6],
             mTopMaps := #[#[6], #[6, 5], #[5, 4, 3]], mBotMaps := #[#[1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_125 : checkWordEmbed dict74 word_125 cf_125 = true := by native_decide
def ms_125 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_125 : checkMarkedWordEmbed dict74 word_125 ms_125 [] [(0, 3)] cf_125 = true := by native_decide
theorem red_125 : tangleCReducible dict74 word_125 ms_125 cf_125.r = true := by native_decide
def entry_125 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 125 dict74 word_125 ms_125 cf_125 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_125 memb_125 red_125 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_128 : DCheck18.Conf :=
  { name := "140.1306802", r := 12, m := 8,
    ringAdj := #[#[0, 7], #[0, 1, 2], #[2, 3, 4], #[6, 7], #[7, 8], #[0, 10, 11], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_128 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(11, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2, 3, 4]], mBotMaps := #[#[6, 7]], mIntMaps := #[#[4, 5, 3, 2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[2, 3, 6],
             polePairs := #[(5, 4), (2, 3)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 1), (0, 0), (2, 2), (0, 2)] } }
theorem emb_128 : checkWordEmbed dict74 word_128 cf_128 = true := by native_decide
def ms_128 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(2, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_128 : checkMarkedWordEmbed dict74 word_128 ms_128 [] [(0, 3)] cf_128 = true := by native_decide
theorem red_128 : tangleCReducible dict74 word_128 ms_128 cf_128.r = true := by native_decide
def entry_128 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 128 dict74 word_128 ms_128 cf_128 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_128 memb_128 red_128 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_144 : DCheck18.Conf :=
  { name := "126.22802", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_144 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8], #[6]], mBotMaps := #[#[0], #[0], #[10, 11, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 5, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_144 : checkWordEmbed dict74 word_144 cf_144 = true := by native_decide
def ms_144 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(1, 2)], [(0, 1)], []], mEqB := #[[], [], [(2, 2)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_144 : checkMarkedWordEmbed dict74 word_144 ms_144 [(6, 3), (0, 5)] [(0, 3), (4, 5)] cf_144 = true := by native_decide
theorem red_144 : tangleCReducible dict74 word_144 ms_144 cf_144.r = true := by native_decide
def entry_144 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 144 dict74 word_144 ms_144 cf_144 [(6, 3), (0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 3, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]
      dict74_valid emb_144 memb_144 red_144 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_157 : DCheck18.Conf :=
  { name := "486.1023", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[6, 7], #[7], #[0, 10, 11], #[4, 5, 6], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_157 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3, 4]], mBotMaps := #[#[7], #[7], #[6, 7], #[6]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[4, 5, 6], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_157 : checkWordEmbed dict74 word_157 cf_157 = true := by native_decide
theorem red_157 : tangleDReducible dict74 word_157 cf_157.r = true := by native_decide
def entry_157 : TangleDEntry :=
  mkLinearDEntry 157 dict74 word_157 cf_157 dict74_valid emb_157 red_157
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_160 : DCheck18.Conf :=
  { name := "124.1306817", r := 13, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[2, 3, 4], #[9, 10, 11], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_160 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(7, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[2, 3, 4]], mBotMaps := #[#[6, 7, 8], #[6]], mIntMaps := #[#[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 4), (2, 3), (6, 3)], owner := #[(1, 4), (1, 5), (1, 2), (1, 3), (0, 1), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_160 : checkWordEmbed dict74 word_160 cf_160 = true := by native_decide
def ms_160 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_160 : checkMarkedWordEmbed dict74 word_160 ms_160 [] [(0, 1)] cf_160 = true := by native_decide
theorem red_160 : tangleCReducible dict74 word_160 ms_160 cf_160.r = true := by native_decide
def entry_160 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 160 dict74 word_160 ms_160 cf_160 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_160 memb_160 red_160 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_180 : DCheck18.Conf :=
  { name := "122.61866", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5, 6], #[6, 7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_180 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11], #[0]], mBotMaps := #[#[6, 5, 4], #[7, 6], #[6], #[9, 8, 7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (5, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_180 : checkWordEmbed dict74 word_180 cf_180 = true := by native_decide
def ms_180 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [(0, 1)],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 1)], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_180 : checkMarkedWordEmbed dict74 word_180 ms_180 [(1, 0)] [(0, 2), (0, 4)] cf_180 = true := by native_decide
theorem red_180 : tangleCReducible dict74 word_180 ms_180 cf_180.r = true := by native_decide
def entry_180 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 180 dict74 word_180 ms_180 cf_180 [(1, 0)] [(0, 2), (0, 4)] [0, 1, 0, 2, 0, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_180 memb_180 red_180 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_193 : DCheck18.Conf :=
  { name := "186.22806", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11, 12], #[2, 3, 4], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_193 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[5, 6, 7], #[7, 8, 9], #[7]], mBotMaps := #[#[0, 1], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 10, 11], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_193 : checkWordEmbed dict74 word_193 cf_193 = true := by native_decide
def ms_193 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[(0, 2)], [(0, 0)], [(0, 0)], [(2, 1)]], mEqI := #[[(1, 2)], [(1, 2)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_193 : checkMarkedWordEmbed dict74 word_193 ms_193 [(0, 0)] [(0, 1), (0, 4), (2, 3)] cf_193 = true := by native_decide
theorem red_193 : tangleCReducible dict74 word_193 ms_193 cf_193.r = true := by native_decide
def entry_193 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 193 dict74 word_193 ms_193 cf_193 [(0, 0)] [(0, 1), (0, 4), (2, 3)] [0, 0, 1, 1, 0, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_193 memb_193 red_193 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_211 : DCheck18.Conf :=
  { name := "677.188", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[8, 9], #[9, 10], #[0], #[4, 5, 6], #[10, 11], #[0, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 8], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2, 8], #[3, 4, 7], #[4, 6], #[2, 5]] }
def word_211 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (0, true), (1, false), (2, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5, 4], lIntMap := #[5, 2, 8],
             mTopMaps := #[#[4, 3, 2], #[2, 1, 0], #[0], #[0], #[0]], mBotMaps := #[#[8], #[8], #[10, 9], #[9], #[11, 10]], mIntMaps := #[#[2, 5, 1], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[0, 12, 11], rIntMap := #[4, 6, 7],
             polePairs := #[(5, 2), (1, 2), (0, 2), (0, 3), (4, 3), (4, 6)], owner := #[(2, 2), (1, 2), (0, 1), (3, 2), (4, 2), (0, 0), (5, 2), (6, 2), (0, 2)] } }
theorem emb_211 : checkWordEmbed dict74 word_211 cf_211 = true := by native_decide
def ms_211 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(1, 2)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_211 : checkMarkedWordEmbed dict74 word_211 ms_211 [] [(0, 1)] cf_211 = true := by native_decide
theorem red_211 : tangleCReducible dict74 word_211 ms_211 cf_211.r = true := by native_decide
def entry_211 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 211 dict74 word_211 ms_211 cf_211 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_211 memb_211 red_211 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_222 : DCheck18.Conf :=
  { name := "126.454572", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4], #[8, 9, 10], #[10, 11, 12], #[0, 12, 13], #[6, 7, 8], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7, 8], #[0, 3, 5, 7], #[0, 4, 6], #[0, 5], #[3, 4, 8], #[3, 7]] }
def word_222 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (36, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[5, 0, 6],
             mTopMaps := #[#[10, 9, 8], #[8], #[8, 7, 6]], mBotMaps := #[#[0], #[4, 3, 2, 1, 0], #[4]], mIntMaps := #[#[0, 5, 4], #[4, 0, 3, 2, 1], #[3, 4, 7]],
             rRingMap := #[6, 5, 4], rIntMap := #[7, 3, 8],
             polePairs := #[(5, 0), (4, 0), (4, 3), (7, 3)], owner := #[(0, 1), (2, 4), (2, 3), (2, 2), (1, 2), (0, 0), (0, 2), (3, 2), (4, 2)] } }
theorem emb_222 : checkWordEmbed dict74 word_222 cf_222 = true := by native_decide
theorem red_222 : tangleDReducible dict74 word_222 cf_222.r = true := by native_decide
def entry_222 : TangleDEntry :=
  mkLinearDEntry 222 dict74 word_222 cf_222 dict74_valid emb_222 red_222
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_237 : DCheck18.Conf :=
  { name := "186.1379460", r := 14, m := 11,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 12, 13], #[1, 2, 3], #[7, 8, 9], #[11, 12], #[9, 10], #[10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8, 9, 10], #[0, 4, 8], #[1, 2], #[3, 4, 9], #[4, 5, 10], #[4, 7, 10], #[4, 8, 9]] }
def word_237 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 28, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 6, 7, 8, 9, 10, 11, 12, 13, 0], rIntMap := #[1, 2, 0, 5, 4, 3, 8, 10, 9, 7],
             polePairs := #[(2, 1)], owner := #[(1, 2), (0, 1), (0, 0), (1, 5), (1, 4), (1, 3), (0, 2), (1, 9), (1, 6), (1, 8), (1, 7)] } }
theorem emb_237 : checkWordEmbed dict74 word_237 cf_237 = true := by native_decide
theorem red_237 : tangleDReducible dict74 word_237 cf_237.r = true := by native_decide
def entry_237 : TangleDEntry :=
  mkLinearDEntry 237 dict74 word_237 cf_237 dict74_valid emb_237 red_237
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_245 : DCheck18.Conf :=
  { name := "182.1040", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5], #[5, 6, 7], #[0, 10, 11], #[3, 4, 5], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5], #[0, 2, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_245 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (0, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3]], mBotMaps := #[#[5, 6, 7], #[5], #[5], #[5]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1]],
             rRingMap := #[3, 4, 5], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (0, 2)] } }
theorem emb_245 : checkWordEmbed dict74 word_245 cf_245 = true := by native_decide
def ms_245 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2)], [(0, 0)], [(0, 2)]], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_245 : checkMarkedWordEmbed dict74 word_245 ms_245 [(0, 0), (2, 1)] [(0, 3), (1, 2)] cf_245 = true := by native_decide
theorem red_245 : tangleCReducible dict74 word_245 ms_245 cf_245.r = true := by native_decide
def entry_245 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 245 dict74 word_245 ms_245 cf_245 [(0, 0), (2, 1)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 0, 6, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      dict74_valid emb_245 memb_245 red_245 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_259 : DCheck18.Conf :=
  { name := "140.22802", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8, 9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_259 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8, 7], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[7], #[7], #[7]], mBotMaps := #[#[1, 0], #[0], #[5, 4, 3, 2, 1]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 0), (0, 1), (4, 2), (0, 2)] } }
theorem emb_259 : checkWordEmbed dict74 word_259 cf_259 = true := by native_decide
def ms_259 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_259 : checkMarkedWordEmbed dict74 word_259 ms_259 [] [(0, 3)] cf_259 = true := by native_decide
theorem red_259 : tangleCReducible dict74 word_259 ms_259 cf_259.r = true := by native_decide
def entry_259 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 259 dict74 word_259 ms_259 cf_259 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_259 memb_259 red_259 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_274 : DCheck18.Conf :=
  { name := "257.1023", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[7, 8], #[8], #[0, 11, 12], #[3, 4, 5], #[8, 9], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 7], #[0, 2, 4, 6], #[0, 3, 6, 8], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[4, 6]] }
def word_274 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[4, 6, 8],
             mTopMaps := #[#[0], #[0, 1, 2], #[0], #[2, 3], #[3, 4, 5]], mBotMaps := #[#[8], #[8], #[7, 8], #[7], #[7]], mIntMaps := #[#[4, 6, 3], #[3, 4, 0], #[0, 3, 2], #[2, 0, 1], #[2, 1, 5]],
             rRingMap := #[5, 6, 7], rIntMap := #[5, 2, 7],
             polePairs := #[(4, 6), (4, 3), (0, 3), (0, 2), (1, 2), (5, 2)], owner := #[(2, 2), (4, 2), (3, 2), (1, 2), (0, 0), (5, 2), (0, 1), (6, 2), (0, 2)] } }
theorem emb_274 : checkWordEmbed dict74 word_274 cf_274 = true := by native_decide
def ms_274 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_274 : checkMarkedWordEmbed dict74 word_274 ms_274 [] [(0, 1)] cf_274 = true := by native_decide
theorem red_274 : tangleCReducible dict74 word_274 ms_274 cf_274.r = true := by native_decide
def entry_274 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 274 dict74 word_274 ms_274 cf_274 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_274 memb_274 red_274 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_287 : DCheck18.Conf :=
  { name := "126.62942", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[0, 12, 13], #[9, 10], #[10, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 8], #[0, 4, 6, 7], #[4, 5, 7, 8], #[5, 6], #[4, 6]] }
def word_287 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6], lIntMap := #[4, 6, 8],
             mTopMaps := #[#[6], #[6], #[6, 5], #[5, 4, 3]], mBotMaps := #[#[0, 13, 12, 11, 10], #[1, 0], #[0], #[0]], mIntMaps := #[#[4, 6, 5, 7], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 6), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 0), (1, 2), (0, 1), (1, 3), (0, 2)] } }
theorem emb_287 : checkWordEmbed dict74 word_287 cf_287 = true := by native_decide
def ms_287 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [(0, 2)]], mEqB := #[[], [(1, 2)], [(0, 0)], [(0, 0)]], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_287 : checkMarkedWordEmbed dict74 word_287 ms_287 [(0, 0), (5, 2)] [(0, 4), (0, 2)] cf_287 = true := by native_decide
theorem red_287 : tangleCReducible dict74 word_287 ms_287 cf_287.r = true := by native_decide
def entry_287 : TangleCEntryM :=
  mkLinearCEntryM 287 dict74 word_287 ms_287 cf_287 [(0, 0), (5, 2)] [(0, 4), (0, 2)] [0, 1, 0, 2, 0, 3, 4, 5, 6, 0, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 16, 17, 18]
    dict74_valid emb_287 memb_287 red_287 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_300 : DCheck18.Conf :=
  { name := "497.1028", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[7, 8], #[8, 9], #[0, 12, 13], #[4, 5], #[9, 10], #[5, 6, 7], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 3, 5, 7], #[0, 2, 4, 6], #[0, 3, 6, 8], #[1, 2, 7], #[3, 4, 8], #[2, 5], #[4, 6]] }
def word_300 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, false), (1, true), (0, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[2, 5, 7],
             mTopMaps := #[#[7], #[7], #[8, 9], #[8], #[9, 10]], mBotMaps := #[#[2, 3, 4], #[0, 1, 2], #[0], #[12, 13, 0], #[0]], mIntMaps := #[#[2, 5, 1], #[2, 1, 0], #[0, 2, 3], #[3, 0, 4], #[4, 3, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[6, 4, 8],
             polePairs := #[(2, 5), (2, 1), (2, 0), (3, 0), (3, 4), (6, 4)], owner := #[(2, 2), (1, 2), (0, 0), (3, 2), (4, 2), (0, 1), (5, 2), (0, 2), (6, 2)] } }
theorem emb_300 : checkWordEmbed dict74 word_300 cf_300 = true := by native_decide
def ms_300 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [(1, 2)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_300 : checkMarkedWordEmbed dict74 word_300 ms_300 [] [(2, 3)] cf_300 = true := by native_decide
theorem red_300 : tangleCReducible dict74 word_300 ms_300 cf_300.r = true := by native_decide
def entry_300 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 300 dict74 word_300 ms_300 cf_300 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_300 memb_300 red_300 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_314 : DCheck18.Conf :=
  { name := "483.1368968", r := 14, m := 11,
    ringAdj := #[#[0], #[0, 1, 2], #[], #[4], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[2, 3], #[3, 4], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 4, 8, 9], #[0, 3, 5, 9], #[0, 4, 6, 10], #[0, 5, 10], #[1, 2, 8], #[2, 3, 7], #[3, 4], #[5, 6]] }
def word_314 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (0, true), (4, true)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9, 8], lIntMap := #[5, 6, 10],
             mTopMaps := #[#[8], #[8, 7, 6], #[6, 5, 4]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3, 9]],
             rRingMap := #[4, 3, 2, 1, 0], rIntMap := #[3, 0, 2, 1, 8, 7],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0)], owner := #[(1, 2), (4, 3), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (4, 5), (4, 4), (3, 3), (0, 2)] } }
theorem emb_314 : checkWordEmbed dict74 word_314 cf_314 = true := by native_decide
def ms_314 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [(1, 3)] }
theorem memb_314 : checkMarkedWordEmbed dict74 word_314 ms_314 [] [(0, 1)] cf_314 = true := by native_decide
theorem red_314 : tangleCReducible dict74 word_314 ms_314 cf_314.r = true := by native_decide
def entry_314 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 314 dict74 word_314 ms_314 cf_314 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
      dict74_valid emb_314 memb_314 red_314 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_334 : DCheck18.Conf :=
  { name := "7322.368", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_334 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 10, 9]], mBotMaps := #[#[6, 5], #[7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 8, 7], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_334 : checkWordEmbed dict74 word_334 cf_334 = true := by native_decide
theorem red_334 : tangleDReducible dict74 word_334 cf_334.r = true := by native_decide
def entry_334 : TangleDEntry :=
  mkLinearDEntry 334 dict74 word_334 cf_334 dict74_valid emb_334 red_334
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_352 : DCheck18.Conf :=
  { name := "7563.442806", r := 12, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[4], #[6, 7, 8], #[8, 9], #[0, 11], #[4, 5, 6], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 7], #[0, 6, 8], #[0, 5, 8], #[3, 4], #[5, 6]] }
def word_352 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(21, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8], lIntMap := #[4, 3, 7],
             mTopMaps := #[#[8, 9]], mBotMaps := #[#[11, 0, 1, 2, 3, 4]], mIntMaps := #[#[4, 3, 5, 6, 0, 2, 1]],
             rRingMap := #[9, 10, 11], rIntMap := #[5, 6, 8],
             polePairs := #[(4, 3), (5, 6)], owner := #[(1, 4), (1, 6), (1, 5), (0, 1), (0, 0), (1, 2), (1, 3), (0, 2), (2, 2)] } }
theorem emb_352 : checkWordEmbed dict74 word_352 cf_352 = true := by native_decide
def ms_352 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(1, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_352 : checkMarkedWordEmbed dict74 word_352 ms_352 [] [(0, 3)] cf_352 = true := by native_decide
theorem red_352 : tangleCReducible dict74 word_352 ms_352 cf_352.r = true := by native_decide
def entry_352 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 352 dict74 word_352 ms_352 cf_352 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_352 memb_352 red_352 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_367 : DCheck18.Conf :=
  { name := "7563.364", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[], #[0, 9, 10], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_367 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false)], rIdx := 2, rTau := true,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[6]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 10, 9, 8, 7, 6], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_367 : checkWordEmbed dict74 word_367 cf_367 = true := by native_decide
def ms_367 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_367 : checkMarkedWordEmbed dict74 word_367 ms_367 [] [(0, 3)] cf_367 = true := by native_decide
theorem red_367 : tangleCReducible dict74 word_367 ms_367 cf_367.r = true := by native_decide
def entry_367 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 367 dict74 word_367 ms_367 cf_367 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_367 memb_367 red_367 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_368 : DCheck18.Conf :=
  { name := "7563.368", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[8], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_368 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (4, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[8], #[6, 7, 8], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (2, 3), (0, 2)] } }
theorem emb_368 : checkWordEmbed dict74 word_368 cf_368 = true := by native_decide
def ms_368 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_368 : checkMarkedWordEmbed dict74 word_368 ms_368 [] [(0, 3)] cf_368 = true := by native_decide
theorem red_368 : tangleCReducible dict74 word_368 ms_368 cf_368.r = true := by native_decide
def entry_368 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 368 dict74 word_368 ms_368 cf_368 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_368 memb_368 red_368 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_385 : DCheck18.Conf :=
  { name := "7562.1325162", r := 13, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7, 8], #[0, 6, 8], #[6, 7]] }
def word_385 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(1, true), (1, true), (0, true), (1, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5], #[5, 6], #[6, 7, 8], #[8, 9], #[8]], mBotMaps := #[#[0], #[0], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6], #[6, 0, 7]],
             rRingMap := #[9, 10, 11], rIntMap := #[6, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (6, 7)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_385 : checkWordEmbed dict74 word_385 cf_385 = true := by native_decide
theorem red_385 : tangleDReducible dict74 word_385 cf_385.r = true := by native_decide
def entry_385 : TangleDEntry :=
  mkLinearDEntry 385 dict74 word_385 cf_385 dict74_valid emb_385 red_385
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_392 : DCheck18.Conf :=
  { name := "11046.1310580", r := 12, m := 11,
    ringAdj := #[#[0, 6], #[0, 1], #[], #[4, 5, 6], #[6, 7], #[], #[0, 10, 11], #[1, 2], #[2, 3, 4], #[7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 7], #[0, 1, 3, 7, 8], #[0, 2, 8], #[0, 5, 9], #[0, 4, 6, 9, 10], #[0, 5, 10], #[1, 2, 8], #[2, 3, 7], #[4, 5, 10], #[5, 6, 9]] }
def bword_392 : BowtieWordSpec :=
  { rIdx1 := 3, tau1 := false, rIdx2 := 3, tau2 := false,
    rRingMap1 := #[0, 1, 2, 3, 4, 5, 6], rIntMap1 := #[0, 0, 0, 1, 2, 3, 7, 8],
    rRingMap2 := #[6, 7, 8, 9, 10, 11, 0], rIntMap2 := #[0, 0, 0, 4, 5, 6, 9, 10],
    pinchGlobal := 0, owner := #[(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (0, 6), (0, 7), (1, 6), (1, 7)] }
theorem emb_392 : checkBowtieEmbed dict74 bword_392 cf_392 = true := by native_decide
theorem red_392 : bowtieDReducible dict74 bword_392 cf_392.r = true := by native_decide
def entry_392 : TangleDEntry :=
  mkBowtieDEntry 392 dict74 bword_392 cf_392 dict74_valid emb_392 red_392
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_416 : DCheck18.Conf :=
  { name := "7322.8168", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4], #[4, 5], #[5, 6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_416 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (1, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[5, 4], #[6, 5], #[10, 9, 8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5, 7]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (3, 3)] } }
theorem emb_416 : checkWordEmbed dict74 word_416 cf_416 = true := by native_decide
theorem red_416 : tangleDReducible dict74 word_416 cf_416.r = true := by native_decide
def entry_416 : TangleDEntry :=
  mkLinearDEntry 416 dict74 word_416 cf_416 dict74_valid emb_416 red_416
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_431 : DCheck18.Conf :=
  { name := "7696.123", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7, 8, 9], #[9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_431 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(3, false), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11]], mBotMaps := #[#[9, 8, 7, 6, 5], #[9], #[9]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_431 : checkWordEmbed dict74 word_431 cf_431 = true := by native_decide
def ms_431 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_431 : checkMarkedWordEmbed dict74 word_431 ms_431 [] [(0, 3)] cf_431 = true := by native_decide
theorem red_431 : tangleCReducible dict74 word_431 ms_431 cf_431.r = true := by native_decide
def entry_431 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 431 dict74 word_431 ms_431 cf_431 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_431 memb_431 red_431 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_446 : DCheck18.Conf :=
  { name := "7326.149", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 12], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_446 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12], #[12, 11, 10]], mBotMaps := #[#[7, 6, 5], #[8, 7], #[7], #[7]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_446 : checkWordEmbed dict74 word_446 cf_446 = true := by native_decide
def ms_446 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [(0, 2)], []], mEqB := #[[(0, 2)], [(1, 1)], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_446 : checkMarkedWordEmbed dict74 word_446 ms_446 [(7, 3), (0, 5)] [(0, 3), (4, 5)] cf_446 = true := by native_decide
theorem red_446 : tangleCReducible dict74 word_446 ms_446 cf_446.r = true := by native_decide
def entry_446 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 446 dict74 word_446 ms_446 cf_446 [(7, 3), (0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16]
      dict74_valid emb_446 memb_446 red_446 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_463 : DCheck18.Conf :=
  { name := "7682.380", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[7], #[7, 8, 9], #[0, 11, 12], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_463 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(4, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12, 11]], mBotMaps := #[#[7, 6, 5], #[9, 8, 7], #[7]], mIntMaps := #[#[0, 2, 3, 6], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (1, 3), (4, 2)] } }
theorem emb_463 : checkWordEmbed dict74 word_463 cf_463 = true := by native_decide
def ms_463 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[], [], [(0, 2)]], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_463 : checkMarkedWordEmbed dict74 word_463 ms_463 [(2, 0), (0, 5)] [(0, 3), (4, 5)] cf_463 = true := by native_decide
theorem red_463 : tangleCReducible dict74 word_463 ms_463 cf_463.r = true := by native_decide
def entry_463 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 463 dict74 word_463 ms_463 cf_463 [(2, 0), (0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 3, 6, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_463 memb_463 red_463 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_477 : DCheck18.Conf :=
  { name := "7877.123", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[9, 10], #[10], #[0, 12], #[5, 6, 7], #[10, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 8], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_477 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (3, true), (2, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6, 5], lIntMap := #[6, 3, 8],
             mTopMaps := #[#[5, 4], #[4, 3, 2, 1, 0], #[0], #[0, 12]], mBotMaps := #[#[9], #[9], #[10], #[10]], mIntMaps := #[#[3, 6, 2], #[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[12, 11, 10], rIntMap := #[5, 4, 7],
             polePairs := #[(6, 3), (2, 3), (0, 3), (0, 4), (5, 4)], owner := #[(2, 2), (2, 3), (1, 2), (0, 1), (3, 2), (4, 2), (0, 0), (5, 2), (0, 2)] } }
theorem emb_477 : checkWordEmbed dict74 word_477 cf_477 = true := by native_decide
def ms_477 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(1, 2)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_477 : checkMarkedWordEmbed dict74 word_477 ms_477 [] [(2, 3), (3, 4), (4, 5)] cf_477 = true := by native_decide
theorem red_477 : tangleCReducible dict74 word_477 ms_477 cf_477.r = true := by native_decide
def entry_477 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 477 dict74 word_477 ms_477 cf_477 [] [(2, 3), (3, 4), (4, 5)] [0, 1, 2, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_477 memb_477 red_477 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_481 : DCheck18.Conf :=
  { name := "11056.363", r := 12, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[], #[6, 7, 8], #[8], #[0, 10, 11], #[3, 4], #[4, 5, 6], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5]] }
def word_481 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 0], lIntMap := #[5, 4, 8],
             mTopMaps := #[#[0, 1, 2], #[0]], mBotMaps := #[#[8], #[6, 7, 8]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[2, 3, 4, 5, 6], rIntMap := #[0, 3, 2, 7, 1, 6],
             polePairs := #[(5, 4), (0, 4), (0, 3)], owner := #[(1, 2), (3, 4), (3, 2), (2, 2), (0, 1), (0, 0), (3, 5), (3, 3), (0, 2)] } }
theorem emb_481 : checkWordEmbed dict74 word_481 cf_481 = true := by native_decide
theorem red_481 : tangleDReducible dict74 word_481 cf_481.r = true := by native_decide
def entry_481 : TangleDEntry :=
  mkLinearDEntry 481 dict74 word_481 cf_481 dict74_valid emb_481 red_481
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_488 : DCheck18.Conf :=
  { name := "7877.442802", r := 14, m := 10,
    ringAdj := #[#[0, 10], #[0, 1, 2], #[2, 3], #[7, 8], #[8, 9, 10], #[10, 11], #[0, 13], #[3, 4, 5], #[11, 12, 13], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 9], #[0, 3], #[0, 6, 8], #[0, 5, 8], #[2, 3, 9], #[5, 6], #[3, 7]] }
def word_488 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (25, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 7, 6, 5, 4, 3], lIntMap := #[7, 3, 9],
             mTopMaps := #[#[3, 2], #[2, 1, 0, 13]], mBotMaps := #[#[7], #[11, 10, 9, 8]], mIntMaps := #[#[3, 7, 2], #[2, 3, 6, 5, 0, 4, 1]],
             rRingMap := #[13, 12, 11], rIntMap := #[6, 5, 8],
             polePairs := #[(7, 3), (2, 3), (6, 5)], owner := #[(2, 4), (2, 6), (1, 2), (0, 1), (2, 5), (2, 3), (2, 2), (0, 0), (3, 2), (0, 2)] } }
theorem emb_488 : checkWordEmbed dict74 word_488 cf_488 = true := by native_decide
def ms_488 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[(0, 2)], [(2, 4)]], mEqB := #[[], [(1, 4)]], mEqI := #[[], [(0, 4)]],
    rEqR := [], rEqI := [] }
theorem memb_488 : checkMarkedWordEmbed dict74 word_488 ms_488 [(0, 0), (10, 0), (3, 2)] [(0, 2)] cf_488 = true := by native_decide
theorem red_488 : tangleCReducible dict74 word_488 ms_488 cf_488.r = true := by native_decide
def entry_488 : TangleCEntryM :=
  mkLinearCEntryM 488 dict74 word_488 ms_488 cf_488 [(0, 0), (10, 0), (3, 2)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 0, 11, 12, 13, 14, 15, 16, 0, 17, 18, 19]
    dict74_valid emb_488 memb_488 red_488 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_502 : DCheck18.Conf :=
  { name := "7562.61862", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[7, 8], #[0, 12, 13], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_502 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, true), (1, true), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7], #[7, 8], #[7], #[8, 9, 10]], mBotMaps := #[#[0], #[0], #[0], #[12, 13, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6], #[6, 5, 7]],
             rRingMap := #[10, 11, 12], rIntMap := #[7, 6, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6), (7, 6)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_502 : checkWordEmbed dict74 word_502 cf_502 = true := by native_decide
def ms_502 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_502 : checkMarkedWordEmbed dict74 word_502 ms_502 [] [(0, 3)] cf_502 = true := by native_decide
theorem red_502 : tangleCReducible dict74 word_502 ms_502 cf_502.r = true := by native_decide
def entry_502 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 502 dict74 word_502 ms_502 cf_502 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_502 memb_502 red_502 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_523 : DCheck18.Conf :=
  { name := "122.441560", r := 13, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[8, 9, 10], #[10, 11], #[0, 11, 12], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 6], #[0, 5], #[3, 4, 8], #[4, 7]] }
def word_523 : GluingWordSpec :=
  { lIdx := 4, lTau := false, mids := #[(0, true), (27, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[3, 4, 5], #[5, 6, 7, 8, 9, 10], #[10, 11]], mBotMaps := #[#[0], #[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4, 7, 8], #[0, 4, 5]],
             rRingMap := #[11, 12, 0], rIntMap := #[5, 0, 6],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (2, 4)] } }
theorem emb_523 : checkWordEmbed dict74 word_523 cf_523 = true := by native_decide
def ms_523 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(4, 2)], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_523 : checkMarkedWordEmbed dict74 word_523 ms_523 [(9, 4)] [(3, 4)] cf_523 = true := by native_decide
theorem red_523 : tangleCReducible dict74 word_523 ms_523 cf_523.r = true := by native_decide
def entry_523 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 523 dict74 word_523 ms_523 cf_523 [(9, 4)] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 3, 17, 18, 19]
      dict74_valid emb_523 memb_523 red_523 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_535 : DCheck18.Conf :=
  { name := "7326.490802", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[10, 11, 12], #[0, 12, 13], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 8], #[0, 5, 7, 8], #[0, 6], #[5, 6]] }
def word_535 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (1, true), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10], lIntMap := #[6, 0, 7],
             mTopMaps := #[#[10, 9, 8, 7, 6], #[6, 5], #[5, 4, 3], #[3, 2]], mBotMaps := #[#[0], #[0], #[0], #[0]], mIntMaps := #[#[0, 6, 5, 8], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 1, 0], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 0), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(0, 1), (5, 2), (4, 2), (3, 2), (2, 2), (1, 2), (0, 0), (0, 2), (1, 3)] } }
theorem emb_535 : checkWordEmbed dict74 word_535 cf_535 = true := by native_decide
def ms_535 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], []],
    rEqR := [], rEqI := [(1, 2)] }
theorem memb_535 : checkMarkedWordEmbed dict74 word_535 ms_535 [] [(0, 1)] cf_535 = true := by native_decide
theorem red_535 : tangleCReducible dict74 word_535 ms_535 cf_535.r = true := by native_decide
def entry_535 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 535 dict74 word_535 ms_535 cf_535 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_535 memb_535 red_535 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_557 : DCheck18.Conf :=
  { name := "7322.172", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 12], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_557 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 12], #[12, 11, 10]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 6]],
             rRingMap := #[10, 9, 8], rIntMap := #[6, 4, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4), (6, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_557 : checkWordEmbed dict74 word_557 cf_557 = true := by native_decide
def ms_557 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_557 : checkMarkedWordEmbed dict74 word_557 ms_557 [] [(0, 5)] cf_557 = true := by native_decide
theorem red_557 : tangleCReducible dict74 word_557 ms_557 cf_557.r = true := by native_decide
def entry_557 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 557 dict74 word_557 ms_557 cf_557 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_557 memb_557 red_557 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_562 : DCheck18.Conf :=
  { name := "7479.363", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[8, 9, 10], #[10], #[0, 12, 13], #[4, 5, 6], #[10, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 8], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[3, 6]] }
def word_562 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false), (3, false), (2, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[4, 5, 6, 7, 8, 9, 10], lIntMap := #[3, 6, 8],
             mTopMaps := #[#[8], #[8], #[10], #[10]], mBotMaps := #[#[4], #[0, 1, 2, 3, 4], #[0], #[12, 13, 0]], mIntMaps := #[#[3, 6, 2], #[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(3, 6), (3, 2), (3, 0), (4, 0), (4, 5)], owner := #[(2, 2), (2, 3), (1, 2), (0, 0), (3, 2), (4, 2), (0, 1), (5, 2), (0, 2)] } }
theorem emb_562 : checkWordEmbed dict74 word_562 cf_562 = true := by native_decide
def ms_562 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(2, 3)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_562 : checkMarkedWordEmbed dict74 word_562 ms_562 [] [(0, 1)] cf_562 = true := by native_decide
theorem red_562 : tangleCReducible dict74 word_562 ms_562 cf_562.r = true := by native_decide
def entry_562 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 562 dict74 word_562 ms_562 cf_562 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_562 memb_562 red_562 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_571 : DCheck18.Conf :=
  { name := "439322.363", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_571 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[7], #[6, 7], #[5, 6], #[4, 5]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_571 : checkWordEmbed dict74 word_571 cf_571 = true := by native_decide
theorem red_571 : tangleDReducible dict74 word_571 cf_571.r = true := by native_decide
def entry_571 : TangleDEntry :=
  mkLinearDEntry 571 dict74 word_571 cf_571 dict74_valid emb_571 red_571
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_573 : DCheck18.Conf :=
  { name := "439563.442802", r := 12, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5], #[7, 8], #[8, 9], #[0, 11], #[5, 6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 8], #[0, 4, 8], #[0, 7, 9], #[0, 6, 9], #[4, 5], #[6, 7]] }
def word_573 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(29, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[6, 7, 9],
             mTopMaps := #[#[8, 7]], mBotMaps := #[#[5, 4, 3, 2, 1, 0]], mIntMaps := #[#[6, 7, 5, 4, 0, 3, 2, 1]],
             rRingMap := #[7, 6, 5], rIntMap := #[5, 4, 8],
             polePairs := #[(6, 7), (5, 4)], owner := #[(1, 4), (1, 7), (1, 6), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_573 : checkWordEmbed dict74 word_573 cf_573 = true := by native_decide
theorem red_573 : tangleDReducible dict74 word_573 cf_573.r = true := by native_decide
def entry_573 : TangleDEntry :=
  mkLinearDEntry 573 dict74 word_573 cf_573 dict74_valid emb_573 red_573
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_594 : DCheck18.Conf :=
  { name := "439384.460806", r := 13, m := 11,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[3], #[], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[3, 4], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4, 8], #[0, 3, 5, 8, 9], #[0, 4, 9], #[0, 7, 10], #[0, 6, 10], #[3, 4, 9], #[4, 5, 8], #[6, 7]] }
def word_594 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 26, rTau := true,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[6, 7, 10],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[8, 7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[7, 6, 0, 1, 2, 3, 4, 5, 8, 9],
             polePairs := #[(6, 7)], owner := #[(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (0, 0), (0, 1), (1, 8), (1, 9), (0, 2)] } }
theorem emb_594 : checkWordEmbed dict74 word_594 cf_594 = true := by native_decide
theorem red_594 : tangleDReducible dict74 word_594 cf_594.r = true := by native_decide
def entry_594 : TangleDEntry :=
  mkLinearDEntry 594 dict74 word_594 cf_594 dict74_valid emb_594 red_594
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_598 : DCheck18.Conf :=
  { name := "439323.136", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_598 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[6], #[10, 9, 8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5, 7]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 5, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (3, 3)] } }
theorem emb_598 : checkWordEmbed dict74 word_598 cf_598 = true := by native_decide
def ms_598 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [] }
theorem memb_598 : checkMarkedWordEmbed dict74 word_598 ms_598 [] [(0, 1)] cf_598 = true := by native_decide
theorem red_598 : tangleCReducible dict74 word_598 ms_598 cf_598.r = true := by native_decide
def entry_598 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 598 dict74 word_598 ms_598 cf_598 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_598 memb_598 red_598 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_624 : DCheck18.Conf :=
  { name := "26359326.126", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8, 9], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_624 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[9, 8, 7], #[11, 10, 9]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 12, 11], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_624 : checkWordEmbed dict74 word_624 cf_624 = true := by native_decide
def ms_624 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(0, 2), (2, 2)], [(2, 1)]], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_624 : checkMarkedWordEmbed dict74 word_624 ms_624 [(7, 5), (9, 5)] [(0, 5)] cf_624 = true := by native_decide
theorem red_624 : tangleCReducible dict74 word_624 ms_624 cf_624.r = true := by native_decide
def entry_624 : TangleCEntryM :=
  mkLinearCEntryM 624 dict74 word_624 ms_624 cf_624 [(7, 5), (9, 5)] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 0, 15, 16, 17]
    dict74_valid emb_624 memb_624 red_624 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def batch09_D_586 : List TangleDEntry := [entry_0, entry_11, entry_20, entry_30, entry_52, entry_66, entry_81, entry_85, entry_87, entry_157, entry_222, entry_237, entry_334, entry_385, entry_392, entry_416, entry_481, entry_571, entry_573, entry_594]
def batch09_C_586 : List TangleCEntry := []
def batch09_CF_586 : List TangleCEntryF := [entry_111, entry_125, entry_128, entry_144, entry_160, entry_180, entry_193, entry_211, entry_245, entry_259, entry_274, entry_300, entry_314, entry_352, entry_367, entry_368, entry_431, entry_446, entry_463, entry_477, entry_502, entry_523, entry_535, entry_557, entry_562, entry_598]
def batch09_CM_586 : List TangleCEntryM := [entry_287, entry_488, entry_624]

def batch09_D_585 : List TangleDEntry := [entry_0, entry_11, entry_20, entry_30, entry_52, entry_66, entry_81, entry_85, entry_87, entry_157, entry_222, entry_237, entry_334, entry_385, entry_392, entry_416, entry_481, entry_571, entry_573, entry_594]
def batch09_C_585 : List TangleCEntry := []
def batch09_CF_585 : List TangleCEntryF := [entry_111, entry_125, entry_128, entry_144, entry_160, entry_180, entry_193, entry_211, entry_245, entry_259, entry_274, entry_300, entry_314, entry_352, entry_367, entry_368, entry_431, entry_446, entry_463, entry_477, entry_502, entry_523, entry_535, entry_557, entry_562, entry_598]
def batch09_CM_585 : List TangleCEntryM := [entry_287, entry_488, entry_624]

end TangleCerts
