import TangleTables74

/-! # TangleBatch02: Compositional Tangle Reducibility Certificates (49 configs) -/

namespace TangleCerts
open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

def cf_10 : DCheck18.Conf :=
  { name := "3.1324802", r := 10, m := 7,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[0, 8, 9], #[1, 2, 3], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6], #[1, 2], #[3, 4]] }
def word_10 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(13, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 9, 8, 7, 6, 5, 4], lIntMap := #[3, 4, 6],
             mTopMaps := #[#[4, 3]], mBotMaps := #[#[1, 0]], mIntMaps := #[#[3, 4, 2, 1, 0]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 1, 5],
             polePairs := #[(3, 4), (2, 1)], owner := #[(1, 4), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2)] } }
theorem emb_10 : checkWordEmbed dict74 word_10 cf_10 = true := by native_decide
def ms_10 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)]], mEqB := #[[(1, 1)]], mEqI := #[[]],
    rEqR := [], rEqI := [] }
theorem memb_10 : checkMarkedWordEmbed dict74 word_10 ms_10 [(0, 4), (4, 3), (6, 3), (8, 4)] [] cf_10 = true := by native_decide
theorem red_10 : tangleCReducible dict74 word_10 ms_10 cf_10.r = true := by native_decide
def entry_10 : TangleCEntryM :=
  mkLinearCEntryM 10 dict74 word_10 ms_10 cf_10 [(0, 4), (4, 3), (6, 3), (8, 4)] [] [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 3, 10, 3, 11, 4, 12]
    dict74_valid emb_10 memb_10 red_10 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_35 : DCheck18.Conf :=
  { name := "126.7562", r := 10, m := 6,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_35 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[8, 9, 0], rIntMap := #[4, 0, 5],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2)] } }
theorem emb_35 : checkWordEmbed dict74 word_35 cf_35 = true := by native_decide
def ms_35 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_35 : checkMarkedWordEmbed dict74 word_35 ms_35 [] [(0, 3)] cf_35 = true := by native_decide
theorem red_35 : tangleCReducible dict74 word_35 ms_35 cf_35.r = true := by native_decide
def entry_35 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 35 dict74 word_35 ms_35 cf_35 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_35 memb_35 red_35 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_42 : DCheck18.Conf :=
  { name := "3.3700802", r := 11, m := 8,
    ringAdj := #[#[0, 4], #[0, 1], #[3, 4], #[4, 5, 6], #[0, 9, 10], #[1, 2, 3], #[6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2, 5], #[0, 1, 5], #[0, 4, 6], #[0, 3, 6, 7], #[1, 2], #[3, 4, 7], #[4, 6]] }
def word_42 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false), (13, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[4, 6, 7],
             mTopMaps := #[#[0], #[0, 1]], mBotMaps := #[#[4, 5, 6], #[3, 4]], mIntMaps := #[#[4, 6, 3], #[4, 3, 1, 2, 0]],
             rRingMap := #[1, 2, 3], rIntMap := #[1, 2, 5],
             polePairs := #[(4, 6), (4, 3), (1, 2)], owner := #[(2, 4), (2, 2), (2, 3), (1, 2), (0, 0), (3, 2), (0, 1), (0, 2)] } }
theorem emb_42 : checkWordEmbed dict74 word_42 cf_42 = true := by native_decide
def ms_42 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_42 : checkMarkedWordEmbed dict74 word_42 ms_42 [] [(3, 6)] cf_42 = true := by native_decide
theorem red_42 : tangleCReducible dict74 word_42 ms_42 cf_42.r = true := by native_decide
def entry_42 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 42 dict74 word_42 ms_42 cf_42 [] [(3, 6)] [0, 1, 2, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_42 memb_42 red_42 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_57 : DCheck18.Conf :=
  { name := "126.22082", r := 11, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_57 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1], #[0], #[0]], mBotMaps := #[#[6], #[5, 6], #[3, 4, 5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_57 : checkWordEmbed dict74 word_57 cf_57 = true := by native_decide
def ms_57 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_57 : checkMarkedWordEmbed dict74 word_57 ms_57 [] [(0, 3)] cf_57 = true := by native_decide
theorem red_57 : tangleCReducible dict74 word_57 ms_57 cf_57.r = true := by native_decide
def entry_57 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 57 dict74 word_57 ms_57 cf_57 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_57 memb_57 red_57 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_74 : DCheck18.Conf :=
  { name := "126.22086", r := 12, m := 7,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_74 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1], #[0], #[0]], mBotMaps := #[#[7], #[5, 6, 7], #[3, 4, 5]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_74 : checkWordEmbed dict74 word_74 cf_74 = true := by native_decide
def ms_74 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [(0, 2)], [(2, 1)]], mEqI := #[[(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_74 : checkMarkedWordEmbed dict74 word_74 ms_74 [(5, 3)] [(0, 4)] cf_74 = true := by native_decide
theorem red_74 : tangleCReducible dict74 word_74 ms_74 cf_74.r = true := by native_decide
def entry_74 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 74 dict74 word_74 ms_74 cf_74 [(5, 3)] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 3, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_74 memb_74 red_74 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_96 : DCheck18.Conf :=
  { name := "2.82101966", r := 12, m := 8,
    ringAdj := #[#[], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 1, 5, 7], #[5, 6]] }
def word_96 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 4, rTau := true,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[5, 6, 7],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(5, 6)], owner := #[(1, 2), (1, 4), (1, 5), (1, 6), (1, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_96 : checkWordEmbed dict74 word_96 cf_96 = true := by native_decide
theorem red_96 : tangleDReducible dict74 word_96 cf_96.r = true := by native_decide
def entry_96 : TangleDEntry :=
  mkLinearDEntry 96 dict74 word_96 cf_96 dict74_valid emb_96 red_96
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_101 : DCheck18.Conf :=
  { name := "126.25866", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_101 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (0, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[8, 7], #[7], #[7, 6, 5], #[5, 4, 3]], mBotMaps := #[#[0], #[1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[3, 2, 1], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_101 : checkWordEmbed dict74 word_101 cf_101 = true := by native_decide
def ms_101 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_101 : checkMarkedWordEmbed dict74 word_101 ms_101 [] [(0, 3)] cf_101 = true := by native_decide
theorem red_101 : tangleCReducible dict74 word_101 ms_101 cf_101.r = true := by native_decide
def entry_101 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 101 dict74 word_101 ms_101 cf_101 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_101 memb_101 red_101 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_118 : DCheck18.Conf :=
  { name := "122.1024", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5], #[0, 9, 10], #[5, 6, 7], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_118 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 10, 9], #[0]], mBotMaps := #[#[5], #[5], #[7, 6, 5]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[9, 8, 7], rIntMap := #[4, 5, 6],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_118 : checkWordEmbed dict74 word_118 cf_118 = true := by native_decide
def ms_118 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], []],
    rEqR := [], rEqI := [] }
theorem memb_118 : checkMarkedWordEmbed dict74 word_118 ms_118 [] [(0, 1)] cf_118 = true := by native_decide
theorem red_118 : tangleCReducible dict74 word_118 ms_118 cf_118.r = true := by native_decide
def entry_118 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 118 dict74 word_118 ms_118 cf_118 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_118 memb_118 red_118 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_137 : DCheck18.Conf :=
  { name := "122.1031", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[0, 10, 11], #[6, 7, 8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4], #[0, 2], #[0, 1, 3], #[0, 2, 4, 5], #[0, 3, 5, 6], #[3, 4, 6], #[4, 5]] }
def word_137 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0, 11, 10], #[0]], mBotMaps := #[#[6, 5], #[5], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[3, 0, 4], #[4, 3, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[4, 5, 6],
             polePairs := #[(0, 2), (0, 3), (4, 3), (4, 5)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_137 : checkWordEmbed dict74 word_137 cf_137 = true := by native_decide
def ms_137 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[(0, 2)], [], [(2, 1)]], mEqI := #[[(1, 2)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_137 : checkMarkedWordEmbed dict74 word_137 ms_137 [(6, 3)] [(2, 3), (3, 4)] cf_137 = true := by native_decide
theorem red_137 : tangleCReducible dict74 word_137 ms_137 cf_137.r = true := by native_decide
def entry_137 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 137 dict74 word_137 ms_137 cf_137 [(6, 3)] [(2, 3), (3, 4)] [0, 1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 2, 11, 12, 13, 14, 15]
      dict74_valid emb_137 memb_137 red_137 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_149 : DCheck18.Conf :=
  { name := "126.489786", r := 12, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6], #[8, 9, 10], #[0, 10, 11], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_149 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (2, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6], #[6]], mBotMaps := #[#[0], #[0], #[8, 9, 10, 11, 0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5, 6]],
             rRingMap := #[6, 7, 8], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 3), (4, 2)] } }
theorem emb_149 : checkWordEmbed dict74 word_149 cf_149 = true := by native_decide
theorem red_149 : tangleDReducible dict74 word_149 cf_149.r = true := by native_decide
def entry_149 : TangleDEntry :=
  mkLinearDEntry 149 dict74 word_149 cf_149 dict74_valid emb_149 red_149
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_167 : DCheck18.Conf :=
  { name := "186.504480", r := 13, m := 9,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[9, 10], #[0, 12], #[1, 2, 3], #[7, 8, 9], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8], #[1, 2], #[3, 4], #[4, 5]] }
def word_167 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(17, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5, 6, 7]], mBotMaps := #[#[9, 10, 11, 12, 0]], mIntMaps := #[#[2, 1, 3, 4, 0, 5, 8]],
             rRingMap := #[7, 8, 9], rIntMap := #[3, 4, 7],
             polePairs := #[(2, 1), (3, 4)], owner := #[(1, 4), (0, 1), (0, 0), (1, 2), (1, 3), (1, 5), (0, 2), (2, 2), (1, 6)] } }
theorem emb_167 : checkWordEmbed dict74 word_167 cf_167 = true := by native_decide
theorem red_167 : tangleDReducible dict74 word_167 cf_167.r = true := by native_decide
def entry_167 : TangleDEntry :=
  mkLinearDEntry 167 dict74 word_167 cf_167 dict74_valid emb_167 red_167
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_175 : DCheck18.Conf :=
  { name := "186.3683280", r := 12, m := 10,
    ringAdj := #[#[0, 5], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[0, 10, 11], #[1, 2, 3], #[7, 8], #[8], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 6], #[0, 4, 7], #[0, 3, 5, 7, 8], #[0, 4, 8, 9], #[1, 2], #[3, 4, 8], #[4, 5, 7, 9], #[5, 8]] }
def word_175 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(16, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5, 6, 7, 8]], mBotMaps := #[#[10, 11, 0]], mIntMaps := #[#[1, 2, 5, 8, 0, 4, 3, 7]],
             rRingMap := #[8, 9, 10], rIntMap := #[8, 5, 9],
             polePairs := #[(2, 1), (8, 5)], owner := #[(1, 4), (0, 1), (0, 0), (1, 6), (1, 5), (1, 2), (0, 2), (1, 7), (1, 3), (2, 2)] } }
theorem emb_175 : checkWordEmbed dict74 word_175 cf_175 = true := by native_decide
theorem red_175 : tangleDReducible dict74 word_175 cf_175.r = true := by native_decide
def entry_175 : TangleDEntry :=
  mkLinearDEntry 175 dict74 word_175 cf_175 dict74_valid emb_175 red_175
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_186 : DCheck18.Conf :=
  { name := "126.26822", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6], #[6, 7, 8], #[0, 12], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_186 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (0, true), (1, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6], #[6, 7, 8], #[6], #[8, 9, 10]], mBotMaps := #[#[0], #[0], #[12, 0], #[0]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[5, 4, 6]],
             rRingMap := #[10, 11, 12], rIntMap := #[6, 5, 7],
             polePairs := #[(2, 0), (3, 0), (4, 0), (4, 5), (6, 5)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_186 : checkWordEmbed dict74 word_186 cf_186 = true := by native_decide
def ms_186 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(1, 2)], [(0, 0)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_186 : checkMarkedWordEmbed dict74 word_186 ms_186 [(0, 5)] [(0, 3), (4, 5)] cf_186 = true := by native_decide
theorem red_186 : tangleCReducible dict74 word_186 ms_186 cf_186.r = true := by native_decide
def entry_186 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 186 dict74 word_186 ms_186 cf_186 [(0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_186 memb_186 red_186 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_199 : DCheck18.Conf :=
  { name := "486.22802", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[5, 6], #[6, 7], #[7, 8, 9], #[0, 11, 12], #[3, 4, 5], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_199 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, true), (1, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[6, 5, 4, 3, 2, 1], lIntMap := #[1, 2, 6],
             mTopMaps := #[#[1, 0], #[0], #[0], #[0, 12, 11]], mBotMaps := #[#[5], #[7, 6], #[9, 8, 7], #[7]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[11, 10, 9], rIntMap := #[5, 4, 7],
             polePairs := #[(1, 2), (0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(1, 2), (0, 0), (0, 1), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_199 : checkWordEmbed dict74 word_199 cf_199 = true := by native_decide
def ms_199 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_199 : checkMarkedWordEmbed dict74 word_199 ms_199 [] [(0, 3)] cf_199 = true := by native_decide
theorem red_199 : tangleCReducible dict74 word_199 ms_199 cf_199.r = true := by native_decide
def entry_199 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 199 dict74 word_199 ms_199 cf_199 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_199 memb_199 red_199 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_201 : DCheck18.Conf :=
  { name := "0.57730082", r := 11, m := 9,
    ringAdj := #[#[], #[0], #[0, 1], #[3, 4, 5], #[5, 6, 7], #[], #[1, 2, 3], #[7, 8, 9], #[0, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 8], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 1, 4, 7, 8], #[2, 3], #[4, 5, 8], #[1, 5, 7]] }
def word_201 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[], rIdx := 18, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[3, 2, 6],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[5, 6, 7, 8, 9, 10, 0], rIntMap := #[2, 3, 0, 4, 1, 5, 7, 8],
             polePairs := #[(3, 2)], owner := #[(1, 2), (1, 4), (0, 1), (0, 0), (1, 3), (1, 5), (0, 2), (1, 6), (1, 7)] } }
theorem emb_201 : checkWordEmbed dict74 word_201 cf_201 = true := by native_decide
theorem red_201 : tangleDReducible dict74 word_201 cf_201.r = true := by native_decide
def entry_201 : TangleDEntry :=
  mkLinearDEntry 201 dict74 word_201 cf_201 dict74_valid emb_201 red_201
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_206 : DCheck18.Conf :=
  { name := "142.1324806", r := 14, m := 9,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3], #[6, 7, 8], #[8, 9, 10], #[0, 12, 13], #[5, 6], #[10, 11, 12], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6, 8], #[0, 2, 6], #[0, 5, 7], #[0, 4, 7], #[2, 3, 8], #[4, 5], #[2, 6]] }
def word_206 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(12, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 13, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8, 7, 6], #[6, 5]], mBotMaps := #[#[3, 2, 1, 0], #[2]], mIntMaps := #[#[4, 5, 3, 2, 0, 1], #[2, 3, 6]],
             rRingMap := #[5, 4, 3], rIntMap := #[6, 2, 8],
             polePairs := #[(4, 5), (3, 2), (6, 2)], owner := #[(1, 4), (1, 5), (1, 3), (1, 2), (0, 0), (0, 1), (2, 2), (0, 2), (3, 2)] } }
theorem emb_206 : checkWordEmbed dict74 word_206 cf_206 = true := by native_decide
def ms_206 : MarkedSlotArgs :=
  { lEqR := [(4, 0), (6, 0), (0, 1), (2, 1)], lEqI := [],
    mEqT := #[[(0, 0)], []], mEqB := #[[(3, 1)], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_206 : checkMarkedWordEmbed dict74 word_206 ms_206 [(0, 5), (8, 4), (10, 4), (12, 5)] [] cf_206 = true := by native_decide
theorem red_206 : tangleCReducible dict74 word_206 ms_206 cf_206.r = true := by native_decide
def entry_206 : TangleCEntryM :=
  mkLinearCEntryM 206 dict74 word_206 ms_206 cf_206 [(0, 5), (8, 4), (10, 4), (12, 5)] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 10, 11, 12, 13, 14, 15, 4, 16, 4, 17, 5, 18]
    dict74_valid emb_206 memb_206 red_206 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_229 : DCheck18.Conf :=
  { name := "186.23346", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[2, 3, 4], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 7], #[1, 2], #[4, 5, 8], #[4, 7]] }
def word_229 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(1, false), (0, true), (1, true), (0, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[5, 6, 7], #[7, 8], #[7], #[7]], mBotMaps := #[#[0, 1], #[0], #[0], #[12, 13, 0], #[10, 11, 12]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5], #[4, 5, 7]],
             rRingMap := #[8, 9, 10], rIntMap := #[4, 7, 8],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5), (4, 7)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2), (6, 2)] } }
theorem emb_229 : checkWordEmbed dict74 word_229 cf_229 = true := by native_decide
def ms_229 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_229 : checkMarkedWordEmbed dict74 word_229 ms_229 [] [(0, 5)] cf_229 = true := by native_decide
theorem red_229 : tangleCReducible dict74 word_229 ms_229 cf_229.r = true := by native_decide
def entry_229 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 229 dict74 word_229 ms_229 cf_229 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_229 memb_229 red_229 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_251 : DCheck18.Conf :=
  { name := "2.504980", r := 13, m := 8,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7], #[2, 3], #[4, 5]] }
def word_251 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false), (0, true), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8], #[8, 7, 6], #[6]], mBotMaps := #[#[0], #[0], #[4, 3, 2, 1, 0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[3, 0, 2, 1]],
             rRingMap := #[6, 5, 4], rIntMap := #[3, 2, 6],
             polePairs := #[(4, 5), (4, 0), (3, 0), (3, 2)], owner := #[(1, 2), (3, 3), (3, 2), (2, 2), (0, 0), (0, 1), (4, 2), (0, 2)] } }
theorem emb_251 : checkWordEmbed dict74 word_251 cf_251 = true := by native_decide
def ms_251 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [], [(1, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_251 : checkMarkedWordEmbed dict74 word_251 ms_251 [] [(0, 1)] cf_251 = true := by native_decide
theorem red_251 : tangleCReducible dict74 word_251 ms_251 cf_251.r = true := by native_decide
def entry_251 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 251 dict74 word_251 ms_251 cf_251 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_251 memb_251 red_251 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_257 : DCheck18.Conf :=
  { name := "140.8164", r := 12, m := 8,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[], #[8, 9, 10], #[0, 10, 11], #[5, 6], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 7], #[0, 3, 5, 7], #[0, 4], #[2, 3, 7], #[3, 4, 6]] }
def word_257 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(6, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4, 5], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[5, 6, 7, 8, 9, 10]], mBotMaps := #[#[0]], mIntMaps := #[#[0, 2, 4, 3, 6, 7]],
             rRingMap := #[10, 11, 0], rIntMap := #[4, 0, 5],
             polePairs := #[(2, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 3), (1, 2), (2, 2), (1, 4), (1, 5)] } }
theorem emb_257 : checkWordEmbed dict74 word_257 cf_257 = true := by native_decide
def ms_257 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[(0, 3)]],
    rEqR := [], rEqI := [] }
theorem memb_257 : checkMarkedWordEmbed dict74 word_257 ms_257 [] [(0, 3)] cf_257 = true := by native_decide
theorem red_257 : tangleCReducible dict74 word_257 ms_257 cf_257.r = true := by native_decide
def entry_257 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 257 dict74 word_257 ms_257 cf_257 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_257 memb_257 red_257 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_264 : DCheck18.Conf :=
  { name := "196.22802", r := 13, m := 8,
    ringAdj := #[#[0, 1], #[1, 2], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0, 11, 12], #[2, 3, 4], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_264 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, true), (0, true), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[1, 2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[4], #[6, 7], #[7, 8, 9], #[7]], mBotMaps := #[#[0, 1], #[0], #[0], #[11, 12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[9, 10, 11], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_264 : checkWordEmbed dict74 word_264 cf_264 = true := by native_decide
def ms_264 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[(0, 0)], [(1, 2)], [(0, 1)], []], mEqB := #[[], [], [], []], mEqI := #[[(0, 2)], [(0, 1)], [], []],
    rEqR := [], rEqI := [] }
theorem memb_264 : checkMarkedWordEmbed dict74 word_264 ms_264 [(4, 2), (7, 3)] [(0, 2)] cf_264 = true := by native_decide
theorem red_264 : tangleCReducible dict74 word_264 ms_264 cf_264.r = true := by native_decide
def entry_264 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 264 dict74 word_264 ms_264 cf_264 [(4, 2), (7, 3)] [(0, 2)] [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12, 2, 13, 14, 15, 16, 17]
      dict74_valid emb_264 memb_264 red_264 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_277 : DCheck18.Conf :=
  { name := "124.3682817", r := 14, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2], #[6, 7, 8], #[8, 9], #[0, 12, 13], #[2, 3, 4], #[9, 10], #[4, 5, 6], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 6, 8], #[0, 5, 7], #[0, 4, 7, 9], #[2, 3, 8], #[4, 5, 9], #[3, 6], #[5, 7]] }
def word_277 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (7, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 10, 11, 12, 13, 0], lIntMap := #[5, 7, 9],
             mTopMaps := #[#[0], #[0, 1, 2], #[2, 3, 4]], mBotMaps := #[#[8, 9], #[6, 7, 8], #[6]], mIntMaps := #[#[5, 7, 4], #[5, 4, 2, 3, 0, 1], #[3, 2, 6]],
             rRingMap := #[4, 5, 6], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 7), (5, 4), (2, 3), (6, 3)], owner := #[(2, 4), (2, 5), (2, 2), (2, 3), (1, 2), (0, 0), (3, 2), (0, 1), (4, 2), (0, 2)] } }
theorem emb_277 : checkWordEmbed dict74 word_277 cf_277 = true := by native_decide
def ms_277 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(4, 5)], []],
    rEqR := [], rEqI := [] }
theorem memb_277 : checkMarkedWordEmbed dict74 word_277 ms_277 [] [(0, 1)] cf_277 = true := by native_decide
theorem red_277 : tangleCReducible dict74 word_277 ms_277 cf_277.r = true := by native_decide
def entry_277 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 277 dict74 word_277 ms_277 cf_277 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_277 memb_277 red_277 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_292 : DCheck18.Conf :=
  { name := "140.61862", r := 14, m := 9,
    ringAdj := #[#[0, 1], #[1, 2, 3], #[3, 4, 5], #[7], #[7, 8], #[0, 12, 13], #[5, 6, 7], #[8, 9, 10], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6], #[0, 3, 5, 7], #[0, 4, 7, 8], #[2, 3], #[4, 5, 8], #[5, 7]] }
def word_292 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(1, false), (1, true), (2, false), (3, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 13, 0], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[0], #[0, 1], #[0], #[0]], mBotMaps := #[#[7, 8], #[7], #[7], #[3, 4, 5, 6, 7]], mIntMaps := #[#[5, 7, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2, 6]],
             rRingMap := #[1, 2, 3], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 7), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 0), (4, 3), (0, 1), (0, 2)] } }
theorem emb_292 : checkWordEmbed dict74 word_292 cf_292 = true := by native_decide
def ms_292 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_292 : checkMarkedWordEmbed dict74 word_292 ms_292 [] [(0, 3)] cf_292 = true := by native_decide
theorem red_292 : tangleCReducible dict74 word_292 ms_292 cf_292.r = true := by native_decide
def entry_292 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 292 dict74 word_292 ms_292 cf_292 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      dict74_valid emb_292 memb_292 red_292 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_307 : DCheck18.Conf :=
  { name := "184.23356", r := 14, m := 10,
    ringAdj := #[#[0, 1], #[1, 2], #[], #[5, 6, 7], #[7, 8], #[0, 12, 13], #[2, 3], #[3, 4, 5], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 7], #[0, 2, 4, 7], #[0, 3, 5, 8, 9], #[0, 4, 8], #[1, 2, 7], #[2, 3, 6], #[4, 5, 9], #[4, 8]] }
def word_307 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, true), (0, false)], rIdx := 1, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[8, 4, 9],
             mTopMaps := #[#[12, 13, 0], #[0, 1], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7]], mIntMaps := #[#[4, 8, 5], #[4, 5, 0], #[0, 4, 3]],
             rRingMap := #[1, 2, 3, 4, 5], rIntMap := #[0, 3, 2, 7, 1, 6],
             polePairs := #[(8, 4), (5, 4), (0, 4), (0, 3)], owner := #[(2, 2), (4, 4), (4, 2), (3, 2), (0, 1), (1, 2), (4, 5), (4, 3), (0, 0), (0, 2)] } }
theorem emb_307 : checkWordEmbed dict74 word_307 cf_307 = true := by native_decide
def ms_307 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_307 : checkMarkedWordEmbed dict74 word_307 ms_307 [] [(0, 5)] cf_307 = true := by native_decide
theorem red_307 : tangleCReducible dict74 word_307 ms_307 cf_307.r = true := by native_decide
def entry_307 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 307 dict74 word_307 ms_307 cf_307 [] [(0, 5)] [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_307 memb_307 red_307 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_321 : DCheck18.Conf :=
  { name := "140.444436", r := 14, m := 10,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[6, 7, 8], #[8, 9, 10], #[], #[0, 13], #[4, 5, 6], #[10, 11, 12], #[12, 13]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7], #[0, 3, 5, 8], #[0, 4, 6, 8, 9], #[0, 5, 9], #[2, 3], #[4, 5, 9], #[5, 6, 8]] }
def word_321 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (0, true)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6, 7, 8], #[8, 9, 10]], mBotMaps := #[#[0], #[0]], mIntMaps := #[#[0, 2, 3, 7], #[0, 3, 4]],
             rRingMap := #[10, 11, 12, 13, 0], rIntMap := #[0, 4, 5, 8, 6, 9],
             polePairs := #[(2, 0), (3, 0), (4, 0)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (3, 4), (1, 3), (3, 3), (3, 5)] } }
theorem emb_321 : checkWordEmbed dict74 word_321 cf_321 = true := by native_decide
def ms_321 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(1, 2)],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_321 : checkMarkedWordEmbed dict74 word_321 ms_321 [] [(0, 1)] cf_321 = true := by native_decide
theorem red_321 : tangleCReducible dict74 word_321 ms_321 cf_321.r = true := by native_decide
def entry_321 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 321 dict74 word_321 ms_321 cf_321 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_321 memb_321 red_321 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_323 : DCheck18.Conf :=
  { name := "7322.122", r := 9, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[0, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_323 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 8, 7], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_323 : checkWordEmbed dict74 word_323 cf_323 = true := by native_decide
theorem red_323 : tangleDReducible dict74 word_323 cf_323.r = true := by native_decide
def entry_323 : TangleDEntry :=
  mkLinearDEntry 323 dict74 word_323 cf_323 dict74_valid emb_323 red_323
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_326 : DCheck18.Conf :=
  { name := "7322.126", r := 10, m := 6,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4]] }
def word_326 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0]], mBotMaps := #[#[6, 5], #[8, 7, 6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4]],
             rRingMap := #[0, 9, 8], rIntMap := #[0, 4, 5],
             polePairs := #[(0, 2), (0, 3), (0, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2)] } }
theorem emb_326 : checkWordEmbed dict74 word_326 cf_326 = true := by native_decide
def ms_326 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], []],
    rEqR := [], rEqI := [] }
theorem memb_326 : checkMarkedWordEmbed dict74 word_326 ms_326 [] [(0, 1)] cf_326 = true := by native_decide
theorem red_326 : tangleCReducible dict74 word_326 ms_326 cf_326.r = true := by native_decide
def entry_326 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 326 dict74 word_326 ms_326 cf_326 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_326 memb_326 red_326 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_339 : DCheck18.Conf :=
  { name := "7562.363", r := 11, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7], #[0, 9, 10], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_339 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 0], lIntMap := #[5, 4, 6],
             mTopMaps := #[#[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_339 : checkWordEmbed dict74 word_339 cf_339 = true := by native_decide
def ms_339 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_339 : checkMarkedWordEmbed dict74 word_339 ms_339 [] [(0, 3)] cf_339 = true := by native_decide
theorem red_339 : tangleCReducible dict74 word_339 ms_339 cf_339.r = true := by native_decide
def entry_339 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 339 dict74 word_339 ms_339 cf_339 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
      dict74_valid emb_339 memb_339 red_339 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_358 : DCheck18.Conf :=
  { name := "7568.126", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[9, 10], #[0, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6], #[0, 4], #[3, 4]] }
def word_358 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(3, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 9, 8, 7, 6], lIntMap := #[3, 4, 6],
             mTopMaps := #[#[6], #[6, 5, 4]], mBotMaps := #[#[2, 1, 0, 11, 10], #[0]], mIntMaps := #[#[3, 4, 0, 5], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(3, 4), (3, 0), (2, 0)], owner := #[(1, 2), (3, 2), (2, 2), (0, 0), (0, 1), (1, 3), (0, 2)] } }
theorem emb_358 : checkWordEmbed dict74 word_358 cf_358 = true := by native_decide
def ms_358 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], []], mEqB := #[[], []], mEqI := #[[], [(1, 2)]],
    rEqR := [], rEqI := [] }
theorem memb_358 : checkMarkedWordEmbed dict74 word_358 ms_358 [] [(2, 3)] cf_358 = true := by native_decide
theorem red_358 : tangleCReducible dict74 word_358 ms_358 cf_358.r = true := by native_decide
def entry_358 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 358 dict74 word_358 ms_358 cf_358 [] [(2, 3)] [0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
      dict74_valid emb_358 memb_358 red_358 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_376 : DCheck18.Conf :=
  { name := "7326.372", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7], #[0, 11, 12], #[9, 10, 11], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6, 7], #[0, 4, 6], #[4, 5, 7], #[4, 6]] }
def word_376 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11], lIntMap := #[6, 4, 7],
             mTopMaps := #[#[11, 12, 0], #[0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[4, 6, 5], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (0, 0), (0, 2)] } }
theorem emb_376 : checkWordEmbed dict74 word_376 cf_376 = true := by native_decide
def ms_376 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(1, 2)], []],
    rEqR := [], rEqI := [] }
theorem memb_376 : checkMarkedWordEmbed dict74 word_376 ms_376 [] [(3, 4)] cf_376 = true := by native_decide
theorem red_376 : tangleCReducible dict74 word_376 ms_376 cf_376.r = true := by native_decide
def entry_376 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 376 dict74 word_376 ms_376 cf_376 [] [(3, 4)] [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_376 memb_376 red_376 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_382 : DCheck18.Conf :=
  { name := "2.584517962", r := 12, m := 9,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[3, 4, 5], #[5, 6, 7], #[7, 8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6, 7], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 1, 5, 7, 8], #[1, 6, 8], #[6, 7]] }
def word_382 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, false)], rIdx := 4, rTau := true,
    emb := { lRingMap := #[0, 11, 10, 9, 8, 7], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[7]], mBotMaps := #[#[0]], mIntMaps := #[#[6, 7, 1]],
             rRingMap := #[7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[1, 6, 0, 5, 2, 3, 4],
             polePairs := #[(6, 7), (6, 1)], owner := #[(2, 2), (1, 2), (2, 4), (2, 5), (2, 6), (2, 3), (0, 0), (0, 1), (0, 2)] } }
theorem emb_382 : checkWordEmbed dict74 word_382 cf_382 = true := by native_decide
theorem red_382 : tangleDReducible dict74 word_382 cf_382.r = true := by native_decide
def entry_382 : TangleDEntry :=
  mkLinearDEntry 382 dict74 word_382 cf_382 dict74_valid emb_382 red_382
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_409 : DCheck18.Conf :=
  { name := "7322.380", r := 12, m := 7,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7, 8], #[0, 10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6], #[4, 5]] }
def word_409 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (0, false), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0, 11, 10]], mBotMaps := #[#[6, 5], #[8, 7, 6], #[6]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 9, 8], rIntMap := #[5, 4, 6],
             polePairs := #[(0, 2), (0, 3), (0, 4), (5, 4)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2)] } }
theorem emb_409 : checkWordEmbed dict74 word_409 cf_409 = true := by native_decide
def ms_409 : MarkedSlotArgs :=
  { lEqR := [(3, 0)], lEqI := [],
    mEqT := #[[], [], [(0, 2)]], mEqB := #[[], [], []], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)]],
    rEqR := [], rEqI := [(0, 1)] }
theorem memb_409 : checkMarkedWordEmbed dict74 word_409 ms_409 [(2, 0), (0, 5)] [(0, 3), (4, 5)] cf_409 = true := by native_decide
theorem red_409 : tangleCReducible dict74 word_409 ms_409 cf_409.r = true := by native_decide
def entry_409 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 409 dict74 word_409 ms_409 cf_409 [(2, 0), (0, 5)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 3, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14]
      dict74_valid emb_409 memb_409 red_409 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_421 : DCheck18.Conf :=
  { name := "7328.140", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[8, 9], #[0, 11], #[6, 7, 8], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4], #[4, 5]] }
def word_421 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (8, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[4, 5, 7],
             mTopMaps := #[#[8], #[8, 7, 6, 5], #[5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3, 6], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (2, 3), (0, 2)] } }
theorem emb_421 : checkWordEmbed dict74 word_421 cf_421 = true := by native_decide
theorem red_421 : tangleDReducible dict74 word_421 cf_421.r = true := by native_decide
def entry_421 : TangleDEntry :=
  mkLinearDEntry 421 dict74 word_421 cf_421 dict74_valid emb_421 red_421
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_423 : DCheck18.Conf :=
  { name := "7340.363", r := 11, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[], #[0, 9, 10], #[7, 8], #[8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4, 6], #[0, 3, 5, 6, 7], #[0, 4, 7], #[3, 4, 7], #[4, 5, 6]] }
def word_423 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 1, rTau := true,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0]], mBotMaps := #[#[7, 6, 5]], mIntMaps := #[#[0, 2, 3]],
             rRingMap := #[0, 10, 9, 8, 7], rIntMap := #[3, 0, 4, 5, 6, 7],
             polePairs := #[(0, 2), (0, 3)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] } }
theorem emb_423 : checkWordEmbed dict74 word_423 cf_423 = true := by native_decide
theorem red_423 : tangleDReducible dict74 word_423 cf_423.r = true := by native_decide
def entry_423 : TangleDEntry :=
  mkLinearDEntry 423 dict74 word_423 cf_423 dict74_valid emb_423 red_423
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_435 : DCheck18.Conf :=
  { name := "7322.3686520", r := 13, m := 9,
    ringAdj := #[#[0, 5], #[0, 1, 2], #[2, 3], #[3, 4, 5], #[5, 6, 7], #[7], #[0, 11, 12], #[7, 8, 9], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2], #[0, 5], #[0, 4, 6, 7], #[0, 5, 7, 8], #[5, 6, 8], #[6, 7]] }
def word_435 : GluingWordSpec :=
  { lIdx := 3, lTau := false, mids := #[(2, false)], rIdx := 12, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12, 0], lIntMap := #[6, 7, 8],
             mTopMaps := #[#[0]], mBotMaps := #[#[7]], mIntMaps := #[#[6, 7, 5]],
             rRingMap := #[0, 1, 2, 3, 4, 5, 6, 7], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(6, 7), (6, 5)], owner := #[(2, 2), (2, 4), (2, 5), (2, 6), (2, 3), (1, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_435 : checkWordEmbed dict74 word_435 cf_435 = true := by native_decide
def ms_435 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[]], mEqB := #[[]], mEqI := #[[]],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_435 : checkMarkedWordEmbed dict74 word_435 ms_435 [] [(0, 1)] cf_435 = true := by native_decide
theorem red_435 : tangleCReducible dict74 word_435 ms_435 cf_435.r = true := by native_decide
def entry_435 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 435 dict74 word_435 ms_435 cf_435 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_435 memb_435 red_435 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_442 : DCheck18.Conf :=
  { name := "8823.442802", r := 12, m := 10,
    ringAdj := #[#[0, 8], #[0, 1, 2], #[2, 3, 4], #[], #[7, 8], #[8, 9], #[0, 11], #[4, 5, 6], #[6, 7], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3, 7], #[0, 2, 4, 7, 8], #[0, 3, 8], #[0, 6, 9], #[0, 5, 9], #[2, 3, 8], #[3, 4, 7], #[5, 6]] }
def word_442 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[], rIdx := 22, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 6, 9],
             mTopMaps := #[], mBotMaps := #[], mIntMaps := #[],
             rRingMap := #[8, 7, 6, 5, 4, 3, 2, 1, 0], rIntMap := #[5, 6, 0, 4, 3, 2, 1, 8, 7],
             polePairs := #[(5, 6)], owner := #[(1, 2), (1, 6), (1, 5), (1, 4), (1, 3), (0, 0), (0, 1), (1, 8), (1, 7), (0, 2)] } }
theorem emb_442 : checkWordEmbed dict74 word_442 cf_442 = true := by native_decide
def ms_442 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[], mEqB := #[], mEqI := #[],
    rEqR := [], rEqI := [(2, 4)] }
theorem memb_442 : checkMarkedWordEmbed dict74 word_442 ms_442 [] [(0, 3)] cf_442 = true := by native_decide
theorem red_442 : tangleCReducible dict74 word_442 ms_442 cf_442.r = true := by native_decide
def entry_442 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 442 dict74 word_442 ms_442 cf_442 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      dict74_valid emb_442 memb_442 red_442 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_454 : DCheck18.Conf :=
  { name := "7562.207", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8, 9], #[0], #[9, 10, 11], #[0, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 6], #[0, 4, 6, 7], #[4, 5, 7], #[5, 6]] }
def word_454 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[9, 8, 7], #[7], #[7, 6], #[6, 5, 4]], mBotMaps := #[#[0], #[2, 1, 0], #[0], #[0]], mIntMaps := #[#[5, 6, 4], #[4, 5, 0], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(6, 5), (4, 5), (4, 0), (3, 0), (2, 0)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (1, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_454 : checkWordEmbed dict74 word_454 cf_454 = true := by native_decide
def ms_454 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_454 : checkMarkedWordEmbed dict74 word_454 ms_454 [] [(0, 3)] cf_454 = true := by native_decide
theorem red_454 : tangleCReducible dict74 word_454 ms_454 cf_454.r = true := by native_decide
def entry_454 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 454 dict74 word_454 ms_454 cf_454 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_454 memb_454 red_454 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_469 : DCheck18.Conf :=
  { name := "11166.140", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 12], #[3, 4, 5], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2], #[4, 5]] }
def word_469 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (0, true), (0, true), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[2, 3, 4, 5, 6], lIntMap := #[2, 1, 6],
             mTopMaps := #[#[5], #[6, 7, 8], #[8, 9, 10], #[8]], mBotMaps := #[#[0, 1, 2], #[0], #[0], #[12, 0]], mIntMaps := #[#[2, 1, 0], #[0, 2, 3], #[0, 3, 4], #[4, 0, 5]],
             rRingMap := #[10, 11, 12], rIntMap := #[4, 5, 7],
             polePairs := #[(2, 1), (2, 0), (3, 0), (4, 0), (4, 5)], owner := #[(1, 2), (0, 1), (0, 0), (2, 2), (3, 2), (4, 2), (0, 2), (5, 2)] } }
theorem emb_469 : checkWordEmbed dict74 word_469 cf_469 = true := by native_decide
def ms_469 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [(0, 2), (2, 2)], [(0, 1)], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_469 : checkMarkedWordEmbed dict74 word_469 ms_469 [(6, 3), (8, 3)] [(0, 3)] cf_469 = true := by native_decide
theorem red_469 : tangleCReducible dict74 word_469 ms_469 cf_469.r = true := by native_decide
def entry_469 : TangleCEntryM :=
  mkLinearCEntryM 469 dict74 word_469 ms_469 cf_469 [(6, 3), (8, 3)] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 0, 14, 15, 16, 17]
    dict74_valid emb_469 memb_469 red_469 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_491 : DCheck18.Conf :=
  { name := "2.217101962", r := 13, m := 9,
    ringAdj := #[#[], #[0, 1], #[1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[0, 11, 12], #[10, 11], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2, 6], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7, 8], #[0, 1, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_491 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, false)], rIdx := 7, rTau := true,
    emb := { lRingMap := #[11, 10, 9, 8, 7, 6], lIntMap := #[5, 7, 8],
             mTopMaps := #[#[6]], mBotMaps := #[#[0, 12, 11]], mIntMaps := #[#[5, 7, 6]],
             rRingMap := #[6, 5, 4, 3, 2, 1, 0], rIntMap := #[6, 5, 0, 4, 1, 2, 3],
             polePairs := #[(5, 7), (5, 6)], owner := #[(2, 2), (2, 4), (2, 5), (2, 6), (2, 3), (0, 0), (1, 2), (0, 1), (0, 2)] } }
theorem emb_491 : checkWordEmbed dict74 word_491 cf_491 = true := by native_decide
theorem red_491 : tangleDReducible dict74 word_491 cf_491.r = true := by native_decide
def entry_491 : TangleDEntry :=
  mkLinearDEntry 491 dict74 word_491 cf_491 dict74_valid emb_491 red_491
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_495 : DCheck18.Conf :=
  { name := "126.594366", r := 14, m := 9,
    ringAdj := #[#[0], #[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[0, 13], #[12, 13], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7, 8], #[0, 5, 7], #[5, 6, 8], #[5, 7]] }
def word_495 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, true), (0, true), (1, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 1, 2, 3, 4], lIntMap := #[2, 0, 1],
             mTopMaps := #[#[4, 5, 6], #[6, 7, 8], #[8, 9, 10], #[8], #[8]], mBotMaps := #[#[0], #[0], #[0], #[13, 0], #[12, 13]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[5, 0, 6], #[5, 6, 7]],
             rRingMap := #[10, 11, 12], rIntMap := #[5, 7, 8],
             polePairs := #[(2, 0), (3, 0), (4, 0), (5, 0), (5, 6), (5, 7)], owner := #[(0, 1), (0, 2), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2)] } }
theorem emb_495 : checkWordEmbed dict74 word_495 cf_495 = true := by native_decide
theorem red_495 : tangleDReducible dict74 word_495 cf_495.r = true := by native_decide
def entry_495 : TangleDEntry :=
  mkLinearDEntry 495 dict74 word_495 cf_495 dict74_valid emb_495 red_495
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_509 : DCheck18.Conf :=
  { name := "15426.363", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3], #[7, 8], #[8, 9, 10], #[10], #[0, 12, 13], #[3, 4, 5], #[10, 11, 12], #[5, 6, 7]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 6], #[0, 1, 3, 6, 8], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 7], #[1, 2, 8], #[4, 5], #[2, 6]] }
def word_509 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(0, true), (0, false), (1, false), (1, true), (0, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[10, 11, 12, 13, 0], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[2, 3], #[3, 4, 5]], mBotMaps := #[#[10], #[8, 9, 10], #[7, 8], #[7], #[7]], mIntMaps := #[#[4, 5, 0], #[0, 4, 3], #[0, 3, 2], #[2, 0, 1], #[2, 1, 6]],
             rRingMap := #[5, 6, 7], rIntMap := #[6, 2, 8],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2), (1, 2), (6, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (5, 2), (0, 2), (6, 2)] } }
theorem emb_509 : checkWordEmbed dict74 word_509 cf_509 = true := by native_decide
def ms_509 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [(0, 2)], []], mEqB := #[[], [(0, 2)], [(1, 1)], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_509 : checkMarkedWordEmbed dict74 word_509 ms_509 [(2, 1), (8, 3)] [(0, 3), (1, 2)] cf_509 = true := by native_decide
theorem red_509 : tangleCReducible dict74 word_509 ms_509 cf_509.r = true := by native_decide
def entry_509 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 509 dict74 word_509 ms_509 cf_509 [(2, 1), (8, 3)] [(0, 3), (1, 2)] [0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18]
      dict74_valid emb_509 memb_509 red_509 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_522 : DCheck18.Conf :=
  { name := "0.262818122", r := 12, m := 9,
    ringAdj := #[#[], #[0], #[0, 1], #[1, 2, 3], #[6, 7, 8], #[8, 9, 10], #[5, 6], #[0, 10, 11], #[3, 4, 5]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6], #[0, 1, 4, 7], #[3, 4, 8], #[1, 5], #[3, 6]] }
def word_522 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(14, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 1, 7],
             mTopMaps := #[#[8, 7, 6], #[6, 5]], mBotMaps := #[#[3, 2, 1, 0], #[1]], mIntMaps := #[#[5, 1, 4, 3, 0, 2], #[3, 4, 6]],
             rRingMap := #[5, 4, 3], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 1), (4, 3), (6, 3)], owner := #[(1, 4), (0, 1), (1, 5), (1, 3), (1, 2), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_522 : checkWordEmbed dict74 word_522 cf_522 = true := by native_decide
theorem red_522 : tangleDReducible dict74 word_522 cf_522.r = true := by native_decide
def entry_522 : TangleDEntry :=
  mkLinearDEntry 522 dict74 word_522 cf_522 dict74_valid emb_522 red_522
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_529 : DCheck18.Conf :=
  { name := "0.262818362", r := 13, m := 9,
    ringAdj := #[#[], #[0], #[0, 1, 2], #[2, 3, 4], #[7, 8, 9], #[9, 10, 11], #[6, 7], #[0, 11, 12], #[4, 5, 6]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2, 5, 7], #[0, 1, 3], #[0, 2, 4, 6, 8], #[0, 3, 5, 6], #[0, 1, 4, 7], #[3, 4, 8], #[1, 5], #[3, 6]] }
def word_529 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(23, false), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 12, 11, 10, 9], lIntMap := #[5, 1, 7],
             mTopMaps := #[#[9, 8, 7], #[7, 6]], mBotMaps := #[#[4, 3, 2, 1, 0], #[2]], mIntMaps := #[#[5, 1, 4, 3, 0, 2], #[3, 4, 6]],
             rRingMap := #[6, 5, 4], rIntMap := #[6, 3, 8],
             polePairs := #[(5, 1), (4, 3), (6, 3)], owner := #[(1, 4), (0, 1), (1, 5), (1, 3), (1, 2), (0, 0), (2, 2), (0, 2), (3, 2)] } }
theorem emb_529 : checkWordEmbed dict74 word_529 cf_529 = true := by native_decide
theorem red_529 : tangleDReducible dict74 word_529 cf_529.r = true := by native_decide
def entry_529 : TangleDEntry :=
  mkLinearDEntry 529 dict74 word_529 cf_529 dict74_valid emb_529 red_529
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def cf_546 : DCheck18.Conf :=
  { name := "7457.142", r := 14, m := 10,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4], #[8, 9], #[9, 10], #[0, 13], #[4, 5, 6], #[12, 13], #[6, 7, 8], #[10, 11, 12]],
    intAdj := #[#[1, 2, 3, 4, 5], #[0, 2], #[0, 1, 3, 6], #[0, 2, 4, 6, 8], #[0, 3, 5, 7, 9], #[0, 4, 7], #[2, 3, 8], #[4, 5, 9], #[3, 6], #[4, 7]] }
def word_546 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, true), (1, false), (1, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[9, 8, 7, 6, 5, 4], lIntMap := #[6, 3, 8],
             mTopMaps := #[#[4], #[4, 3, 2, 1, 0], #[0], #[0, 13], #[13, 12]], mBotMaps := #[#[8], #[8], #[10, 9], #[9], #[9]], mIntMaps := #[#[3, 6, 2], #[3, 2, 0, 1], #[0, 3, 4], #[4, 0, 5], #[4, 5, 7]],
             rRingMap := #[12, 11, 10], rIntMap := #[7, 4, 9],
             polePairs := #[(6, 3), (2, 3), (0, 3), (0, 4), (5, 4), (7, 4)], owner := #[(2, 2), (2, 3), (1, 2), (0, 1), (3, 2), (4, 2), (0, 0), (5, 2), (0, 2), (6, 2)] } }
theorem emb_546 : checkWordEmbed dict74 word_546 cf_546 = true := by native_decide
def ms_546 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], [], []], mEqB := #[[], [], [], [], []], mEqI := #[[], [(2, 3)], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_546 : checkMarkedWordEmbed dict74 word_546 ms_546 [] [(0, 1)] cf_546 = true := by native_decide
theorem red_546 : tangleCReducible dict74 word_546 ms_546 cf_546.r = true := by native_decide
def entry_546 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 546 dict74 word_546 ms_546 cf_546 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
      dict74_valid emb_546 memb_546 red_546 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_578 : DCheck18.Conf :=
  { name := "439562.128", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[8, 9], #[0, 11], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_578 : GluingWordSpec :=
  { lIdx := 2, lTau := false, mids := #[(0, false), (1, true), (0, true), (1, true)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[0, 11, 10, 9, 8], lIntMap := #[5, 6, 7],
             mTopMaps := #[#[8], #[8, 7], #[7, 6, 5], #[5, 4]], mBotMaps := #[#[2, 1, 0], #[0], #[0], #[0]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[4, 3, 2], rIntMap := #[2, 0, 1],
             polePairs := #[(5, 6), (5, 0), (4, 0), (3, 0), (2, 0)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 0), (0, 1), (0, 2)] } }
theorem emb_578 : checkWordEmbed dict74 word_578 cf_578 = true := by native_decide
def ms_578 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [(0, 2)], [(0, 1)], []],
    rEqR := [], rEqI := [] }
theorem memb_578 : checkMarkedWordEmbed dict74 word_578 ms_578 [] [(0, 4)] cf_578 = true := by native_decide
theorem red_578 : tangleCReducible dict74 word_578 ms_578 cf_578.r = true := by native_decide
def entry_578 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 578 dict74 word_578 ms_578 cf_578 [] [(0, 4)] [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_578 memb_578 red_578 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_584 : DCheck18.Conf :=
  { name := "453722.368", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7, 8], #[8, 9], #[0, 11, 12], #[9, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6, 7], #[0, 5, 7], #[5, 6]] }
def word_584 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(0, true), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[8, 9, 10, 11, 12, 0], lIntMap := #[6, 5, 7],
             mTopMaps := #[#[0, 1, 2], #[0], #[0], #[0]], mBotMaps := #[#[8], #[7, 8], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[5, 6, 0], #[0, 5, 4], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(6, 5), (0, 5), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (0, 2)] } }
theorem emb_584 : checkWordEmbed dict74 word_584 cf_584 = true := by native_decide
def ms_584 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_584 : checkMarkedWordEmbed dict74 word_584 ms_584 [] [(0, 3)] cf_584 = true := by native_decide
theorem red_584 : tangleCReducible dict74 word_584 ms_584 cf_584.r = true := by native_decide
def entry_584 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 584 dict74 word_584 ms_584 cf_584 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_584 memb_584 red_584 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_603 : DCheck18.Conf :=
  { name := "453723.136", r := 13, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5, 6], #[6, 7], #[7], #[9, 10, 11], #[0, 11, 12], #[7, 8, 9]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7], #[0, 4, 6, 7], #[0, 5], #[4, 5]] }
def word_603 : GluingWordSpec :=
  { lIdx := 1, lTau := false, mids := #[(3, true), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11], lIntMap := #[5, 4, 7],
             mTopMaps := #[#[11, 12, 0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[6, 7], #[4, 5, 6]], mIntMaps := #[#[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(1, 2), (4, 2), (3, 2), (2, 2), (0, 1), (0, 0), (1, 3), (0, 2)] } }
theorem emb_603 : checkWordEmbed dict74 word_603 cf_603 = true := by native_decide
def ms_603 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], []], mEqB := #[[], [], []], mEqI := #[[], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_603 : checkMarkedWordEmbed dict74 word_603 ms_603 [] [(0, 3)] cf_603 = true := by native_decide
theorem red_603 : tangleCReducible dict74 word_603 ms_603 cf_603.r = true := by native_decide
def entry_603 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 603 dict74 word_603 ms_603 cf_603 [] [(0, 3)] [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
      dict74_valid emb_603 memb_603 red_603 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_614 : DCheck18.Conf :=
  { name := "439589.122", r := 14, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6, 7], #[7, 8], #[12], #[0, 12, 13], #[10, 11, 12], #[8, 9, 10]],
    intAdj := #[#[1, 2, 3, 4, 5, 6], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 7, 8], #[0, 4, 6, 7], #[0, 5], #[4, 5, 8], #[4, 7]] }
def word_614 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(2, true), (3, true), (0, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[7, 8, 9, 10, 11, 12], lIntMap := #[7, 4, 8],
             mTopMaps := #[#[12], #[12, 13, 0, 1, 2], #[0], #[0]], mBotMaps := #[#[7], #[7], #[5, 6, 7], #[4, 5]], mIntMaps := #[#[4, 7, 5], #[4, 5, 0, 6], #[0, 4, 3], #[0, 3, 2]],
             rRingMap := #[2, 3, 4], rIntMap := #[0, 2, 1],
             polePairs := #[(7, 4), (5, 4), (0, 4), (0, 3), (0, 2)], owner := #[(2, 2), (5, 2), (4, 2), (3, 2), (0, 1), (1, 2), (2, 3), (0, 0), (0, 2)] } }
theorem emb_614 : checkWordEmbed dict74 word_614 cf_614 = true := by native_decide
def ms_614 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [(0, 2), (2, 2)], [(1, 1)]], mEqI := #[[(0, 2)], [(0, 1)], [(0, 2)], [(0, 1)]],
    rEqR := [], rEqI := [] }
theorem memb_614 : checkMarkedWordEmbed dict74 word_614 ms_614 [(5, 3), (7, 3)] [(0, 3), (4, 5)] cf_614 = true := by native_decide
theorem red_614 : tangleCReducible dict74 word_614 ms_614 cf_614.r = true := by native_decide
def entry_614 : TangleCEntryM :=
  mkLinearCEntryM 614 dict74 word_614 ms_614 cf_614 [(5, 3), (7, 3)] [(0, 3), (4, 5)] [0, 1, 2, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 0, 13, 14, 15, 16, 17, 18]
    dict74_valid emb_614 memb_614 red_614 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

def cf_622 : DCheck18.Conf :=
  { name := "26359322.126", r := 12, m := 8,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6, 7], #[7, 8], #[8, 9, 10], #[0, 10, 11]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5], #[0, 4, 6], #[0, 5, 7], #[0, 6]] }
def word_622 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (1, false), (1, false), (0, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[7, 6], #[8, 7], #[10, 9, 8]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5], #[0, 5, 6]],
             rRingMap := #[0, 11, 10], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)] } }
theorem emb_622 : checkWordEmbed dict74 word_622 cf_622 = true := by native_decide
def ms_622 : MarkedSlotArgs :=
  { lEqR := [], lEqI := [(0, 2)],
    mEqT := #[[], [], [], []], mEqB := #[[], [], [], []], mEqI := #[[], [], [], []],
    rEqR := [], rEqI := [] }
theorem memb_622 : checkMarkedWordEmbed dict74 word_622 ms_622 [] [(0, 1)] cf_622 = true := by native_decide
theorem red_622 : tangleCReducible dict74 word_622 ms_622 cf_622.r = true := by native_decide
def entry_622 : TangleCEntryF :=
  { toTangleCEntry := mkLinearCEntry 622 dict74 word_622 ms_622 cf_622 [] [(0, 1)] [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      dict74_valid emb_622 memb_622 red_622 (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide),
    hfold := by native_decide }

def cf_631 : DCheck18.Conf :=
  { name := "26359396.122", r := 13, m := 9,
    ringAdj := #[#[0, 1, 2], #[2, 3, 4], #[4, 5], #[5, 6], #[6], #[8, 9, 10], #[10, 11], #[0, 11, 12], #[6, 7, 8]],
    intAdj := #[#[1, 2, 3, 4, 5, 6, 7], #[0, 2], #[0, 1, 3], #[0, 2, 4], #[0, 3, 5, 8], #[0, 4, 6, 8], #[0, 5, 7], #[0, 6], #[4, 5]] }
def word_631 : GluingWordSpec :=
  { lIdx := 0, lTau := false, mids := #[(1, false), (2, false), (3, false), (1, false)], rIdx := 0, rTau := false,
    emb := { lRingMap := #[5, 4, 3, 2, 1, 0], lIntMap := #[0, 2, 1],
             mTopMaps := #[#[0], #[0], #[0], #[0]], mBotMaps := #[#[6, 5], #[6], #[10, 9, 8, 7, 6], #[11, 10]], mIntMaps := #[#[0, 2, 3], #[0, 3, 4], #[0, 4, 5, 8], #[0, 5, 6]],
             rRingMap := #[0, 12, 11], rIntMap := #[0, 6, 7],
             polePairs := #[(0, 2), (0, 3), (0, 4), (0, 5), (0, 6)], owner := #[(0, 0), (0, 2), (0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (3, 3)] } }
theorem emb_631 : checkWordEmbed dict74 word_631 cf_631 = true := by native_decide
theorem red_631 : tangleDReducible dict74 word_631 cf_631.r = true := by native_decide
def entry_631 : TangleDEntry :=
  mkLinearDEntry 631 dict74 word_631 cf_631 dict74_valid emb_631 red_631
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)

def batch02_D_586 : List TangleDEntry := [entry_96, entry_149, entry_167, entry_175, entry_201, entry_323, entry_382, entry_421, entry_423, entry_491, entry_495, entry_522, entry_529, entry_631]
def batch02_C_586 : List TangleCEntry := []
def batch02_CF_586 : List TangleCEntryF := [entry_35, entry_42, entry_57, entry_74, entry_101, entry_118, entry_137, entry_186, entry_199, entry_229, entry_251, entry_257, entry_264, entry_277, entry_292, entry_307, entry_321, entry_326, entry_339, entry_358, entry_376, entry_409, entry_435, entry_442, entry_454, entry_509, entry_546, entry_578, entry_584, entry_603, entry_622]
def batch02_CM_586 : List TangleCEntryM := [entry_10, entry_206, entry_469, entry_614]

def batch02_D_585 : List TangleDEntry := [entry_96, entry_149, entry_167, entry_175, entry_201, entry_323, entry_382, entry_421, entry_423, entry_491, entry_495, entry_522, entry_529, entry_631]
def batch02_C_585 : List TangleCEntry := []
def batch02_CF_585 : List TangleCEntryF := [entry_35, entry_42, entry_57, entry_74, entry_101, entry_118, entry_137, entry_186, entry_199, entry_229, entry_251, entry_257, entry_264, entry_277, entry_292, entry_307, entry_321, entry_326, entry_339, entry_358, entry_376, entry_409, entry_435, entry_442, entry_454, entry_509, entry_546, entry_578, entry_584, entry_603, entry_622]
def batch02_CM_585 : List TangleCEntryM := [entry_10, entry_206, entry_469, entry_614]

end TangleCerts
