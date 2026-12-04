import ZeroKempeObstruction
import Statements
import EulerHomology
import ClaimGlue
import DCheckMirror

/-!
# G132SphericalMap: Spherical Embedding, Euler Formula, and Internal 6-Connectivity of `G132`

Closes Referee Gap #2 of `FourColor/ZeroKempeObstruction.lean` without modifying any tracked
baseline files:

1. Constructs the explicit orientable cyclic rotation system `R132 : RotationSystem G132` on
   `FourColor.ZeroKempeObstruction.G132` (`V = 132`, `E = 390`, `260` triangular faces).
2. Proves `G132_connected : G132.Connected`, `R132_faceEquiv : R132.Face ≃ Fin 260`,
   `G132_isEulerSphereMap : FourColor.Statements.IsEulerSphereMap G132`, `R132_fills : R132.Fills`,
   and packages `G132Map : SimpleGraph.SphericalMap 132` with `G132Map.graph = G132` and
   `G132Map_triangulated : G132Map.Triangulated`.
3. Proves the exact local `I6C` structure of `G132`:
   - `G132_noSep : NoSep G132Map` (all `260` triangles are facial),
   - `G132_no_chordless_C4` (zero chordless 4-cycles),
   - `G132_chordless_C5_center` (every chordless 5-cycle is the 5-star link of a degree-5 vertex).
4. Proves the general algebraic-homology criterion `noShortSepCycle_of_local_structure` and
   deduces both **`G132Map_internally6 : ClaimGlue.Internally6 G132Map`** and
   **`G132Map_mirror_internally6 : ClaimGlue.Internally6 G132Map.mirror`**.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FourColor.ZeroKempe.G132SphericalMap

open SimpleGraph SimpleGraph.RotationSystem SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue
open FourColor.ZeroKempeObstruction
open scoped BigOperators

/-! ## 1. Cyclic Rotation, Oriented Face, and BFS Tables (Kernel-Verified Below) -/

def g132CyclicNbrs : List (List (Fin 132)) := [
  [12, 17, 40, 37, 39, 33, 30, 35, 28, 25, 27, 22, 19, 21, 15], [13, 15, 21, 18, 23, 57, 54, 59, 52, 49, 51, 45, 42, 47, 16], [43, 45, 51, 48, 53, 70, 67, 69, 63, 60, 65, 76, 73, 75, 46],
  [61, 63, 69, 66, 71, 88, 85, 87, 81, 78, 83, 94, 91, 93, 64], [79, 81, 87, 84, 89, 106, 103, 105, 99, 96, 101, 112, 109, 111, 82], [20, 22, 27, 24, 29, 100, 97, 99, 105, 102, 107, 58, 55, 57, 23],
  [50, 52, 59, 56, 58, 107, 104, 106, 89, 86, 88, 71, 68, 70, 53], [31, 33, 39, 36, 41, 117, 114, 119, 123, 120, 125, 129, 126, 131, 34], [14, 16, 47, 44, 46, 75, 72, 77, 118, 115, 117, 41, 38, 40, 17],
  [62, 64, 93, 90, 95, 124, 121, 123, 119, 116, 118, 77, 74, 76, 65], [80, 82, 111, 108, 113, 130, 127, 129, 125, 122, 124, 95, 92, 94, 83], [26, 28, 35, 32, 34, 131, 128, 130, 113, 110, 112, 101, 98, 100, 29],
  [0, 15, 13, 14, 17], [1, 16, 14, 12, 15], [8, 17, 12, 13, 16],
  [0, 21, 1, 13, 12], [1, 47, 8, 14, 13], [0, 12, 14, 8, 40],
  [1, 21, 19, 20, 23], [0, 22, 20, 18, 21], [5, 23, 18, 19, 22],
  [0, 19, 18, 1, 15], [0, 27, 5, 20, 19], [1, 18, 20, 5, 57],
  [5, 27, 25, 26, 29], [0, 28, 26, 24, 27], [11, 29, 24, 25, 28],
  [0, 25, 24, 5, 22], [0, 35, 11, 26, 25], [5, 24, 26, 11, 100],
  [0, 33, 31, 32, 35], [7, 34, 32, 30, 33], [11, 35, 30, 31, 34],
  [0, 39, 7, 31, 30], [7, 131, 11, 32, 31], [0, 30, 32, 11, 28],
  [7, 39, 37, 38, 41], [0, 40, 38, 36, 39], [8, 41, 36, 37, 40],
  [0, 37, 36, 7, 33], [0, 17, 8, 38, 37], [7, 36, 38, 8, 117],
  [1, 45, 43, 44, 47], [2, 46, 44, 42, 45], [8, 47, 42, 43, 46],
  [1, 51, 2, 43, 42], [2, 75, 8, 44, 43], [1, 42, 44, 8, 16],
  [2, 51, 49, 50, 53], [1, 52, 50, 48, 51], [6, 53, 48, 49, 52],
  [1, 49, 48, 2, 45], [1, 59, 6, 50, 49], [2, 48, 50, 6, 70],
  [1, 57, 55, 56, 59], [5, 58, 56, 54, 57], [6, 59, 54, 55, 58],
  [1, 23, 5, 55, 54], [5, 107, 6, 56, 55], [1, 54, 56, 6, 52],
  [2, 63, 61, 62, 65], [3, 64, 62, 60, 63], [9, 65, 60, 61, 64],
  [2, 69, 3, 61, 60], [3, 93, 9, 62, 61], [2, 60, 62, 9, 76],
  [3, 69, 67, 68, 71], [2, 70, 68, 66, 69], [6, 71, 66, 67, 70],
  [2, 67, 66, 3, 63], [2, 53, 6, 68, 67], [3, 66, 68, 6, 88],
  [8, 75, 73, 74, 77], [2, 76, 74, 72, 75], [9, 77, 72, 73, 76],
  [2, 73, 72, 8, 46], [2, 65, 9, 74, 73], [8, 72, 74, 9, 118],
  [3, 81, 79, 80, 83], [4, 82, 80, 78, 81], [10, 83, 78, 79, 82],
  [3, 87, 4, 79, 78], [4, 111, 10, 80, 79], [3, 78, 80, 10, 94],
  [4, 87, 85, 86, 89], [3, 88, 86, 84, 87], [6, 89, 84, 85, 88],
  [3, 85, 84, 4, 81], [3, 71, 6, 86, 85], [4, 84, 86, 6, 106],
  [9, 93, 91, 92, 95], [3, 94, 92, 90, 93], [10, 95, 90, 91, 94],
  [3, 91, 90, 9, 64], [3, 83, 10, 92, 91], [9, 90, 92, 10, 124],
  [4, 99, 97, 98, 101], [5, 100, 98, 96, 99], [11, 101, 96, 97, 100],
  [4, 105, 5, 97, 96], [5, 29, 11, 98, 97], [4, 96, 98, 11, 112],
  [5, 105, 103, 104, 107], [4, 106, 104, 102, 105], [6, 107, 102, 103, 106],
  [4, 103, 102, 5, 99], [4, 89, 6, 104, 103], [5, 102, 104, 6, 58],
  [10, 111, 109, 110, 113], [4, 112, 110, 108, 111], [11, 113, 108, 109, 112],
  [4, 109, 108, 10, 82], [4, 101, 11, 110, 109], [10, 108, 110, 11, 130],
  [7, 117, 115, 116, 119], [8, 118, 116, 114, 117], [9, 119, 114, 115, 118],
  [7, 41, 8, 115, 114], [8, 77, 9, 116, 115], [7, 114, 116, 9, 123],
  [7, 123, 121, 122, 125], [9, 124, 122, 120, 123], [10, 125, 120, 121, 124],
  [7, 119, 9, 121, 120], [9, 95, 10, 122, 121], [7, 120, 122, 10, 129],
  [7, 129, 127, 128, 131], [10, 130, 128, 126, 129], [11, 131, 126, 127, 130],
  [7, 125, 10, 127, 126], [10, 113, 11, 128, 127], [7, 126, 128, 11, 34]
]

def g132CyclicFaces : List (List (Fin 260)) := [
  [0, 1, 3, 14, 13, 12, 10, 11, 9, 8, 7, 6, 5, 4, 2], [16, 15, 17, 19, 20, 21, 28, 29, 27, 26, 25, 24, 22, 23, 18], [31, 30, 32, 34, 35, 36, 42, 41, 39, 37, 38, 40, 44, 43, 33],
  [46, 45, 47, 49, 50, 51, 57, 56, 54, 52, 53, 55, 59, 58, 48], [61, 60, 62, 64, 65, 66, 72, 71, 69, 67, 68, 70, 74, 73, 63], [76, 75, 77, 79, 80, 81, 86, 85, 87, 88, 89, 84, 83, 82, 78],
  [91, 90, 92, 95, 94, 96, 104, 103, 102, 101, 100, 99, 98, 97, 93], [106, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 108], [121, 120, 122, 128, 127, 129, 130, 131, 132, 134, 133, 126, 125, 124, 123],
  [136, 135, 137, 142, 143, 144, 149, 148, 147, 146, 145, 141, 140, 139, 138], [151, 150, 152, 157, 158, 159, 164, 163, 162, 161, 160, 156, 155, 154, 153], [166, 165, 167, 170, 169, 171, 179, 178, 177, 176, 175, 174, 173, 172, 168],
  [1, 0, 181, 180, 182], [15, 16, 183, 180, 181], [120, 121, 182, 180, 183],
  [0, 2, 17, 15, 181], [16, 18, 122, 120, 183], [3, 1, 182, 121, 123],
  [20, 19, 185, 184, 186], [4, 5, 187, 184, 185], [75, 76, 186, 184, 187],
  [2, 4, 185, 19, 17], [5, 6, 77, 75, 187], [21, 20, 186, 76, 78],
  [80, 79, 189, 188, 190], [7, 8, 191, 188, 189], [165, 166, 190, 188, 191],
  [6, 7, 189, 79, 77], [8, 9, 167, 165, 191], [81, 80, 190, 166, 168],
  [11, 10, 193, 192, 194], [105, 106, 195, 192, 193], [169, 170, 194, 192, 195],
  [10, 12, 107, 105, 193], [106, 108, 171, 169, 195], [9, 11, 194, 170, 167],
  [110, 109, 197, 196, 198], [13, 14, 199, 196, 197], [124, 125, 198, 196, 199],
  [12, 13, 197, 109, 107], [14, 3, 123, 124, 199], [111, 110, 198, 125, 126],
  [23, 22, 201, 200, 202], [30, 31, 203, 200, 201], [127, 128, 202, 200, 203],
  [22, 24, 32, 30, 201], [31, 33, 129, 127, 203], [18, 23, 202, 128, 122],
  [35, 34, 205, 204, 206], [25, 26, 207, 204, 205], [90, 91, 206, 204, 207],
  [24, 25, 205, 34, 32], [26, 27, 92, 90, 207], [36, 35, 206, 91, 93],
  [29, 28, 209, 208, 210], [82, 83, 211, 208, 209], [94, 95, 210, 208, 211],
  [28, 21, 78, 82, 209], [83, 84, 96, 94, 211], [27, 29, 210, 95, 92],
  [38, 37, 213, 212, 214], [45, 46, 215, 212, 213], [135, 136, 214, 212, 215],
  [37, 39, 47, 45, 213], [46, 48, 137, 135, 215], [40, 38, 214, 136, 138],
  [50, 49, 217, 216, 218], [41, 42, 219, 216, 217], [97, 98, 218, 216, 219],
  [39, 41, 217, 49, 47], [42, 36, 93, 97, 219], [51, 50, 218, 98, 99],
  [131, 130, 221, 220, 222], [43, 44, 223, 220, 221], [139, 140, 222, 220, 223],
  [33, 43, 221, 130, 129], [44, 40, 138, 139, 223], [132, 131, 222, 140, 141],
  [53, 52, 225, 224, 226], [60, 61, 227, 224, 225], [150, 151, 226, 224, 227],
  [52, 54, 62, 60, 225], [61, 63, 152, 150, 227], [55, 53, 226, 151, 153],
  [65, 64, 229, 228, 230], [56, 57, 231, 228, 229], [100, 101, 230, 228, 231],
  [54, 56, 229, 64, 62], [57, 51, 99, 100, 231], [66, 65, 230, 101, 102],
  [143, 142, 233, 232, 234], [58, 59, 235, 232, 233], [154, 155, 234, 232, 235],
  [48, 58, 233, 142, 137], [59, 55, 153, 154, 235], [144, 143, 234, 155, 156],
  [68, 67, 237, 236, 238], [85, 86, 239, 236, 237], [172, 173, 238, 236, 239],
  [67, 69, 87, 85, 237], [86, 81, 168, 172, 239], [70, 68, 238, 173, 174],
  [89, 88, 241, 240, 242], [71, 72, 243, 240, 241], [103, 104, 242, 240, 243],
  [69, 71, 241, 88, 87], [72, 66, 102, 103, 243], [84, 89, 242, 104, 96],
  [158, 157, 245, 244, 246], [73, 74, 247, 244, 245], [175, 176, 246, 244, 247],
  [63, 73, 245, 157, 152], [74, 70, 174, 175, 247], [159, 158, 246, 176, 177],
  [113, 112, 249, 248, 250], [133, 134, 251, 248, 249], [145, 146, 250, 248, 251],
  [112, 111, 126, 133, 249], [134, 132, 141, 145, 251], [114, 113, 250, 146, 147],
  [116, 115, 253, 252, 254], [148, 149, 255, 252, 253], [160, 161, 254, 252, 255],
  [115, 114, 147, 148, 253], [149, 144, 156, 160, 255], [117, 116, 254, 161, 162],
  [119, 118, 257, 256, 258], [163, 164, 259, 256, 257], [178, 179, 258, 256, 259],
  [118, 117, 162, 163, 257], [164, 159, 177, 178, 259], [108, 119, 258, 179, 171]
]

def g132FaceReps : List (Fin 132 × Fin 132) := [
  (0, 12), (12, 0), (0, 15), (17, 0), (0, 21), (0, 19), (0, 22), (0, 27),
  (0, 25), (0, 28), (33, 0), (30, 0), (39, 0), (37, 0), (40, 0), (15, 13),
  (1, 13), (21, 15), (1, 16), (21, 1), (18, 1), (23, 1), (1, 42), (1, 47),
  (1, 45), (1, 51), (1, 49), (59, 1), (57, 1), (54, 1), (45, 43), (43, 46),
  (51, 45), (46, 75), (51, 2), (48, 2), (53, 2), (2, 60), (2, 65), (69, 2),
  (2, 76), (67, 2), (70, 2), (2, 75), (2, 73), (63, 61), (61, 64), (69, 63),
  (64, 93), (66, 69), (66, 3), (88, 71), (81, 3), (3, 83), (81, 87), (94, 83),
  (85, 3), (88, 3), (93, 91), (91, 94), (4, 81), (82, 4), (4, 87), (111, 4),
  (4, 84), (4, 89), (106, 89), (96, 99), (96, 4), (99, 105), (112, 101), (105, 103),
  (103, 106), (109, 4), (112, 4), (22, 20), (20, 23), (27, 22), (23, 57), (27, 5),
  (24, 5), (29, 5), (5, 57), (5, 55), (5, 58), (97, 5), (100, 5), (99, 5),
  (5, 102), (5, 107), (6, 52), (6, 50), (59, 52), (53, 70), (56, 6), (56, 59),
  (107, 58), (6, 70), (6, 68), (6, 71), (86, 6), (89, 6), (106, 6), (104, 6),
  (107, 6), (7, 33), (7, 31), (39, 33), (7, 34), (36, 39), (36, 7), (117, 41),
  (117, 7), (114, 7), (119, 7), (123, 7), (120, 7), (7, 129), (7, 126), (7, 131),
  (14, 8), (14, 17), (16, 8), (17, 40), (8, 40), (8, 38), (8, 41), (44, 8),
  (47, 8), (46, 8), (75, 8), (8, 77), (8, 118), (8, 117), (8, 115), (62, 9),
  (65, 9), (64, 9), (76, 9), (74, 9), (77, 9), (77, 118), (9, 90), (9, 95),
  (9, 124), (118, 116), (116, 119), (119, 123), (9, 123), (9, 121), (10, 82), (10, 80),
  (10, 111), (94, 10), (92, 10), (95, 10), (95, 124), (10, 108), (10, 113), (130, 113),
  (122, 10), (125, 10), (125, 129), (129, 127), (127, 130), (28, 26), (26, 29), (35, 28),
  (29, 100), (32, 11), (32, 35), (131, 34), (11, 100), (11, 98), (11, 101), (11, 112),
  (113, 11), (130, 11), (128, 11), (131, 11), (13, 12), (15, 12), (12, 17), (13, 14),
  (19, 18), (19, 21), (18, 23), (22, 19), (25, 24), (25, 27), (24, 29), (28, 25),
  (31, 30), (33, 30), (30, 35), (31, 32), (38, 37), (37, 39), (38, 36), (40, 37),
  (42, 44), (45, 42), (42, 47), (44, 46), (49, 48), (49, 51), (48, 53), (52, 49),
  (55, 54), (57, 54), (54, 59), (55, 56), (60, 62), (63, 60), (60, 65), (62, 64),
  (68, 67), (67, 69), (68, 66), (70, 67), (73, 72), (75, 72), (72, 77), (73, 74),
  (80, 79), (79, 81), (83, 80), (82, 79), (84, 86), (84, 85), (89, 86), (86, 88),
  (90, 92), (93, 90), (90, 95), (92, 94), (98, 97), (97, 99), (98, 96), (100, 97),
  (102, 104), (105, 102), (102, 107), (104, 106), (110, 109), (109, 111), (113, 110), (110, 112),
  (115, 114), (115, 117), (114, 119), (118, 115), (121, 120), (123, 120), (120, 125), (121, 122),
  (126, 128), (129, 126), (126, 131), (128, 130)
]

def g132BfsParent : List (Fin 132) := [
  0, 15, 45, 63, 99, 22, 52, 33, 17, 77, 113, 28, 0, 12, 12, 0,
  13, 0, 19, 0, 19, 0, 0, 1, 25, 0, 25, 0, 0, 5, 0, 30,
  30, 0, 11, 0, 37, 0, 37, 0, 0, 8, 1, 42, 8, 1, 8, 1,
  49, 1, 49, 1, 1, 2, 1, 5, 54, 1, 5, 1, 2, 60, 9, 2,
  9, 2, 67, 2, 6, 2, 2, 6, 8, 72, 72, 8, 2, 8, 79, 4,
  10, 4, 4, 10, 4, 86, 6, 4, 6, 6, 9, 90, 10, 9, 10, 9,
  97, 5, 11, 5, 5, 11, 5, 102, 102, 5, 6, 5, 110, 110, 11, 4,
  11, 11, 7, 8, 115, 8, 8, 7, 7, 120, 120, 7, 9, 7, 7, 128,
  11, 7, 11, 11
]

def g132BfsDepth : List ℕ := [
  0, 2, 4, 6, 4, 2, 4, 2, 2, 4, 4, 2, 1, 2, 2, 1,
  3, 1, 2, 1, 2, 1, 1, 3, 2, 1, 2, 1, 1, 3, 1, 2,
  2, 1, 3, 1, 2, 1, 2, 1, 1, 3, 3, 4, 3, 3, 3, 3,
  4, 3, 4, 3, 3, 5, 3, 3, 4, 3, 3, 3, 5, 6, 5, 5,
  5, 5, 6, 5, 5, 5, 5, 5, 3, 4, 4, 3, 5, 3, 6, 5,
  5, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 6, 5, 5, 5, 5,
  4, 3, 3, 3, 3, 3, 3, 4, 4, 3, 5, 3, 4, 4, 3, 5,
  3, 3, 3, 3, 4, 3, 3, 3, 3, 4, 4, 3, 5, 3, 3, 4,
  3, 3, 3, 3
]


/-! ## 2. Rotation System `R132` and Connectedness `G132_connected` -/

/-- Cyclic successor of `v` around `u` in `g132CyclicNbrs`. -/
def rotNext132 (u v : Fin 132) : Fin 132 :=
  let ns := g132CyclicNbrs.getD u.val []
  let i := ns.idxOf v
  ns.getD ((i + 1) % ns.length) 0

/-- Cyclic predecessor of `v` around `u` in `g132CyclicNbrs`. -/
def rotPrev132 (u v : Fin 132) : Fin 132 :=
  let ns := g132CyclicNbrs.getD u.val []
  let i := ns.idxOf v
  ns.getD ((i + ns.length - 1) % ns.length) 0

/-- Oriented face index (`0..259`) of dart `(u, v)`. -/
def dartFaceId132 (u v : Fin 132) : Fin 260 :=
  let ns := g132CyclicNbrs.getD u.val []
  let fs := g132CyclicFaces.getD u.val []
  fs.getD (ns.idxOf v) 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem g132Rot_checks :
    g132CyclicNbrs.length = 132 ∧
    g132CyclicFaces.length = 132 ∧
    g132FaceReps.length = 260 ∧
    (List.finRange 132).all (fun u =>
      let ns := g132CyclicNbrs.getD u.val []
      let fs := g132CyclicFaces.getD u.val []
      let raw := g132NbrsList.getD u.val []
      ns.Nodup &&
      Nat.beq ns.length raw.length &&
      Nat.beq ns.length fs.length &&
      (0 < ns.length) &&
      ns.all (fun v => g132AdjBool u v) &&
      raw.all (fun v => ns.contains v) &&
      ns.all (fun v =>
        g132AdjBool u (rotNext132 u v) &&
        g132AdjBool u (rotPrev132 u v) &&
        (rotPrev132 u (rotNext132 u v) == v) &&
        (rotNext132 u (rotPrev132 u v) == v))) = true := by
  decide +kernel

private theorem mem_cyclicNbrs_of_adj {u v : Fin 132} (h : G132.Adj u v) :
    v ∈ g132CyclicNbrs.getD u.val [] := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  have hraw : v ∈ g132NbrsList.getD u.val [] := List.contains_iff_mem.mp h
  exact List.contains_iff_mem.mp (hall.1.2 v hraw)

private theorem adj_of_mem_cyclicNbrs {u v : Fin 132} (hv : v ∈ g132CyclicNbrs.getD u.val []) :
    G132.Adj u v := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  exact hall.1.1.2 v hv

theorem rotNext132_adj {u v : Fin 132} (h : G132.Adj u v) : G132.Adj u (rotNext132 u v) := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  exact (hall.2 v (mem_cyclicNbrs_of_adj h)).1.1.1

theorem rotPrev132_adj {u v : Fin 132} (h : G132.Adj u v) : G132.Adj u (rotPrev132 u v) := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true] at hall
  exact (hall.2 v (mem_cyclicNbrs_of_adj h)).1.1.2

theorem rotPrev132_rotNext132 {u v : Fin 132} (h : G132.Adj u v) :
    rotPrev132 u (rotNext132 u v) = v := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall
  exact (hall.2 v (mem_cyclicNbrs_of_adj h)).1.2

theorem rotNext132_rotPrev132 {u v : Fin 132} (h : G132.Adj u v) :
    rotNext132 u (rotPrev132 u v) = v := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall
  exact (hall.2 v (mem_cyclicNbrs_of_adj h)).2

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa using hi)

private theorem rotNext132_getElem (u : Fin 132) {i : ℕ}
    (hi : i < (g132CyclicNbrs.getD u.val []).length) :
    rotNext132 u ((g132CyclicNbrs.getD u.val [])[i]) =
      (g132CyclicNbrs.getD u.val [])[(i + 1) % (g132CyclicNbrs.getD u.val []).length]'(
        Nat.mod_lt _ (by omega)) := by
  have hall := List.all_eq_true.mp g132Rot_checks.2.2.2 u (List.mem_finRange u)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hnodup : (g132CyclicNbrs.getD u.val []).Nodup := hall.1.1.1.1.1.1
  dsimp only [rotNext132]
  rw [hnodup.idxOf_getElem i hi]
  exact list_getD_eq_getElem _ 0 (Nat.mod_lt _ (by omega))

private theorem rotNext132_iterate_getElem (u : Fin 132) (k : ℕ) {i : ℕ}
    (hi : i < (g132CyclicNbrs.getD u.val []).length) :
    ((rotNext132 u)^[k]) ((g132CyclicNbrs.getD u.val [])[i]) =
      (g132CyclicNbrs.getD u.val [])[(i + k) % (g132CyclicNbrs.getD u.val []).length]'(
        Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rotNext132_getElem]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Forward dart rotation on `G132`. -/
def nextDart132 (d : G132.Dart) : G132.Dart :=
  ⟨(d.fst, rotNext132 d.fst d.snd), rotNext132_adj d.adj⟩

/-- Backward dart rotation on `G132`. -/
def prevDart132 (d : G132.Dart) : G132.Dart :=
  ⟨(d.fst, rotPrev132 d.fst d.snd), rotPrev132_adj d.adj⟩

private theorem nextDart132_iterate_toProd (k : ℕ) (d : G132.Dart) :
    ((nextDart132^[k]) d).toProd = (d.fst, ((rotNext132 d.fst)^[k]) d.snd) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((nextDart132^[k]) d).fst, rotNext132 ((nextDart132^[k]) d).fst ((nextDart132^[k]) d).snd) = _
    have hfst : ((nextDart132^[k]) d).fst = d.fst := by simpa using congrArg Prod.fst ih
    have hsnd : ((nextDart132^[k]) d).snd = ((rotNext132 d.fst)^[k]) d.snd := by
      simpa using congrArg Prod.snd ih
    rw [hfst, hsnd, Function.iterate_succ_apply']

/-- The explicit orientable cyclic rotation system `R132` on `G132`. -/
def R132 : RotationSystem G132 where
  next := {
    toFun := nextDart132
    invFun := prevDart132
    left_inv := fun d => by apply Dart.ext; exact Prod.ext rfl (rotPrev132_rotNext132 d.adj)
    right_inv := fun d => by apply Dart.ext; exact Prod.ext rfl (rotNext132_rotPrev132 d.adj) }
  next_fst := fun _ => rfl
  cyclic := by
    intro d e he
    let ns := g132CyclicNbrs.getD d.fst.val []
    have hv : d.snd ∈ ns := mem_cyclicNbrs_of_adj d.adj
    have hw : e.snd ∈ ns := mem_cyclicNbrs_of_adj (by simp [he])
    let i := ns.idxOf d.snd
    let j := ns.idxOf e.snd
    have hi : i < ns.length := List.idxOf_lt_length_of_mem hv
    have hj : j < ns.length := List.idxOf_lt_length_of_mem hw
    let k := (j + ns.length - i) % ns.length
    refine ⟨k, ?_⟩
    apply Dart.ext
    change ((nextDart132^[k]) d).toProd = e.toProd
    rw [nextDart132_iterate_toProd]
    refine Prod.ext he ?_
    have hdi : ns[i]'hi = d.snd := List.getElem_idxOf hi
    have hej : ns[j]'hj = e.snd := List.getElem_idxOf hj
    rw [← hdi, rotNext132_iterate_getElem d.fst k hi]
    have hmod : (i + k) % ns.length = j := by
      dsimp only [k]
      rw [Nat.add_mod_mod]
      have h1 : i + (j + ns.length - i) = j + ns.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp only [ns] at hmod hej ⊢
    convert hej using 2

set_option maxRecDepth 20000 in
theorem g132_bfs_checks :
    g132BfsParent.length = 132 ∧
    g132BfsDepth.length = 132 ∧
    g132BfsDepth.getD 0 99 = 0 ∧
    (List.finRange 132).all (fun v =>
      (v == 0) ||
      (let p := g132BfsParent.getD v.val 0
       g132AdjBool v p && decide (g132BfsDepth.getD p.val 99 < g132BfsDepth.getD v.val 0))) = true := by
  decide +kernel

private theorem g132_reachable_zero_aux :
    ∀ n : ℕ, ∀ v : Fin 132, g132BfsDepth.getD v.val 0 ≤ n → G132.Reachable v 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    by_cases h0 : v = 0
    · subst h0; exact SimpleGraph.Reachable.refl 0
    · have hall := List.all_eq_true.mp g132_bfs_checks.2.2.2 v (List.mem_finRange v)
      have hne : (v == 0) = false := beq_false_of_ne h0
      rw [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
      omega
  | succ k ih =>
    intro v hv
    by_cases h0 : v = 0
    · subst h0; exact SimpleGraph.Reachable.refl 0
    · have hall := List.all_eq_true.mp g132_bfs_checks.2.2.2 v (List.mem_finRange v)
      have hne : (v == 0) = false := beq_false_of_ne h0
      rw [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
      let p := g132BfsParent.getD v.val 0
      have hp_lt : g132BfsDepth.getD p.val 99 < g132BfsDepth.getD v.val 0 := hall.2
      have hp_eq : g132BfsDepth.getD p.val 99 = g132BfsDepth.getD p.val 0 := by
        rw [list_getD_eq_getElem _ 99 (by rw [g132_bfs_checks.2.1]; exact p.isLt),
            list_getD_eq_getElem _ 0 (by rw [g132_bfs_checks.2.1]; exact p.isLt)]
      have hvp : G132.Adj v p := hall.1
      exact (SimpleGraph.Adj.reachable hvp).trans (ih p (by omega))

/-- `G132` is connected. -/
theorem G132_connected : G132.Connected where
  preconnected u v :=
    (g132_reachable_zero_aux (g132BfsDepth.getD u.val 0) u le_rfl).trans
      (g132_reachable_zero_aux (g132BfsDepth.getD v.val 0) v le_rfl).symm
  nonempty := ⟨0⟩

/-! ## 3. Exact 260 Triangular Faces, `IsEulerSphereMap G132`, `R132.Fills`, and `G132Map` -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem g132_face_checks :
    (List.finRange 132).all (fun u =>
      (g132CyclicNbrs.getD u.val []).all fun v =>
        let u1 := v
        let v1 := rotNext132 v u
        let u2 := v1
        let v2 := rotNext132 v1 u1
        let u3 := v2
        let v3 := rotNext132 v2 u2
        let fid := dartFaceId132 u v
        let rep := g132FaceReps.getD fid.val (0, 0)
        (u3 == u) && (v3 == v) &&
        !((u1 == u) && (v1 == v)) &&
        !((u2 == u) && (v2 == v)) &&
        (dartFaceId132 u1 v1 == fid) &&
        (((u == rep.1) && (v == rep.2)) ||
         ((u1 == rep.1) && (v1 == rep.2)) ||
         ((u2 == rep.1) && (v2 == rep.2)))) = true ∧
    (List.finRange 260).all (fun f =>
      let rep := g132FaceReps.getD f.val (0, 0)
      g132AdjBool rep.1 rep.2 && (dartFaceId132 rep.1 rep.2 == f)) = true := by
  decide +kernel

private theorem r132_faceNext_toProd (d : G132.Dart) :
    (R132.faceNext d).toProd = (d.snd, rotNext132 d.snd d.fst) := by
  change (R132.next d.symm).toProd = (d.snd, rotNext132 d.snd d.fst)
  rfl

private theorem r132_face_step_props (d : G132.Dart) :
    R132.faceNext (R132.faceNext (R132.faceNext d)) = d ∧
    R132.faceNext d ≠ d ∧
    R132.faceNext (R132.faceNext d) ≠ d ∧
    dartFaceId132 (R132.faceNext d).fst (R132.faceNext d).snd = dartFaceId132 d.fst d.snd ∧
    (d.toProd = g132FaceReps.getD (dartFaceId132 d.fst d.snd).val (0, 0) ∨
     (R132.faceNext d).toProd = g132FaceReps.getD (dartFaceId132 d.fst d.snd).val (0, 0) ∨
     (R132.faceNext (R132.faceNext d)).toProd = g132FaceReps.getD (dartFaceId132 d.fst d.snd).val (0, 0)) := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp g132_face_checks.1 d.fst
    (List.mem_finRange d.fst)) d.snd (mem_cyclicNbrs_of_adj d.adj)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hall
  obtain ⟨⟨⟨⟨⟨h31, h32⟩, hne1⟩, hne2⟩, hfid⟩, hrep⟩ := hall
  have h1p : (R132.faceNext d).toProd = (d.snd, rotNext132 d.snd d.fst) := r132_faceNext_toProd d
  have h2p : (R132.faceNext (R132.faceNext d)).toProd =
      (rotNext132 d.snd d.fst, rotNext132 (rotNext132 d.snd d.fst) d.snd) := by
    rw [r132_faceNext_toProd, show (R132.faceNext d).fst = d.snd from congrArg Prod.fst h1p,
      show (R132.faceNext d).snd = rotNext132 d.snd d.fst from congrArg Prod.snd h1p]
  have h3p : (R132.faceNext (R132.faceNext (R132.faceNext d))).toProd =
      (rotNext132 (rotNext132 d.snd d.fst) d.snd,
       rotNext132 (rotNext132 (rotNext132 d.snd d.fst) d.snd) (rotNext132 d.snd d.fst)) := by
    rw [r132_faceNext_toProd,
      show (R132.faceNext (R132.faceNext d)).fst = rotNext132 d.snd d.fst from congrArg Prod.fst h2p,
      show (R132.faceNext (R132.faceNext d)).snd = rotNext132 (rotNext132 d.snd d.fst) d.snd from congrArg Prod.snd h2p]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Dart.ext; rw [h3p]; exact Prod.ext h31 h32
  · intro heq
    have hp : (R132.faceNext d).toProd = d.toProd := congrArg SimpleGraph.Dart.toProd heq
    rw [h1p] at hp
    have h1 : d.snd = d.fst := congrArg Prod.fst hp
    have h2 : rotNext132 d.snd d.fst = d.snd := congrArg Prod.snd hp
    have : ((d.snd == d.fst) && (rotNext132 d.snd d.fst == d.snd)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact ⟨h1, h2⟩
    exact Bool.false_ne_true (hne1.symm.trans this)
  · intro heq
    have hp : (R132.faceNext (R132.faceNext d)).toProd = d.toProd := congrArg SimpleGraph.Dart.toProd heq
    rw [h2p] at hp
    have h1 : rotNext132 d.snd d.fst = d.fst := congrArg Prod.fst hp
    have h2 : rotNext132 (rotNext132 d.snd d.fst) d.snd = d.snd := congrArg Prod.snd hp
    have : ((rotNext132 d.snd d.fst == d.fst) &&
        (rotNext132 (rotNext132 d.snd d.fst) d.snd == d.snd)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact ⟨h1, h2⟩
    exact Bool.false_ne_true (hne2.symm.trans this)
  · rw [show (R132.faceNext d).fst = d.snd from congrArg Prod.fst h1p,
        show (R132.faceNext d).snd = rotNext132 d.snd d.fst from congrArg Prod.snd h1p]
    exact hfid
  · rcases hrep with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
    · left; exact Prod.ext a b
    · right; left; rw [h1p]; exact Prod.ext a b
    · right; right; rw [h2p]; exact Prod.ext a b

private theorem dartFaceId132_eq_of_faceRelation {d e : G132.Dart} (h : R132.FaceRelation d e) :
    dartFaceId132 d.fst d.snd = dartFaceId132 e.fst e.snd := by
  induction h with
  | refl _ => rfl
  | step a => exact (r132_face_step_props a).2.2.2.1.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def faceRepDart132 (f : Fin 260) : G132.Dart :=
  let rep := g132FaceReps.getD f.val (0, 0)
  ⟨rep, by
    have h := List.all_eq_true.mp g132_face_checks.2 f (List.mem_finRange f)
    simp only [Bool.and_eq_true] at h
    exact h.1⟩

private theorem dartFaceId132_faceRepDart132 (f : Fin 260) :
    dartFaceId132 (faceRepDart132 f).fst (faceRepDart132 f).snd = f := by
  have h := List.all_eq_true.mp g132_face_checks.2 f (List.mem_finRange f)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem r132_faceOf_eq_rep (d : G132.Dart) :
    R132.faceOf (faceRepDart132 (dartFaceId132 d.fst d.snd)) = R132.faceOf d := by
  have hrep := (r132_face_step_props d).2.2.2.2
  rcases hrep with h0 | h1 | h2
  · have hd : faceRepDart132 (dartFaceId132 d.fst d.snd) = d := by apply Dart.ext; exact h0.symm
    rw [hd]
  · have hd : faceRepDart132 (dartFaceId132 d.fst d.snd) = R132.faceNext d := by apply Dart.ext; exact h1.symm
    rw [hd]
    exact ((R132.face_of_eq_iff _ _).2 (.step d)).symm
  · have hd : faceRepDart132 (dartFaceId132 d.fst d.snd) = R132.faceNext (R132.faceNext d) := by
      apply Dart.ext; exact h2.symm
    rw [hd]
    exact ((R132.face_of_eq_iff _ _).2 ((RotationSystem.FaceRelation.step d).trans (.step _))).symm

private theorem g132_nonempty_dart : Nonempty G132.Dart :=
  ⟨faceRepDart132 0⟩

/-- Explicit bijection between the cellular faces of `R132` and `Fin 260`. -/
def R132_faceEquiv : R132.Face ≃ Fin 260 where
  toFun
    | .inl q => Quotient.liftOn q (fun d => dartFaceId132 d.fst d.snd)
        (fun _ _ h => dartFaceId132_eq_of_faceRelation h)
    | .inr ⟨_, hEmpty⟩ => False.elim (hEmpty.false (faceRepDart132 0))
  invFun f := R132.faceOf (faceRepDart132 f)
  left_inv x := by
    rcases x with q | ⟨_, hEmpty⟩
    · refine Quotient.inductionOn q fun d => ?_
      exact r132_faceOf_eq_rep d
    · exact False.elim (hEmpty.false (faceRepDart132 0))
  right_inv f := dartFaceId132_faceRepDart132 f

theorem R132_card_face : Nat.card R132.Face = 260 := by
  rw [Nat.card_congr R132_faceEquiv, Nat.card_fin]

private theorem faceRelation_iff_eqvGen132 (d e : G132.Dart) :
    R132.FaceRelation d e ↔ Relation.EqvGen (fun a b : G132.Dart => b = R132.next a.symm) d e := by
  constructor
  · intro h
    induction h with
    | refl a => exact .refl a
    | step a => exact .rel a (R132.faceNext a) rfl
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel a b hab => rw [hab]; exact .step a
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

private def faceStmtEquiv132 :
    R132.Face ≃
      (Quotient (Relation.EqvGen.setoid fun a b : G132.Dart => b = R132.next a.symm) ⊕
        { _u : Unit // IsEmpty G132.Dart }) :=
  Equiv.sumCongr
    (Quotient.congr (Equiv.refl G132.Dart) faceRelation_iff_eqvGen132)
    (Equiv.refl _)

theorem G132_natCard_edgeSet : Nat.card G132.edgeSet = 390 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact G132_edge_count

/-- **`G132` is a genuine Euler spherical map** (`V = 132`, `F = 260`, `E = 390`, `132 + 260 = 390 + 2`). -/
theorem G132_isEulerSphereMap : FourColor.Statements.IsEulerSphereMap G132 := by
  refine ⟨G132_connected, R132.next, R132.next_fst, R132.cyclic, ?_⟩
  rw [Nat.card_fin, ← Nat.card_congr faceStmtEquiv132, R132_card_face, G132_natCard_edgeSet]

/-- **`R132` fills (`H₁(Σ; 𝔽₂) = 0`)**, deduced from Euler's formula via `FourColor.Main.fills_of_euler_fin`. -/
theorem R132_fills : R132.Fills :=
  FourColor.Main.fills_of_euler_fin R132 G132_connected (by
    rw [R132_card_face, G132_natCard_edgeSet])

/-- **`G132Map : SimpleGraph.SphericalMap 132`**: `G132` packaged as a verified spherical map. -/
def G132Map : SimpleGraph.SphericalMap 132 where
  graph := G132
  rotation := R132
  fills := R132_fills

@[simp] theorem G132Map_graph : G132Map.graph = G132 := rfl

private theorem triangulated_of_faceNext_cube {n : ℕ} (M : SphericalMap n)
    (h3 : ∀ d : M.Dart, M.rotation.faceNext (M.rotation.faceNext (M.rotation.faceNext d)) = d)
    (h1 : ∀ d : M.Dart, M.rotation.faceNext d ≠ d)
    (h2 : ∀ d : M.Dart, M.rotation.faceNext (M.rotation.faceNext d) ≠ d) :
    M.Triangulated := by
  classical
  intro d
  unfold RotationSystem.faceLength
  let d1 : M.Dart := M.rotation.faceNext d
  let d2 : M.Dart := M.rotation.faceNext (M.rotation.faceNext d)
  have hne1 : d1 ≠ d := h1 d
  have hne2 : d2 ≠ d := h2 d
  have hne12 : d2 ≠ d1 := fun h => hne1 (M.rotation.faceNext.injective h)
  have hiff : ∀ e : M.Dart, M.rotation.faceOf e = M.rotation.faceOf d ↔ e = d ∨ e = d1 ∨ e = d2 := by
    intro e
    constructor
    · intro h
      have hrel := (M.rotation.face_of_eq_iff e d).1 h
      have hstep : ∀ x : M.Dart,
          (x = d ∨ x = d1 ∨ x = d2) ↔
          (M.rotation.faceNext x = d ∨ M.rotation.faceNext x = d1 ∨ M.rotation.faceNext x = d2) := by
        intro x
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (h3 d)
        · rintro (h | h | h)
          · right; right; exact M.rotation.faceNext.injective (h.trans (h3 d).symm)
          · left; exact M.rotation.faceNext.injective h
          · right; left; exact M.rotation.faceNext.injective h
      have hinv : ∀ a b : M.Dart, M.rotation.FaceRelation a b →
          ((a = d ∨ a = d1 ∨ a = d2) ↔ (b = d ∨ b = d1 ∨ b = d2)) := by
        intro a b hab
        induction hab with
        | refl _ => exact Iff.rfl
        | step x => exact hstep x
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact (hinv e d hrel).2 (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact ((M.rotation.face_of_eq_iff _ _).2 (.step d)).symm
      · exact ((M.rotation.face_of_eq_iff _ _).2 ((RotationSystem.FaceRelation.step d).trans (.step _))).symm
  let eqv : {e : M.Dart // M.rotation.faceOf e = M.rotation.faceOf d} ≃ Fin 3 :=
    { toFun := fun e => if e.1 = d then 0 else if e.1 = d1 then 1 else 2
      invFun := fun i => match i with
        | 0 => ⟨d, rfl⟩
        | 1 => ⟨d1, (hiff d1).2 (Or.inr (Or.inl rfl))⟩
        | 2 => ⟨d2, (hiff d2).2 (Or.inr (Or.inr rfl))⟩
      left_inv := fun ⟨e, he⟩ => by
        rcases (hiff e).1 he with rfl | rfl | rfl
        · dsimp only; rw [ite_eq_left rfl]
        · dsimp only; rw [ite_eq_right hne1, ite_eq_left rfl]
        · dsimp only; rw [ite_eq_right hne2, ite_eq_right hne12]
      right_inv := fun i => by
        fin_cases i
        · dsimp only; rw [ite_eq_left rfl]; rfl
        · dsimp only; rw [ite_eq_right hne1, ite_eq_left rfl]; rfl
        · dsimp only; rw [ite_eq_right hne2, ite_eq_right hne12]; rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_fin]

/-- Every face of `G132Map` is a triangle (`faceLength = 3`). -/
theorem G132Map_triangulated : G132Map.Triangulated :=
  triangulated_of_faceNext_cube G132Map
    (fun d => (r132_face_step_props d).1)
    (fun d => (r132_face_step_props d).2.1)
    (fun d => (r132_face_step_props d).2.2.1)

/-! ## 4. Local `I6C` Graph Properties of `G132` (`NoSep`, No Chordless `C₄`, Centered Chordless `C₅`) -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem g132_noSep_check :
    (List.finRange 132).all (fun u =>
      let ns := g132CyclicNbrs.getD u.val []
      ns.all fun v =>
        ns.all fun w =>
          !g132AdjBool v w || (rotNext132 u v == w) || (rotNext132 u w == v)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem g132_hubs_indep_check :
    (List.finRange 12).all (fun u =>
      (List.finRange 12).all fun v =>
        !g132AdjBool ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem g132_no_chordless_C4_check :
    (List.finRange 132).all (fun a =>
      let na := g132NbrsList.getD a.val []
      na.all fun b =>
        na.all fun d =>
          !(decide (b < d) && !g132AdjBool b d) ||
          (g132NbrsList.getD b.val []).all fun c =>
            !(decide (c ≠ a) && !g132AdjBool a c && g132AdjBool c d)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem g132_chordless_C5_center_check :
    (List.finRange 132).all (fun a =>
      !(decide (12 ≤ a.val)) ||
      let na := g132NbrsList.getD a.val []
      na.all fun b =>
        !(decide (12 ≤ b.val)) ||
        na.all fun e =>
          !(decide (e ≠ b) && !g132AdjBool b e) ||
          (g132NbrsList.getD b.val []).all fun c =>
            !(decide (c ≠ a) && decide (c ≠ e) && !g132AdjBool a c && !g132AdjBool e c) ||
            (g132NbrsList.getD c.val []).all fun d =>
              !(decide (d ≠ a) && decide (d ≠ b) && decide (d ≠ e) &&
                g132AdjBool d e && !g132AdjBool a d && !g132AdjBool b d) ||
              na.any fun v =>
                g132AdjBool v b && g132AdjBool v c && g132AdjBool v d && g132AdjBool v e) = true := by
  decide +kernel

/-- Every triangle in `G132Map` bounds a face (`NoSep G132Map`). -/
theorem G132Map_noSep : NoSep G132Map := by
  intro x y z hxy hyz hzx
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g132_noSep_check x
    (List.mem_finRange x)) y (mem_cyclicNbrs_of_adj hxy)) z (mem_cyclicNbrs_of_adj hzx.symm)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hyz' : g132AdjBool y z = true := hyz
  rcases h with (hbad | h1) | h2
  · rw [hyz'] at hbad; cases hbad
  · exact Or.inr ⟨hxy, show rotNext132 x y = z from h1⟩
  · have hnx : Nx G132Map x z y := ⟨hzx.symm, show rotNext132 x z = y from h2⟩
    exact Or.inl (nx_tri G132Map_triangulated hnx).1

/-- `G132Map.mirror` also has no separating triangle (`NoSep G132Map.mirror`). -/
theorem G132Map_mirror_noSep : NoSep G132Map.mirror := by
  intro x y z hxy hyz hzx
  rcases G132Map_noSep x y z hxy hyz hzx with h1 | h2
  · have htri := nx_tri G132Map_triangulated h1
    exact Or.inr (nx_mirror.2 htri.2)
  · have htri := nx_tri G132Map_triangulated h2
    exact Or.inl (nx_mirror.2 htri.2)

/-- The 12 degree-15 hubs `{0..11}` form an independent set in `G132`. -/
theorem G132_hubs_indep {u v : Fin 132} (hu : u.val < 12) (hv : v.val < 12) : ¬ G132.Adj u v := by
  intro hadj
  have h := List.all_eq_true.mp (List.all_eq_true.mp g132_hubs_indep_check
    ⟨u.val, hu⟩ (List.mem_finRange _)) ⟨v.val, hv⟩ (List.mem_finRange _)
  change !g132AdjBool u v = true at h
  have h' : g132AdjBool u v = true := hadj
  rw [h'] at h; cases h

/-- `G132` contains **zero** chordless 4-cycles: every 4-cycle has a chord. -/
theorem G132_no_chordless_C4 {a b c d : Fin 132}
    (hab : G132.Adj a b) (hbc : G132.Adj b c) (hcd : G132.Adj c d) (hda : G132.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : G132.Adj a c ∨ G132.Adj b d := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hnac, hnbd⟩ := hnone
  have check_ord : ∀ b' d' : Fin 132, G132.Adj a b' → G132.Adj b' c → G132.Adj c d' → G132.Adj d' a →
      b' < d' → ¬ G132.Adj b' d' → False := by
    intro b' d' hab' hbc' hcd' hda' hlt hnbd'
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      g132_no_chordless_C4_check a (List.mem_finRange a)) b' (List.contains_iff_mem.mp hab'))
      d' (List.contains_iff_mem.mp hda'.symm)
    have hbd_f : g132AdjBool b' d' = false := Bool.eq_false_iff.2 hnbd'
    have hpre : (decide (b' < d') && !g132AdjBool b' d') = true := by
      simp [hlt, hbd_f]
    rw [hpre, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 c (List.contains_iff_mem.mp hbc')
    have hac_f : g132AdjBool a c = false := Bool.eq_false_iff.2 hnac
    have hcd_t : g132AdjBool c d' = true := hcd'
    have hpre2 : (decide (c ≠ a) && !g132AdjBool a c && g132AdjBool c d') = true := by
      simp [hac.symm, hac_f, hcd_t]
    rw [hpre2] at h2; cases h2
  rcases lt_or_gt_of_ne hbd with hlt | hgt
  · exact check_ord b d hab hbc hcd hda hlt hnbd
  · exact check_ord d b hda.symm hcd.symm hbc.symm hab.symm hgt (fun h => hnbd h.symm)

private theorem G132_chordless_C5_center_ge12 {a b c d e : Fin 132}
    (ha12 : 12 ≤ a.val) (hb12 : 12 ≤ b.val)
    (hab : G132.Adj a b) (hbc : G132.Adj b c) (hcd : G132.Adj c d)
    (hde : G132.Adj d e) (hea : G132.Adj e a)
    (hca : c ≠ a) (hce : c ≠ e) (hda : d ≠ a) (hdb : d ≠ b) (hde' : d ≠ e) (heb : e ≠ b)
    (hnac : ¬ G132.Adj a c) (hnad : ¬ G132.Adj a d) (hnbd : ¬ G132.Adj b d)
    (hnbe : ¬ G132.Adj b e) (hnce : ¬ G132.Adj c e) :
    ∃ v : Fin 132, G132.Adj v a ∧ G132.Adj v b ∧ G132.Adj v c ∧ G132.Adj v d ∧ G132.Adj v e := by
  have h1 := List.all_eq_true.mp g132_chordless_C5_center_check a (List.mem_finRange a)
  rw [show decide (12 ≤ a.val) = true from decide_eq_true ha12, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 b (List.contains_iff_mem.mp hab)
  rw [show decide (12 ≤ b.val) = true from decide_eq_true hb12, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 e (List.contains_iff_mem.mp hea.symm)
  have hbe_f : g132AdjBool b e = false := Bool.eq_false_iff.2 hnbe
  rw [show (decide (e ≠ b) && !g132AdjBool b e) = true by simp [heb, hbe_f],
    Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 c (List.contains_iff_mem.mp hbc)
  have hac_f : g132AdjBool a c = false := Bool.eq_false_iff.2 hnac
  have hec_f : g132AdjBool e c = false := Bool.eq_false_iff.2 (fun h => hnce (G132.symm.symm _ _ h))
  rw [show (decide (c ≠ a) && decide (c ≠ e) && !g132AdjBool a c && !g132AdjBool e c) = true by
    simp [hca, hce, hac_f, hec_f], Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 d (List.contains_iff_mem.mp hcd)
  have had_f : g132AdjBool a d = false := Bool.eq_false_iff.2 hnad
  have hbd_f : g132AdjBool b d = false := Bool.eq_false_iff.2 hnbd
  have hde_t : g132AdjBool d e = true := hde
  rw [show (decide (d ≠ a) && decide (d ≠ b) && decide (d ≠ e) &&
    g132AdjBool d e && !g132AdjBool a d && !g132AdjBool b d) = true by
    simp [hda, hdb, hde', hde_t, had_f, hbd_f], Bool.not_true, Bool.false_or] at h5
  rw [List.any_eq_true] at h5
  obtain ⟨v, hv_mem, hv_ok⟩ := h5
  simp only [Bool.and_eq_true] at hv_ok
  have hva : G132.Adj a v := List.contains_iff_mem.mpr hv_mem
  exact ⟨v, hva.symm, hv_ok.1.1.1, hv_ok.1.1.2, hv_ok.1.2, hv_ok.2⟩

/-- **Every chordless 5-cycle in `G132` is the 5-star link of a common neighbor `v`.** -/
theorem G132_chordless_C5_center {a b c d e : Fin 132}
    (hab : G132.Adj a b) (hbc : G132.Adj b c) (hcd : G132.Adj c d)
    (hde : G132.Adj d e) (hea : G132.Adj e a)
    (hca : c ≠ a) (hce : c ≠ e) (hda : d ≠ a) (hdb : d ≠ b) (heb : e ≠ b)
    (hnac : ¬ G132.Adj a c) (hnad : ¬ G132.Adj a d) (hnbd : ¬ G132.Adj b d)
    (hnbe : ¬ G132.Adj b e) (hnce : ¬ G132.Adj c e) :
    ∃ v : Fin 132, G132.Adj v a ∧ G132.Adj v b ∧ G132.Adj v c ∧ G132.Adj v d ∧ G132.Adj v e := by
  have hde' : d ≠ e := hde.ne
  -- Since the 12 hubs form an independent set, no two adjacent vertices of the 5-cycle are both < 12;
  -- hence by pigeonhole on the odd 5-cycle, some adjacent pair is both ≥ 12!
  have hpair : (12 ≤ a.val ∧ 12 ≤ b.val) ∨ (12 ≤ b.val ∧ 12 ≤ c.val) ∨
      (12 ≤ c.val ∧ 12 ≤ d.val) ∨ (12 ≤ d.val ∧ 12 ≤ e.val) ∨ (12 ≤ e.val ∧ 12 ≤ a.val) := by
    by_contra h
    push Not at h
    have n1 : a.val < 12 → b.val < 12 → False := fun ha hb => G132_hubs_indep ha hb hab
    have n2 : b.val < 12 → c.val < 12 → False := fun hb hc => G132_hubs_indep hb hc hbc
    have n3 : c.val < 12 → d.val < 12 → False := fun hc hd => G132_hubs_indep hc hd hcd
    have n4 : d.val < 12 → e.val < 12 → False := fun hd he => G132_hubs_indep hd he hde
    have n5 : e.val < 12 → a.val < 12 → False := fun he ha => G132_hubs_indep he ha hea
    by_cases ha : 12 ≤ a.val
    · have hb : b.val < 12 := h.1 ha
      have hc : 12 ≤ c.val := by by_contra hc; exact n2 hb (by omega)
      have hd : d.val < 12 := h.2.2.1 hc
      have he : 12 ≤ e.val := by by_contra he; exact n4 hd (by omega)
      have : a.val < 12 := h.2.2.2.2 he
      omega
    · have hb : 12 ≤ b.val := by by_contra hb; exact n1 (by omega) (by omega)
      have hc : c.val < 12 := h.2.1 hb
      have hd : 12 ≤ d.val := by by_contra hd; exact n3 hc (by omega)
      have he : e.val < 12 := h.2.2.2.1 hd
      exact n5 he (by omega)
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact G132_chordless_C5_center_ge12 h1 h2 hab hbc hcd hde hea
      hca hce hda hdb hde' heb hnac hnad hnbd hnbe hnce
  · obtain ⟨v, hb, hc, hd, he, ha⟩ := G132_chordless_C5_center_ge12 h1 h2 hbc hcd hde hea hab
      hdb hda heb hce.symm hea.ne hca.symm (fun h => hnbd h) (fun h => hnbe h) (fun h => hnce h)
      (fun h => hnac h.symm) (fun h => hnad h.symm)
    exact ⟨v, ha, hb, hc, hd, he⟩
  · obtain ⟨v, hc, hd, he, ha, hb⟩ := G132_chordless_C5_center_ge12 h1 h2 hcd hde hea hab hbc
      hce.symm heb hca.symm hda.symm hab.ne hdb.symm hnce (fun h => hnac h.symm) (fun h => hnad h.symm)
      (fun h => hnbd h.symm) (fun h => hnbe h.symm)
    exact ⟨v, ha, hb, hc, hd, he⟩
  · obtain ⟨v, hd, he, ha, hb, hc⟩ := G132_chordless_C5_center_ge12 h1 h2 hde hea hab hbc hcd
      hda.symm hca.symm hdb.symm heb.symm hbc.ne hce (fun h => hnad h.symm) (fun h => hnbd h.symm)
      (fun h => hnbe h.symm) (fun h => hnce h.symm) hnac
    exact ⟨v, ha, hb, hc, hd, he⟩
  · obtain ⟨v, he, ha, hb, hc, hd⟩ := G132_chordless_C5_center_ge12 h1 h2 hea hab hbc hcd hde
      heb.symm hdb.symm hce hca hcd.ne hda (fun h => hnbe h.symm) (fun h => hnce h.symm)
      hnac hnad hnbd
    exact ⟨v, ha, hb, hc, hd, he⟩

/-! ## 5. Algebraic Homology Criterion for `NoShortSepCycle` and `Internally6` -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_eq_or_eq_add_one (a b : ZMod 2) : a = b ∨ a = b + 1 := by
  revert a b; decide

private theorem zmod2_eq_one_of_add_one_eq_zero {z : ZMod 2} (h : z + 1 = 0) : z = 1 := by
  revert z h; decide

/-- On a connected spherical map, any two `CycPotential`s for the same cycle differ by a global
constant `0` or `1` in `ZMod 2`. -/
theorem cycPotential_eq_or_add_one {n r : ℕ} {T : SphericalMap n} (hconn : T.graph.Connected)
    {ρ : ℕ → Fin n} {c₁ c₂ : T.Face → ZMod 2}
    (hc₁ : CycPotential T r ρ c₁) (hc₂ : CycPotential T r ρ c₂)
    (hne : Nonempty T.Dart) :
    c₁ = c₂ ∨ c₁ = fun f => c₂ f + 1 := by
  let δ : T.Face → ZMod 2 := fun f => c₁ f + c₂ f
  have hsymm : ∀ d : T.Dart, δ (T.faceOf d) = δ (T.faceOf d.symm) := by
    intro d
    have h1 := hc₁ d
    have h2 := hc₂ d
    have hsum : δ (T.faceOf d) + δ (T.faceOf d.symm) = 0 := by
      dsimp only [δ]
      calc (c₁ (T.faceOf d) + c₂ (T.faceOf d)) + (c₁ (T.faceOf d.symm) + c₂ (T.faceOf d.symm))
          = (c₁ (T.faceOf d) + c₁ (T.faceOf d.symm)) + (c₂ (T.faceOf d) + c₂ (T.faceOf d.symm)) := by ring
        _ = cycInd T r ρ (edgeOfDart d) + cycInd T r ρ (edgeOfDart d) := by rw [← h1, ← h2]
        _ = 0 := zmod2_add_self _
    have := congrArg (· + δ (T.faceOf d.symm)) hsum
    simpa [add_assoc, zmod2_add_self] using this
  have hnext : ∀ d : T.Dart, δ (T.faceOf (T.rotation.next d)) = δ (T.faceOf d) := by
    intro d
    have hf : T.faceOf (T.rotation.next d) = T.faceOf d.symm := by
      have hfn : T.rotation.faceNext d.symm = T.rotation.next d := by
        simp [RotationSystem.face_next_apply]
      rw [← hfn]
      exact ((T.rotation.face_of_eq_iff _ _).2 (.step d.symm)).symm
    rw [hf, ← hsymm d]
  have hsame_fst : ∀ d e : T.Dart, d.fst = e.fst → δ (T.faceOf d) = δ (T.faceOf e) := by
    intro d e he
    obtain ⟨k, rfl⟩ := T.rotation.cyclic d e he
    clear he
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hnext, ih]
  have hwalk : ∀ {u v : Fin n} (p : T.graph.Walk u v) (du dv : T.Dart),
      du.fst = u → dv.fst = v → δ (T.faceOf du) = δ (T.faceOf dv) := by
    intro u v p
    induction p with
    | nil => intro du dv hu hv; exact hsame_fst du dv (hu.trans hv.symm)
    | @cons a b c hab p' ih =>
      intro da dc ha hc
      let dab : T.Dart := ⟨(a, b), hab⟩
      have h1 : δ (T.faceOf da) = δ (T.faceOf dab) := hsame_fst da dab ha
      have h2 : δ (T.faceOf dab) = δ (T.faceOf dab.symm) := hsymm dab
      have h3 : δ (T.faceOf dab.symm) = δ (T.faceOf dc) := ih dab.symm dc rfl hc
      exact h1.trans (h2.trans h3)
  obtain ⟨d₀⟩ := hne
  have hconst : ∀ f : T.Face, δ f = δ (T.faceOf d₀) := by
    intro f
    rcases f with q | ⟨_, hEmpty⟩
    · refine Quotient.inductionOn q fun d => ?_
      obtain ⟨p⟩ := hconn.preconnected d.fst d₀.fst
      exact hwalk p d d₀ rfl rfl
    · exact False.elim (hEmpty.false d₀)
  rcases zmod2_eq_or_eq_add_one (δ (T.faceOf d₀)) 0 with h0 | h1
  · left
    funext f
    have hf : c₁ f + c₂ f = 0 := (hconst f).trans h0
    have := congrArg (· + c₂ f) hf
    simpa [add_assoc, zmod2_add_self] using this
  · right
    funext f
    have hf : c₁ f + c₂ f = 1 := (hconst f).trans (by simpa using h1)
    have hstep := congrArg (· + c₂ f) hf
    rw [add_assoc, zmod2_add_self, add_zero, add_comm] at hstep
    exact hstep

/-- Face indicator of a facial triangle `(p, q, r)` equals `triInd T p q r` and sees only `{p, q, r}`. -/
private theorem facial_triangle_face_indicator {n : ℕ} {T : SphericalMap n} [DecidableEq T.Face]
    (htri : T.Triangulated) {p q r : Fin n}
    (hpq : T.Adj p q) (hqr : T.Adj q r) (hrp : T.Adj r p) (hfac : Facial T p q r) :
    ∃ f₀ : T.Face,
      (∀ d : T.Dart, triInd T p q r (edgeOfDart d) =
        (if T.faceOf d = f₀ then (1 : ZMod 2) else 0) +
        (if T.faceOf d.symm = f₀ then 1 else 0)) ∧
      (∀ d : T.Dart, T.faceOf d = f₀ → d.fst = p ∨ d.fst = q ∨ d.fst = r) := by
  have make_of_nx : ∀ {a b c : Fin n} (hab : T.Adj a b) (hbc : T.Adj b c) (hca : T.Adj c a),
      Nx T b a c →
      ∃ f₀ : T.Face,
        (∀ d : T.Dart, triInd T a b c (edgeOfDart d) =
          (if T.faceOf d = f₀ then (1 : ZMod 2) else 0) +
          (if T.faceOf d.symm = f₀ then 1 else 0)) ∧
        (∀ d : T.Dart, T.faceOf d = f₀ → d.fst = a ∨ d.fst = b ∨ d.fst = c) := by
    intro a b c hab hbc hca hnx
    have ⟨hnx2, hnx3⟩ := nx_tri htri hnx
    let d0 : T.Dart := ⟨(a, b), hab⟩
    let d1 : T.Dart := ⟨(b, c), hbc⟩
    let d2 : T.Dart := ⟨(c, a), hca⟩
    have hf01 : T.rotation.faceNext d0 = d1 := by
      obtain ⟨_, _, h⟩ := nx_dart hnx
      simpa [RotationSystem.face_next_apply, d0, d1] using h
    have hf12 : T.rotation.faceNext d1 = d2 := by
      obtain ⟨_, _, h⟩ := nx_dart hnx2
      simpa [RotationSystem.face_next_apply, d1, d2] using h
    have hf20 : T.rotation.faceNext d2 = d0 := by
      obtain ⟨_, _, h⟩ := nx_dart hnx3
      simpa [RotationSystem.face_next_apply, d2, d0] using h
    have hmem_iff : ∀ d : T.Dart, T.faceOf d = T.faceOf d0 ↔ d = d0 ∨ d = d1 ∨ d = d2 := by
      intro d
      constructor
      · intro h
        have hrel := (T.rotation.face_of_eq_iff d d0).1 h
        have hstep : ∀ x : T.Dart,
            (x = d0 ∨ x = d1 ∨ x = d2) ↔
            (T.rotation.faceNext x = d0 ∨ T.rotation.faceNext x = d1 ∨ T.rotation.faceNext x = d2) := by
          intro x
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl hf01)
            · exact Or.inr (Or.inr hf12)
            · exact Or.inl hf20
          · rintro (h | h | h)
            · right; right; exact T.rotation.faceNext.injective (h.trans hf20.symm)
            · left; exact T.rotation.faceNext.injective (h.trans hf01.symm)
            · right; left; exact T.rotation.faceNext.injective (h.trans hf12.symm)
        have hinv : ∀ x y : T.Dart, T.rotation.FaceRelation x y →
            ((x = d0 ∨ x = d1 ∨ x = d2) ↔ (y = d0 ∨ y = d1 ∨ y = d2)) := by
          intro x y hxy
          induction hxy with
          | refl _ => exact Iff.rfl
          | step z => exact hstep z
          | symm _ ih => exact ih.symm
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hinv d d0 hrel).2 (Or.inl rfl)
      · rintro (rfl | rfl | rfl)
        · rfl
        · rw [← hf01]; exact ((T.rotation.face_of_eq_iff _ _).2 (.step d0)).symm
        · rw [← hf12, ← hf01]
          exact ((T.rotation.face_of_eq_iff _ _).2 ((RotationSystem.FaceRelation.step d0).trans (.step _))).symm
    refine ⟨T.faceOf d0, ?_, ?_⟩
    · intro d
      have hne_ab : a ≠ b := hab.ne
      have hne_bc : b ≠ c := hbc.ne
      have hne_ca : c ≠ a := hca.ne
      have hdisj : ¬ (T.faceOf d = T.faceOf d0 ∧ T.faceOf d.symm = T.faceOf d0) := by
        rintro ⟨h1, h2⟩
        rw [hmem_iff] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
          (have hprod := congrArg (fun x : T.Dart => x.toProd) h; simp [d0, d1, d2] at hprod)
        · exact hne_ab hprod.1.symm
        · exact hne_ca hprod.symm
        · exact hne_bc hprod
        · exact hne_ca hprod
        · exact hne_bc hprod.1.symm
        · exact hne_ab hprod.symm
        · exact hne_bc hprod.symm
        · exact hne_ab hprod
        · exact hne_ca hprod.1.symm
      unfold triInd
      have he1 : (edgeOfDart d).val = s(a, b) ↔ d = d0 ∨ d.symm = d0 := by
        change s(d.fst, d.snd) = s(a, b) ↔ _
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; apply Dart.ext; exact Prod.ext h1 h2
          · right; apply Dart.ext; exact Prod.ext h2 h1
        · rintro (rfl | h)
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨congrArg (fun x : T.Dart => x.snd) h, congrArg (fun x : T.Dart => x.fst) h⟩
      have he2 : (edgeOfDart d).val = s(b, c) ↔ d = d1 ∨ d.symm = d1 := by
        change s(d.fst, d.snd) = s(b, c) ↔ _
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; apply Dart.ext; exact Prod.ext h1 h2
          · right; apply Dart.ext; exact Prod.ext h2 h1
        · rintro (rfl | h)
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨congrArg (fun x : T.Dart => x.snd) h, congrArg (fun x : T.Dart => x.fst) h⟩
      have he3 : (edgeOfDart d).val = s(c, a) ↔ d = d2 ∨ d.symm = d2 := by
        change s(d.fst, d.snd) = s(c, a) ↔ _
        rw [Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; apply Dart.ext; exact Prod.ext h1 h2
          · right; apply Dart.ext; exact Prod.ext h2 h1
        · rintro (rfl | h)
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨congrArg (fun x : T.Dart => x.snd) h, congrArg (fun x : T.Dart => x.fst) h⟩
      have hne_e12 : s(a, b) ≠ s(b, c) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_ab h1
        · exact hne_ca h1.symm
      have hne_e23 : s(b, c) ≠ s(c, a) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_bc h1
        · exact hne_ab h1.symm
      have hne_e31 : s(c, a) ≠ s(a, b) := by
        intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_ca h1
        · exact hne_bc h1.symm
      by_cases hf : T.faceOf d = T.faceOf d0
      · have hfs : T.faceOf d.symm ≠ T.faceOf d0 := fun h => hdisj ⟨hf, h⟩
        rw [ite_eq_left hf, ite_eq_right hfs, add_zero]
        rcases (hmem_iff d).1 hf with rfl | rfl | rfl
        · have h1 : (edgeOfDart d0).val = s(a, b) := rfl
          rw [h1, ite_eq_left rfl, ite_eq_right hne_e12, ite_eq_right hne_e31.symm]; ring
        · have h2 : (edgeOfDart d1).val = s(b, c) := rfl
          rw [h2, ite_eq_right hne_e12.symm, ite_eq_left rfl, ite_eq_right hne_e23]; ring
        · have h3 : (edgeOfDart d2).val = s(c, a) := rfl
          rw [h3, ite_eq_right hne_e31, ite_eq_right hne_e23.symm, ite_eq_left rfl]; ring
      · by_cases hfs : T.faceOf d.symm = T.faceOf d0
        · rw [ite_eq_right hf, ite_eq_left hfs, zero_add]
          rcases (hmem_iff d.symm).1 hfs with h | h | h
          · have h1 : (edgeOfDart d).val = s(a, b) := he1.2 (Or.inr h)
            rw [h1, ite_eq_left rfl, ite_eq_right hne_e12, ite_eq_right hne_e31.symm]; ring
          · have h2 : (edgeOfDart d).val = s(b, c) := he2.2 (Or.inr h)
            rw [h2, ite_eq_right hne_e12.symm, ite_eq_left rfl, ite_eq_right hne_e23]; ring
          · have h3 : (edgeOfDart d).val = s(c, a) := he3.2 (Or.inr h)
            rw [h3, ite_eq_right hne_e31, ite_eq_right hne_e23.symm, ite_eq_left rfl]; ring
        · rw [ite_eq_right hf, ite_eq_right hfs, add_zero]
          have h1 : (edgeOfDart d).val ≠ s(a, b) := fun h => by
            rcases he1.1 h with rfl | h'
            · exact hf rfl
            · exact hfs ((hmem_iff _).2 (Or.inl h'))
          have h2 : (edgeOfDart d).val ≠ s(b, c) := fun h => by
            rcases he2.1 h with rfl | h'
            · exact hf ((hmem_iff _).2 (Or.inr (Or.inl rfl)))
            · exact hfs ((hmem_iff _).2 (Or.inr (Or.inl h')))
          have h3 : (edgeOfDart d).val ≠ s(c, a) := fun h => by
            rcases he3.1 h with rfl | h'
            · exact hf ((hmem_iff _).2 (Or.inr (Or.inr rfl)))
            · exact hfs ((hmem_iff _).2 (Or.inr (Or.inr h')))
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring
    · intro d hd
      rcases (hmem_iff d).1 hd with rfl | rfl | rfl <;> simp [d0, d1, d2]
  rcases hfac with h1 | h2
  · exact make_of_nx hpq hqr hrp h1
  · obtain ⟨f₀, hpot, hverts⟩ := make_of_nx hpq.symm hrp.symm hqr.symm h2
    refine ⟨f₀, fun d => ?_, fun d hd => ?_⟩
    · rw [← hpot d]
      unfold triInd
      rw [Sym2.eq_swap (a := q) (b := p), Sym2.eq_swap (a := p) (b := r), Sym2.eq_swap (a := r) (b := q)]
      ring
    · rcases hverts d hd with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem list_sum_zmod2_eq_one_exists {α : Type*} (S : List α) (P : α → Prop)
    [DecidablePred P] (h : (S.map fun a => if P a then (1 : ZMod 2) else 0).sum = 1) :
    ∃ a ∈ S, P a := by
  induction S with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hp : P hd
    · exact ⟨hd, List.mem_cons_self, hp⟩
    · rw [ite_eq_right hp, zero_add] at h
      obtain ⟨a, ha, hpa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hpa⟩

private theorem not_bothSides_of_faceList {n r : ℕ} {T : SphericalMap n} [DecidableEq T.Face]
    (hconn : T.graph.Connected) {ρ : ℕ → Fin n} {c : T.Face → ZMod 2}
    (hc : CycPotential T r ρ c) (S : List T.Face)
    (hS_pot : CycPotential T r ρ (fun f => (S.map fun f₀ => if f = f₀ then (1 : ZMod 2) else 0).sum))
    (hS_verts : ∀ f₀ ∈ S, ∀ d : T.Dart, T.faceOf d = f₀ → OnCyc r ρ d.fst)
    (hs : BothSides T r ρ c) : False := by
  let c₀ : T.Face → ZMod 2 := fun f => (S.map fun f₀ => if f = f₀ then (1 : ZMod 2) else 0).sum
  obtain ⟨⟨x0, y0, hx0, hon0, hxy0⟩, ⟨x1, y1, hx1, hon1, hxy1⟩⟩ := hs
  have hne : Nonempty T.Dart := ⟨⟨(x0, y0), hxy0⟩⟩
  rcases cycPotential_eq_or_add_one hconn hc hS_pot hne with rfl | rfl
  · let d1 : T.Dart := ⟨(x1, y1), hxy1⟩
    have h1 : c₀ (T.faceOf d1) = 1 := hon1 d1 rfl
    obtain ⟨f₀, hf₀, heq⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d1 = f₀) h1
    exact hx1 (hS_verts f₀ hf₀ d1 heq)
  · let d0 : T.Dart := ⟨(x0, y0), hxy0⟩
    have h1 : c₀ (T.faceOf d0) = 1 := zmod2_eq_one_of_add_one_eq_zero (hon0 d0 rfl)
    obtain ⟨f₀, hf₀, heq⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d0 = f₀) h1
    exact hx0 (hS_verts f₀ hf₀ d0 heq)

private theorem not_bothSides2_of_faceList_center {n r : ℕ} {T : SphericalMap n} [DecidableEq T.Face]
    (hconn : T.graph.Connected) {ρ : ℕ → Fin n} {c : T.Face → ZMod 2}
    (hc : CycPotential T r ρ c) (S : List T.Face) (v : Fin n)
    (hS_pot : CycPotential T r ρ (fun f => (S.map fun f₀ => if f = f₀ then (1 : ZMod 2) else 0).sum))
    (hS_verts : ∀ f₀ ∈ S, ∀ d : T.Dart, T.faceOf d = f₀ → OnCyc r ρ d.fst ∨ d.fst = v)
    (hs2 : BothSides2 T r ρ c) : False := by
  let c₀ : T.Face → ZMod 2 := fun f => (S.map fun f₀ => if f = f₀ then (1 : ZMod 2) else 0).sum
  obtain ⟨x0, x0', y0, y0', hx0ne, hx0, hon0, hxy0, hx0', hon0', hxy0'⟩ := hs2 0
  obtain ⟨x1, x1', y1, y1', hx1ne, hx1, hon1, hxy1, hx1', hon1', hxy1'⟩ := hs2 1
  have hne : Nonempty T.Dart := ⟨⟨(x0, y0), hxy0⟩⟩
  rcases cycPotential_eq_or_add_one hconn hc hS_pot hne with rfl | rfl
  · let d1 : T.Dart := ⟨(x1, y1), hxy1⟩
    let d1' : T.Dart := ⟨(x1', y1'), hxy1'⟩
    obtain ⟨f1, hf1, heq1⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d1 = f₀) (hon1 d1 rfl)
    obtain ⟨f1', hf1', heq1'⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d1' = f₀) (hon1' d1' rfl)
    have hxv1 : x1 = v := (hS_verts f1 hf1 d1 heq1).resolve_left hx1
    have hxv1' : x1' = v := (hS_verts f1' hf1' d1' heq1').resolve_left hx1'
    exact hx1ne (hxv1.trans hxv1'.symm)
  · let d0 : T.Dart := ⟨(x0, y0), hxy0⟩
    let d0' : T.Dart := ⟨(x0', y0'), hxy0'⟩
    have hc1 : c₀ (T.faceOf d0) = 1 := zmod2_eq_one_of_add_one_eq_zero (hon0 d0 rfl)
    have hc1' : c₀ (T.faceOf d0') = 1 := zmod2_eq_one_of_add_one_eq_zero (hon0' d0' rfl)
    obtain ⟨f0, hf0, heq0⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d0 = f₀) hc1
    obtain ⟨f0', hf0', heq0'⟩ := list_sum_zmod2_eq_one_exists S (fun f₀ => T.faceOf d0' = f₀) hc1'
    have hxv0 : x0 = v := (hS_verts f0 hf0 d0 heq0).resolve_left hx0
    have hxv0' : x0' = v := (hS_verts f0' hf0' d0' heq0').resolve_left hx0'
    exact hx0ne (hxv0.trans hxv0'.symm)

private theorem cycInd_three_eq_triInd {n : ℕ} {T : SphericalMap n} {ρ : ℕ → Fin n}
    (C : Cyc T 3 ρ) (e : T.graph.edgeSet) :
    cycInd T 3 ρ e = triInd T (ρ 0) (ρ 1) (ρ 2) e := by
  classical
  unfold cycInd triInd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h3 : ρ 3 = ρ 0 := C.per 0
  rw [h3]

private theorem cycInd_four_eq_add_triInd {n : ℕ} {T : SphericalMap n} {ρ : ℕ → Fin n}
    (C : Cyc T 4 ρ) (e : T.graph.edgeSet) :
    cycInd T 4 ρ e = triInd T (ρ 0) (ρ 1) (ρ 2) e + triInd T (ρ 0) (ρ 2) (ρ 3) e ∧
    cycInd T 4 ρ e = triInd T (ρ 1) (ρ 2) (ρ 3) e + triInd T (ρ 1) (ρ 3) (ρ 0) e := by
  classical
  have h4 : ρ 4 = ρ 0 := C.per 0
  have hcancel : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
  constructor
  · unfold cycInd triInd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h4]
    rw [Sym2.eq_swap (a := ρ 2) (b := ρ 0)]
    have hadd : ∀ a b c d x : ZMod 2, (a + b + x) + (x + c + d) = a + b + c + d := by
      intro a b c d x; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;> decide
    exact (hadd _ _ _ _ _).symm
  · unfold cycInd triInd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h4]
    rw [Sym2.eq_swap (a := ρ 3) (b := ρ 1)]
    have hadd : ∀ a b c d x : ZMod 2, (b + c + x) + (x + d + a) = a + b + c + d := by
      intro a b c d x; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;> decide
    exact (hadd _ _ _ _ _).symm

private theorem cycInd_five_chord_split {n : ℕ} {T : SphericalMap n} {ρ : ℕ → Fin n}
    (C : Cyc T 5 ρ) (e : T.graph.edgeSet) :
    (cycInd T 5 ρ e =
      triInd T (ρ 0) (ρ 1) (ρ 2) e + triInd T (ρ 0) (ρ 2) (ρ 3) e + triInd T (ρ 0) (ρ 3) (ρ 4) e) ∧
    (cycInd T 5 ρ e =
      triInd T (ρ 0) (ρ 1) (ρ 2) e + triInd T (ρ 2) (ρ 3) (ρ 4) e + triInd T (ρ 0) (ρ 2) (ρ 4) e) ∧
    (cycInd T 5 ρ e =
      triInd T (ρ 1) (ρ 2) (ρ 3) e + triInd T (ρ 1) (ρ 3) (ρ 4) e + triInd T (ρ 1) (ρ 4) (ρ 0) e) ∧
    (cycInd T 5 ρ e =
      triInd T (ρ 1) (ρ 2) (ρ 3) e + triInd T (ρ 3) (ρ 4) (ρ 0) e + triInd T (ρ 1) (ρ 3) (ρ 0) e) ∧
    (cycInd T 5 ρ e =
      triInd T (ρ 2) (ρ 3) (ρ 4) e + triInd T (ρ 1) (ρ 2) (ρ 4) e + triInd T (ρ 0) (ρ 1) (ρ 4) e) := by
  classical
  have h5 : ρ 5 = ρ 0 := C.per 0
  have hsum6 : ∀ a b c d f x y : ZMod 2,
      (a + b + x) + (x + c + y) + (y + d + f) = a + b + c + d + f := by
    intro a b c d f x y
    calc (a + b + x) + (x + c + y) + (y + d + f)
        = (a + b + c + d + f) + (x + x) + (y + y) := by ring
      _ = a + b + c + d + f := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  unfold cycInd triInd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap (a := ρ 2) (b := ρ 0), Sym2.eq_swap (a := ρ 3) (b := ρ 0)]
    exact (hsum6 _ _ _ _ _ _ _).symm
  · rw [Sym2.eq_swap (a := ρ 2) (b := ρ 0), Sym2.eq_swap (a := ρ 4) (b := ρ 2)]
    calc _ = ((if e.val = s(ρ 0, ρ 1) then (1 : ZMod 2) else 0) +
              (if e.val = s(ρ 1, ρ 2) then 1 else 0) +
              (if e.val = s(ρ 2, ρ 3) then 1 else 0) +
              (if e.val = s(ρ 3, ρ 4) then 1 else 0) +
              (if e.val = s(ρ 4, ρ 0) then 1 else 0)) +
              ((if e.val = s(ρ 0, ρ 2) then 1 else 0) + (if e.val = s(ρ 0, ρ 2) then 1 else 0)) +
              ((if e.val = s(ρ 2, ρ 4) then 1 else 0) + (if e.val = s(ρ 2, ρ 4) then 1 else 0)) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  · rw [Sym2.eq_swap (a := ρ 3) (b := ρ 1), Sym2.eq_swap (a := ρ 4) (b := ρ 1)]
    calc _ = ((if e.val = s(ρ 0, ρ 1) then (1 : ZMod 2) else 0) +
              (if e.val = s(ρ 1, ρ 2) then 1 else 0) +
              (if e.val = s(ρ 2, ρ 3) then 1 else 0) +
              (if e.val = s(ρ 3, ρ 4) then 1 else 0) +
              (if e.val = s(ρ 4, ρ 0) then 1 else 0)) +
              ((if e.val = s(ρ 1, ρ 3) then 1 else 0) + (if e.val = s(ρ 1, ρ 3) then 1 else 0)) +
              ((if e.val = s(ρ 1, ρ 4) then 1 else 0) + (if e.val = s(ρ 1, ρ 4) then 1 else 0)) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  · rw [Sym2.eq_swap (a := ρ 3) (b := ρ 1), Sym2.eq_swap (a := ρ 0) (b := ρ 3)]
    calc _ = ((if e.val = s(ρ 0, ρ 1) then (1 : ZMod 2) else 0) +
              (if e.val = s(ρ 1, ρ 2) then 1 else 0) +
              (if e.val = s(ρ 2, ρ 3) then 1 else 0) +
              (if e.val = s(ρ 3, ρ 4) then 1 else 0) +
              (if e.val = s(ρ 4, ρ 0) then 1 else 0)) +
              ((if e.val = s(ρ 1, ρ 3) then 1 else 0) + (if e.val = s(ρ 1, ρ 3) then 1 else 0)) +
              ((if e.val = s(ρ 3, ρ 0) then 1 else 0) + (if e.val = s(ρ 3, ρ 0) then 1 else 0)) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  · rw [Sym2.eq_swap (a := ρ 4) (b := ρ 2), Sym2.eq_swap (a := ρ 4) (b := ρ 1)]
    calc _ = ((if e.val = s(ρ 0, ρ 1) then (1 : ZMod 2) else 0) +
              (if e.val = s(ρ 1, ρ 2) then 1 else 0) +
              (if e.val = s(ρ 2, ρ 3) then 1 else 0) +
              (if e.val = s(ρ 3, ρ 4) then 1 else 0) +
              (if e.val = s(ρ 4, ρ 0) then 1 else 0)) +
              ((if e.val = s(ρ 2, ρ 4) then 1 else 0) + (if e.val = s(ρ 2, ρ 4) then 1 else 0)) +
              ((if e.val = s(ρ 1, ρ 4) then 1 else 0) + (if e.val = s(ρ 1, ρ 4) then 1 else 0)) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring

private theorem cycInd_five_eq_star_triInd {n : ℕ} {T : SphericalMap n} {ρ : ℕ → Fin n}
    (C : Cyc T 5 ρ) (v : Fin n) (e : T.graph.edgeSet) :
    cycInd T 5 ρ e =
      triInd T v (ρ 0) (ρ 1) e + triInd T v (ρ 1) (ρ 2) e + triInd T v (ρ 2) (ρ 3) e +
      triInd T v (ρ 3) (ρ 4) e + triInd T v (ρ 4) (ρ 0) e := by
  classical
  have h5 : ρ 5 = ρ 0 := C.per 0
  unfold cycInd triInd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h5]
  rw [Sym2.eq_swap (a := ρ 1) (b := v), Sym2.eq_swap (a := ρ 2) (b := v),
      Sym2.eq_swap (a := ρ 3) (b := v), Sym2.eq_swap (a := ρ 4) (b := v),
      Sym2.eq_swap (a := ρ 0) (b := v)]
  calc _ = ((if e.val = s(ρ 0, ρ 1) then (1 : ZMod 2) else 0) +
            (if e.val = s(ρ 1, ρ 2) then 1 else 0) +
            (if e.val = s(ρ 2, ρ 3) then 1 else 0) +
            (if e.val = s(ρ 3, ρ 4) then 1 else 0) +
            (if e.val = s(ρ 4, ρ 0) then 1 else 0)) +
            ((if e.val = s(v, ρ 0) then 1 else 0) + (if e.val = s(v, ρ 0) then 1 else 0)) +
            ((if e.val = s(v, ρ 1) then 1 else 0) + (if e.val = s(v, ρ 1) then 1 else 0)) +
            ((if e.val = s(v, ρ 2) then 1 else 0) + (if e.val = s(v, ρ 2) then 1 else 0)) +
            ((if e.val = s(v, ρ 3) then 1 else 0) + (if e.val = s(v, ρ 3) then 1 else 0)) +
            ((if e.val = s(v, ρ 4) then 1 else 0) + (if e.val = s(v, ρ 4) then 1 else 0)) := by
            simp only [zmod2_add_self, add_zero]
    _ = _ := by ring

/-- **General Algebraic-Homology `NoShortSepCycle` Theorem**:
Any connected triangulated spherical map with `NoSep`, no chordless 4-cycles, and every chordless
5-cycle centered at a common neighbor satisfies `ClaimGlue.NoShortSepCycle`. -/
theorem noShortSepCycle_of_local_structure {n : ℕ} {T : SphericalMap n}
    (hconn : T.graph.Connected) (htri : T.Triangulated) (hnoSep : NoSep T)
    (hC4 : ∀ {a b c d : Fin n}, T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d a →
      a ≠ c → b ≠ d → T.Adj a c ∨ T.Adj b d)
    (hC5 : ∀ {a b c d e : Fin n}, T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d e → T.Adj e a →
      c ≠ a → c ≠ e → d ≠ a → d ≠ b → e ≠ b →
      ¬ T.Adj a c → ¬ T.Adj a d → ¬ T.Adj b d → ¬ T.Adj b e → ¬ T.Adj c e →
      ∃ v : Fin n, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧ T.Adj v d ∧ T.Adj v e) :
    NoShortSepCycle T := by
  classical
  intro r ρ c C hr hc hs h5
  have h3 : 3 ≤ r := C.three
  have hrcases : r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hrcases with rfl | rfl | rfl
  · -- r = 3: single facial triangle
    have h01 : T.Adj (ρ 0) (ρ 1) := C.adj 0
    have h12 : T.Adj (ρ 1) (ρ 2) := C.adj 1
    have h20 : T.Adj (ρ 2) (ρ 0) := by simpa [C.per 0] using C.adj 2
    obtain ⟨f₀, hf₀, hv₀⟩ := facial_triangle_face_indicator htri h01 h12 h20 (hnoSep _ _ _ h01 h12 h20)
    apply not_bothSides_of_faceList hconn hc [f₀]
    · intro d; simp [cycInd_three_eq_triInd C, hf₀ d]
    · intro f hf d hd
      simp only [List.mem_singleton] at hf; subst hf
      rcases hv₀ d hd with h | h | h <;> rw [h]
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    · exact hs
  · -- r = 4: always has a chord -> 2 facial triangles
    have h01 : T.Adj (ρ 0) (ρ 1) := C.adj 0
    have h12 : T.Adj (ρ 1) (ρ 2) := C.adj 1
    have h23 : T.Adj (ρ 2) (ρ 3) := C.adj 2
    have h30 : T.Adj (ρ 3) (ρ 0) := by simpa [C.per 0] using C.adj 3
    have hne02 : ρ 0 ≠ ρ 2 := fun h => by have := C.inj 0 2 (by omega) (by omega) h; omega
    have hne13 : ρ 1 ≠ ρ 3 := fun h => by have := C.inj 1 3 (by omega) (by omega) h; omega
    rcases hC4 h01 h12 h23 h30 hne02 hne13 with h02 | h13
    · obtain ⟨f₁, hf₁, hv₁⟩ := facial_triangle_face_indicator htri h01 h12 h02.symm (hnoSep _ _ _ h01 h12 h02.symm)
      obtain ⟨f₂, hf₂, hv₂⟩ := facial_triangle_face_indicator htri h02 h23 h30 (hnoSep _ _ _ h02 h23 h30)
      apply not_bothSides_of_faceList hconn hc [f₁, f₂]
      · intro d
        rw [(cycInd_four_eq_add_triInd C (edgeOfDart d)).1, hf₁ d, hf₂ d]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
      · intro f hf d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rcases hv₁ d hd with h | h | h <;> rw [h]
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
        · rcases hv₂ d hd with h | h | h <;> rw [h]
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
      · exact hs
    · obtain ⟨f₁, hf₁, hv₁⟩ := facial_triangle_face_indicator htri h12 h23 h13.symm (hnoSep _ _ _ h12 h23 h13.symm)
      obtain ⟨f₂, hf₂, hv₂⟩ := facial_triangle_face_indicator htri h13 h30 h01 (hnoSep _ _ _ h13 h30 h01)
      apply not_bothSides_of_faceList hconn hc [f₁, f₂]
      · intro d
        rw [(cycInd_four_eq_add_triInd C (edgeOfDart d)).2, hf₁ d, hf₂ d]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
      · intro f hf d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rcases hv₁ d hd with h | h | h <;> rw [h]
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
        · rcases hv₂ d hd with h | h | h <;> rw [h]
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
          · exact ⟨0, by omega, rfl⟩
      · exact hs
  · -- r = 5: either has a chord (splits into 3 facial triangles) or is chordless (5-star around v)
    have h01 : T.Adj (ρ 0) (ρ 1) := C.adj 0
    have h12 : T.Adj (ρ 1) (ρ 2) := C.adj 1
    have h23 : T.Adj (ρ 2) (ρ 3) := C.adj 2
    have h34 : T.Adj (ρ 3) (ρ 4) := C.adj 3
    have h40 : T.Adj (ρ 4) (ρ 0) := by simpa [C.per 0] using C.adj 4
    have hne : ∀ s t : ℕ, s < 5 → t < 5 → s ≠ t → ρ s ≠ ρ t :=
      fun s t hs' ht' hst heq => hst (C.inj s t hs' ht' heq)
    have hon : ∀ t < 5, OnCyc 5 ρ (ρ t) := fun t ht => ⟨t, ht, rfl⟩
    have close3 : ∀ {p1 p2 p3 p4 p5 p6 p7 p8 p9 : ℕ},
        p1 < 5 → p2 < 5 → p3 < 5 → p4 < 5 → p5 < 5 → p6 < 5 → p7 < 5 → p8 < 5 → p9 < 5 →
        T.Adj (ρ p1) (ρ p2) → T.Adj (ρ p2) (ρ p3) → T.Adj (ρ p3) (ρ p1) →
        T.Adj (ρ p4) (ρ p5) → T.Adj (ρ p5) (ρ p6) → T.Adj (ρ p6) (ρ p4) →
        T.Adj (ρ p7) (ρ p8) → T.Adj (ρ p8) (ρ p9) → T.Adj (ρ p9) (ρ p7) →
        (∀ ed, cycInd T 5 ρ ed =
          triInd T (ρ p1) (ρ p2) (ρ p3) ed + triInd T (ρ p4) (ρ p5) (ρ p6) ed +
          triInd T (ρ p7) (ρ p8) (ρ p9) ed) →
        False := by
      intro p1 p2 p3 p4 p5 p6 p7 p8 p9 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 h1 h2 h3 h4 h5' h6 h7 h8 h9 hsum
      obtain ⟨f₁, hf₁, hv₁⟩ := facial_triangle_face_indicator htri h1 h2 h3 (hnoSep _ _ _ h1 h2 h3)
      obtain ⟨f₂, hf₂, hv₂⟩ := facial_triangle_face_indicator htri h4 h5' h6 (hnoSep _ _ _ h4 h5' h6)
      obtain ⟨f₃, hf₃, hv₃⟩ := facial_triangle_face_indicator htri h7 h8 h9 (hnoSep _ _ _ h7 h8 h9)
      apply not_bothSides_of_faceList hconn hc [f₁, f₂, f₃]
      · intro dt
        rw [hsum (edgeOfDart dt), hf₁ dt, hf₂ dt, hf₃ dt]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
      · intro fx hfx dt hdt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx
        rcases hfx with rfl | rfl | rfl
        · rcases hv₁ dt hdt with h | h | h <;> rw [h]
          · exact hon p1 hp1
          · exact hon p2 hp2
          · exact hon p3 hp3
        · rcases hv₂ dt hdt with h | h | h <;> rw [h]
          · exact hon p4 hp4
          · exact hon p5 hp5
          · exact hon p6 hp6
        · rcases hv₃ dt hdt with h | h | h <;> rw [h]
          · exact hon p7 hp7
          · exact hon p8 hp8
          · exact hon p9 hp9
      · exact hs
    by_cases h02 : T.Adj (ρ 0) (ρ 2)
    · rcases hC4 h02 h23 h34 h40 (hne 0 3 (by omega) (by omega) (by omega))
        (hne 2 4 (by omega) (by omega) (by omega)) with h03 | h24
      · exact close3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h01 h12 h02.symm h02 h23 h03.symm h03 h34 h40
          (fun ed => (cycInd_five_chord_split C ed).1)
      · exact close3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) h01 h12 h02.symm h23 h34 h24.symm h02 h24 h40
          (fun ed => (cycInd_five_chord_split C ed).2.1)
    · by_cases h13 : T.Adj (ρ 1) (ρ 3)
      · rcases hC4 h13 h34 h40 h01 (hne 1 4 (by omega) (by omega) (by omega))
          (hne 3 0 (by omega) (by omega) (by omega)) with h14 | h30
        · exact close3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) h12 h23 h13.symm h13 h34 h14.symm h14 h40 h01
            (fun ed => (cycInd_five_chord_split C ed).2.2.1)
        · exact close3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) h12 h23 h13.symm h34 h40 h30.symm h13 h30 h01
            (fun ed => (cycInd_five_chord_split C ed).2.2.2.1)
      · by_cases h24 : T.Adj (ρ 2) (ρ 4)
        · rcases hC4 h24 h40 h01 h12 (hne 2 0 (by omega) (by omega) (by omega))
            (hne 4 1 (by omega) (by omega) (by omega)) with h20 | h41
          · exact absurd h20.symm h02
          · exact close3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) h23 h34 h24.symm h12 h24 h41 h01 h41.symm h40
              (fun ed => (cycInd_five_chord_split C ed).2.2.2.2)
        · by_cases h30 : T.Adj (ρ 3) (ρ 0)
          · rcases hC4 h30 h01 h12 h23 (hne 3 1 (by omega) (by omega) (by omega))
              (hne 0 2 (by omega) (by omega) (by omega)) with h31 | h02'
            · exact absurd h31.symm h13
            · exact absurd h02' h02
          · by_cases h41 : T.Adj (ρ 4) (ρ 1)
            · rcases hC4 h41 h12 h23 h34 (hne 4 2 (by omega) (by omega) (by omega))
                (hne 1 3 (by omega) (by omega) (by omega)) with h42 | h13'
              · exact absurd h42.symm h24
              · exact absurd h13' h13
            · -- Truly chordless 5-cycle: centered at a common neighbor v!
              obtain ⟨v, hv0, hv1, hv2, hv3, hv4⟩ :=
                hC5 h01 h12 h23 h34 h40
                  (hne 2 0 (by omega) (by omega) (by omega))
                  (hne 2 4 (by omega) (by omega) (by omega))
                  (hne 3 0 (by omega) (by omega) (by omega))
                  (hne 3 1 (by omega) (by omega) (by omega))
                  (hne 4 1 (by omega) (by omega) (by omega))
                  h02 (fun h => h30 h.symm) h13 (fun h => h41 h.symm) h24
              obtain ⟨f₁, hf₁, hvt₁⟩ := facial_triangle_face_indicator htri hv0 h01 hv1.symm (hnoSep _ _ _ hv0 h01 hv1.symm)
              obtain ⟨f₂, hf₂, hvt₂⟩ := facial_triangle_face_indicator htri hv1 h12 hv2.symm (hnoSep _ _ _ hv1 h12 hv2.symm)
              obtain ⟨f₃, hf₃, hvt₃⟩ := facial_triangle_face_indicator htri hv2 h23 hv3.symm (hnoSep _ _ _ hv2 h23 hv3.symm)
              obtain ⟨f₄, hf₄, hvt₄⟩ := facial_triangle_face_indicator htri hv3 h34 hv4.symm (hnoSep _ _ _ hv3 h34 hv4.symm)
              obtain ⟨f₅, hf₅, hvt₅⟩ := facial_triangle_face_indicator htri hv4 h40 hv0.symm (hnoSep _ _ _ hv4 h40 hv0.symm)
              apply not_bothSides2_of_faceList_center hconn hc [f₁, f₂, f₃, f₄, f₅] v
              · intro dt
                rw [cycInd_five_eq_star_triInd C v (edgeOfDart dt),
                  hf₁ dt, hf₂ dt, hf₃ dt, hf₄ dt, hf₅ dt]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
              · intro fx hfx dt hdt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx
                rcases hfx with rfl | rfl | rfl | rfl | rfl
                · rcases hvt₁ dt hdt with h | h | h <;> rw [h]
                  · exact Or.inr rfl
                  · exact Or.inl (hon 0 (by omega))
                  · exact Or.inl (hon 1 (by omega))
                · rcases hvt₂ dt hdt with h | h | h <;> rw [h]
                  · exact Or.inr rfl
                  · exact Or.inl (hon 1 (by omega))
                  · exact Or.inl (hon 2 (by omega))
                · rcases hvt₃ dt hdt with h | h | h <;> rw [h]
                  · exact Or.inr rfl
                  · exact Or.inl (hon 2 (by omega))
                  · exact Or.inl (hon 3 (by omega))
                · rcases hvt₄ dt hdt with h | h | h <;> rw [h]
                  · exact Or.inr rfl
                  · exact Or.inl (hon 3 (by omega))
                  · exact Or.inl (hon 4 (by omega))
                · rcases hvt₅ dt hdt with h | h | h <;> rw [h]
                  · exact Or.inr rfl
                  · exact Or.inl (hon 4 (by omega))
                  · exact Or.inl (hon 0 (by omega))
              · exact h5 rfl

/-- Minimum degree of `G132` is `5` (`15` on hubs `0..11`, `5` on tile vertices `12..131`). -/
theorem G132_minDeg (x : Fin 132) : 5 ≤ G132.degree x := by
  by_cases hx : x.val < 12
  · rw [G132_hub_degree x hx]; omega
  · rw [G132_tile_degree x (by omega)]

/-- **`G132Map` is internally 6-connected (`ClaimGlue.Internally6 G132Map`)**. -/
theorem G132Map_internally6 : ClaimGlue.Internally6 G132Map where
  pos := by omega
  connected := G132_connected
  triangulated := G132Map_triangulated
  minDeg := fun x => by convert G132_minDeg x; rfl
  noSep := G132Map_noSep
  noShortSep := noShortSepCycle_of_local_structure
    G132_connected G132Map_triangulated G132Map_noSep
    (fun h1 h2 h3 h4 h5 h6 => G132_no_chordless_C4 h1 h2 h3 h4 h5 h6)
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      G132_chordless_C5_center h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)

/-- **`G132Map.mirror` is also internally 6-connected (`ClaimGlue.Internally6 G132Map.mirror`)**. -/
theorem G132Map_mirror_internally6 : ClaimGlue.Internally6 G132Map.mirror where
  pos := by omega
  connected := G132_connected
  triangulated := mirror_triangulated G132Map_triangulated
  minDeg := fun x => by convert G132_minDeg x; rfl
  noSep := G132Map_mirror_noSep
  noShortSep := noShortSepCycle_of_local_structure
    G132_connected (mirror_triangulated G132Map_triangulated) G132Map_mirror_noSep
    (fun h1 h2 h3 h4 h5 h6 => G132_no_chordless_C4 h1 h2 h3 h4 h5 h6)
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      G132_chordless_C5_center h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)

end FourColor.ZeroKempe.G132SphericalMap
