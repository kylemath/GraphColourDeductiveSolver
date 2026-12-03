import DischargingPure

/-!
# Rules281Data: Human-Readable `144` Signed Schemas (`281` Oriented Rules at `scale = 20`)

Partitioned by `(nU, sign)` into closed top-level definitions (`rulesPos5..8`, `rulesNeg5..7`)
for O(1) WHNF kernel caching, with `rules281 := expandSchemas schemas144`.
Zero `native_decide`, zero `sorry`, zero hex blobs.
-/

namespace Route1Proto586

open DischargingExec DischargingPure

def scaleM20 : Int := 20

def dropped47 : List Nat := [19, 77, 93, 107, 114, 161, 166, 182, 197, 208, 210, 214, 225, 226, 238, 265, 266, 278, 281, 298, 302, 305, 316, 317, 350, 366, 374, 378, 436, 440, 471, 485, 487, 505, 513, 515, 516, 530, 534, 545, 547, 552, 593, 608, 619, 620, 630]

def isActive586 (cid : Nat) : Bool :=
  Nat.blt cid 633 && !(dropped47.any (fun x => Nat.beq x cid))

def schemasPos5 : List RuleSchema := [
  ⟨false, 5, 2, [.sp 0 5 5, .sp 1 5 6, .sp 2 6 9]⟩, -- R001 (pair 0, 1)
  ⟨false, 5, 2, [.sp 1 5 5, .sp 2 7 9]⟩, -- R006 (pair 10, 11)
  ⟨true , 5, 4, [.sp 2 6 9]⟩, -- R007 (achiral idx 12)
  ⟨false, 5, 2, [.sp 0 6 7, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 9 9, .hat 4 7 7]⟩, -- R008 (pair 13, 14)
  ⟨false, 5, 2, [.sp 0 7 9, .sp 1 5 6, .hat 1 6 6, .sp 2 7 9, .hat 2 5 5, .sp 3 5 5, .sp 4 8 8, .hat 4 6 9]⟩, -- R009 (pair 15, 16)
  ⟨false, 5, 2, [.sp 0 6 6, .hat 0 7 9, .fan 0 0 5 5, .sp 1 9 9, .hat 1 5 5, .sp 2 5 5, .hat 2 6 6, .sp 3 9 9, .hat 3 5 5, .sp 4 5 5]⟩, -- R135 (pair 261, 262)
  ⟨false, 5, 1, [.sp 0 6 6, .hat 0 6 6, .sp 1 5 5, .sp 2 8 8, .sp 3 5 5, .sp 4 9 9, .hat 4 6 6]⟩, -- R137 (pair 265, 266)
  ⟨false, 5, 1, [.sp 0 9 9, .hat 0 5 5, .sp 1 5 5, .hat 1 6 6, .sp 2 8 8, .sp 3 5 5, .sp 4 6 6]⟩, -- R139 (pair 269, 270)
  ⟨false, 5, 2, [.sp 0 9 9, .sp 1 5 5, .hat 1 6 6, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .sp 4 6 6, .hat 4 7 9]⟩, -- R140 (pair 271, 272)
  ⟨false, 5, 2, [.sp 0 9 9, .sp 1 5 5, .hat 1 6 6, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .sp 4 6 6, .hat 4 6 6]⟩ -- R141 (pair 273, 274)
]

def schemasNeg5 : List RuleSchema := [
  ⟨false, 5, (-2), [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .sp 2 9 9, .hat 2 6 6, .sp 3 5 5, .hat 3 7 7, .sp 4 7 9, .hat 4 5 5]⟩, -- R002 (pair 2, 3)
  ⟨false, 5, (-2), [.sp 0 5 5, .sp 1 7 7, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .hat 3 7 7, .sp 4 7 9, .hat 4 5 5]⟩, -- R003 (pair 4, 5)
  ⟨false, 5, (-2), [.sp 0 5 5, .sp 1 8 8, .hat 1 6 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 9, .hat 4 5 5]⟩, -- R004 (pair 6, 7)
  ⟨false, 5, (-2), [.sp 0 5 5, .sp 1 8 8, .hat 1 7 9, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .hat 3 6 6, .sp 4 7 9, .hat 4 5 5]⟩, -- R005 (pair 8, 9)
  ⟨false, 5, (-2), [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .fan 1 0 5 5, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .hat 3 6 6, .sp 4 9 9, .hat 4 5 5]⟩, -- R134 (pair 259, 260)
  ⟨false, 5, (-1), [.sp 0 8 8, .sp 1 5 5, .sp 2 9 9, .hat 2 6 6, .sp 3 6 6, .hat 3 6 6, .sp 4 5 5]⟩, -- R136 (pair 263, 264)
  ⟨false, 5, (-1), [.sp 0 5 5, .sp 1 6 6, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .hat 3 6 6, .sp 4 8 8]⟩ -- R138 (pair 267, 268)
]

def schemasPos6 : List RuleSchema := [
  ⟨false, 6, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 6 6, .hat 3 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 6 6]⟩, -- R010 (pair 17, 18)
  ⟨false, 6, 2, [.sp 0 5 5, .sp 1 5 6, .sp 2 6 9]⟩, -- R011 (pair 19, 20)
  ⟨false, 6, 2, [.sp 0 5 6, .sp 1 5 6, .hat 1 5 5, .sp 2 6 9]⟩, -- R013 (pair 23, 24)
  ⟨false, 6, 2, [.sp 1 5 5, .sp 2 7 9]⟩, -- R014 (pair 25, 26)
  ⟨false, 6, 2, [.sp 2 6 9, .sp 3 6 6, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 6]⟩, -- R015 (pair 27, 28)
  ⟨false, 6, 2, [.sp 2 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 6]⟩, -- R016 (pair 29, 30)
  ⟨false, 6, 2, [.sp 2 7 9, .sp 3 6 6, .hat 3 5 5, .fan 3 0 5 6, .sp 4 6 6, .hat 4 6 6]⟩, -- R017 (pair 31, 32)
  ⟨false, 6, 2, [.sp 0 6 6, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 6 6]⟩, -- R018 (pair 33, 34)
  ⟨false, 6, 2, [.sp 0 6 9, .sp 2 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 8, .hat 4 6 6, .sp 5 6 6]⟩, -- R021 (pair 39, 40)
  ⟨false, 6, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .sp 2 9 9, .hat 2 6 6, .sp 3 6 6, .sp 4 9 9, .sp 5 5 5]⟩, -- R142 (pair 275, 276)
  ⟨false, 6, 1, [.sp 0 6 6, .hat 0 6 6, .fan 0 0 6 6, .sp 1 9 9, .hat 1 5 5, .sp 2 6 6, .hat 2 6 6, .fan 2 0 9 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 9, .sp 5 6 6]⟩ -- R144 (pair 279, 280)
]

def schemasNeg6 : List RuleSchema := [
  ⟨false, 6, (-2), [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 7 7, .sp 4 7 9, .hat 4 5 5, .sp 5 5 5]⟩, -- R012 (pair 21, 22)
  ⟨false, 6, (-2), [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .sp 2 8 8, .hat 2 7 7, .sp 3 5 5, .hat 3 6 6, .sp 4 7 9, .hat 4 5 5, .sp 5 6 9]⟩, -- R019 (pair 35, 36)
  ⟨false, 6, (-2), [.sp 0 6 6, .sp 1 6 6, .hat 1 6 9, .sp 2 7 7, .hat 2 7 7, .sp 3 5 5, .hat 3 7 7, .sp 4 7 9, .hat 4 5 5, .sp 5 5 5]⟩, -- R020 (pair 37, 38)
  ⟨false, 6, (-2), [.sp 0 6 9, .sp 1 6 6, .hat 1 6 9, .sp 2 7 7, .hat 2 7 7, .sp 3 5 5, .hat 3 6 6, .sp 4 7 9, .hat 4 5 5]⟩, -- R022 (pair 41, 42)
  ⟨false, 6, (-1), [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 9 9, .hat 2 5 5, .sp 3 6 6, .hat 3 6 6, .fan 3 0 9 9, .sp 4 5 5, .hat 4 5 5, .sp 5 7 9]⟩ -- R143 (pair 277, 278)
]

def schemasPos7 : List RuleSchema := [
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .sp 3 8 8, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .fan 3 2 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 8 9]⟩, -- R023 (pair 43, 44)
  ⟨true , 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .hat 4 5 5]⟩, -- R024 (achiral idx 45)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .hat 4 6 9, .sp 5 7 7, .sp 6 8 9]⟩, -- R025 (pair 46, 47)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 8 8, .sp 3 6 6, .sp 4 5 5, .hat 4 6 6, .sp 5 8 9, .sp 6 6 6]⟩, -- R026 (pair 48, 49)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 8 9, .sp 3 6 6, .hat 3 5 5, .fan 3 0 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 6 6, .sp 6 7 7]⟩, -- R027 (pair 50, 51)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 7, .hat 2 5 5, .sp 3 7 9, .sp 4 6 6, .sp 5 6 6, .sp 6 5 5]⟩, -- R028 (pair 52, 53)
  ⟨true , 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5]⟩, -- R029 (achiral idx 54)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .hat 4 7 9, .sp 5 7 7, .sp 6 6 6]⟩, -- R030 (pair 55, 56)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 6 9]⟩, -- R031 (pair 57, 58)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 6 6, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5, .sp 6 7 9]⟩, -- R032 (pair 59, 60)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 6 6, .sp 4 6 6, .sp 5 6 6, .sp 6 5 5]⟩, -- R033 (pair 61, 62)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 7 7, .fan 3 1 5 5, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5]⟩, -- R034 (pair 63, 64)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 8 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5]⟩, -- R035 (pair 65, 66)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 6 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 7 7, .hat 3 5 5, .fan 3 0 6 6, .fan 3 1 5 5, .sp 4 7 7, .hat 4 6 9, .sp 5 6 6, .sp 6 5 5]⟩, -- R036 (pair 67, 68)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 7 9, .sp 2 8 9, .sp 3 5 5, .sp 4 7 7, .hat 4 5 5, .sp 5 7 7, .sp 6 7 7]⟩, -- R038 (pair 71, 72)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 5 6, .sp 2 7 9]⟩, -- R039 (pair 73, 74)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 8 8, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .fan 3 2 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 9 9]⟩, -- R040 (pair 75, 76)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 6, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 9, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 9 9]⟩, -- R041 (pair 77, 78)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .hat 3 6 9, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 6, .sp 6 8 9]⟩, -- R042 (pair 79, 80)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 7 7, .hat 3 6 9, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 9 9]⟩, -- R043 (pair 81, 82)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 9, .fan 2 1 6 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 8 8, .sp 6 7 7]⟩, -- R044 (pair 83, 84)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .hat 3 7 9, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 5 5, .sp 6 8 9]⟩, -- R045 (pair 85, 86)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 7 7, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 5 5, .sp 6 9 9]⟩, -- R046 (pair 87, 88)
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 6, .fan 2 0 5 5, .fan 2 1 5 5, .sp 3 7 7, .hat 3 7 9, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 6, .sp 5 5 5, .sp 6 7 7]⟩, -- R047 (pair 89, 90)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 6, .sp 3 7 7, .hat 3 7 9, .fan 3 0 6 6, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 9 9]⟩, -- R048 (pair 91, 92)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 6, .sp 2 8 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 6 8, .sp 6 7 9]⟩, -- R049 (pair 93, 94)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .sp 2 7 7, .hat 2 5 5, .sp 3 6 9, .sp 5 5 5, .sp 6 6 6]⟩, -- R050 (pair 95, 96)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .sp 2 7 9, .sp 3 5 5, .sp 4 7 9, .sp 5 5 5, .sp 6 6 6]⟩, -- R051 (pair 97, 98)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .sp 2 7 9, .sp 3 6 6, .sp 4 6 6, .sp 5 5 5, .sp 6 5 5]⟩, -- R052 (pair 99, 100)
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 6, .fan 2 1 6 9, .sp 3 7 7, .fan 3 1 6 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R053 (pair 101, 102)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 8 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 7 7, .sp 6 5 5]⟩, -- R054 (pair 103, 104)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 8 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 9 9, .sp 6 5 5]⟩, -- R055 (pair 105, 106)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .sp 3 7 7, .hat 3 5 6, .fan 3 0 6 9, .fan 3 1 6 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R056 (pair 107, 108)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 6 9, .sp 3 7 7, .fan 3 1 6 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R057 (pair 109, 110)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 9, .sp 2 7 7, .hat 2 5 6, .fan 2 0 5 5, .fan 2 1 5 5, .sp 3 6 6, .hat 3 7 9, .fan 3 0 5 6, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 8 8]⟩, -- R058 (pair 111, 112)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .sp 2 7 7, .hat 2 6 9, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 9, .sp 5 5 5, .sp 6 6 6]⟩, -- R059 (pair 113, 114)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 7 9, .sp 2 8 9, .sp 3 7 7, .fan 3 0 5 5, .fan 3 1 6 6, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 5 5]⟩, -- R060 (pair 115, 116)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 7, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5]⟩, -- R061 (pair 117, 118)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 6, .sp 3 7 7, .hat 3 6 9, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 7 8]⟩, -- R062 (pair 119, 120)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 6 6, .hat 3 6 9, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 7 7]⟩, -- R063 (pair 121, 122)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 7 9]⟩, -- R064 (pair 123, 124)
  ⟨true , 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .sp 3 7 7, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 5 5, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R065 (achiral idx 125)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .fan 2 1 5 5, .sp 3 7 7, .hat 3 5 5, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 5 5, .hat 4 5 6, .sp 5 7 9, .sp 6 6 6]⟩, -- R066 (pair 126, 127)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .sp 3 6 6, .hat 3 7 9, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 8 8]⟩, -- R067 (pair 128, 129)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 9, .sp 3 6 6, .hat 3 7 9, .sp 4 6 6, .hat 4 6 9, .sp 5 5 5, .sp 6 6 6]⟩, -- R068 (pair 130, 131)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 6, .sp 3 6 6, .hat 3 6 9, .fan 3 0 5 6, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 7 7]⟩, -- R069 (pair 132, 133)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .fan 1 1 6 9, .sp 2 7 7, .hat 2 6 9, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 8 8]⟩, -- R070 (pair 134, 135)
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 7 9, .sp 2 7 7, .sp 3 6 6, .hat 3 5 5, .sp 4 6 6, .sp 5 6 6, .sp 6 5 5]⟩, -- R071 (pair 136, 137)
  ⟨false, 7, 2, [.sp 0 5 6, .sp 1 5 6, .sp 2 7 9, .sp 6 5 5]⟩, -- R072 (pair 138, 139)
  ⟨false, 7, 2, [.sp 0 5 6, .sp 1 6 6, .sp 2 7 7, .hat 2 5 5, .sp 3 6 9, .sp 5 5 5, .sp 6 5 5]⟩, -- R073 (pair 140, 141)
  ⟨false, 7, 2, [.sp 0 5 6, .sp 1 7 7, .hat 1 5 5, .sp 2 7 7, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 9]⟩, -- R074 (pair 142, 143)
  ⟨false, 7, 2, [.sp 1 6 9, .sp 2 7 7, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5]⟩, -- R075 (pair 144, 145)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 6 9]⟩, -- R076 (pair 146, 147)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 8 9, .hat 2 5 5, .sp 3 6 9, .sp 4 6 6, .sp 5 6 6, .sp 6 5 5]⟩, -- R077 (pair 148, 149)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 9 9, .sp 3 6 6, .hat 3 6 9, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 7 7]⟩, -- R078 (pair 150, 151)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 6, .sp 5 7 7, .sp 6 7 7]⟩, -- R079 (pair 152, 153)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 9, .fan 2 1 6 9, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 6, .sp 5 5 5, .sp 6 8 9]⟩, -- R080 (pair 154, 155)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 9, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 7 7, .sp 6 7 7]⟩, -- R081 (pair 156, 157)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 9, .fan 2 1 6 9, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 6, .sp 5 5 5, .sp 6 7 7]⟩, -- R082 (pair 158, 159)
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 5 5, .sp 4 7 7, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R083 (pair 160, 161)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 5 5, .sp 4 7 7, .hat 4 5 6, .sp 5 6 6, .sp 6 7 7]⟩, -- R084 (pair 162, 163)
  ⟨true , 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R085 (achiral idx 164)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 5 5, .sp 6 7 8]⟩, -- R086 (pair 165, 166)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 8 8, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .fan 3 2 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 8 9]⟩, -- R087 (pair 167, 168)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .fan 3 0 6 9, .fan 3 1 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 5 5, .sp 6 8 8]⟩, -- R088 (pair 169, 170)
  ⟨true , 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 6, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 6, .sp 5 7 7, .sp 6 7 7]⟩, -- R089 (achiral idx 171)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .fan 3 1 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 6 6, .sp 6 6 6]⟩, -- R090 (pair 172, 173)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .fan 3 1 6 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 6 6]⟩, -- R091 (pair 174, 175)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .sp 3 6 6, .hat 3 6 9, .fan 3 0 6 6, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 7 7]⟩, -- R092 (pair 176, 177)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .fan 2 1 6 9, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 7 7]⟩, -- R093 (pair 178, 179)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 6 6, .hat 3 5 5, .sp 4 6 6, .hat 4 7 9, .sp 5 6 6, .sp 6 5 5]⟩, -- R094 (pair 180, 181)
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 6 6, .hat 1 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .sp 3 7 7, .fan 3 0 6 9, .fan 3 1 6 6, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 6 6]⟩, -- R095 (pair 182, 183)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .fan 2 1 6 9, .sp 3 7 7, .hat 3 7 9, .fan 3 0 5 5, .fan 3 1 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 6 6]⟩, -- R096 (pair 184, 185)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 5 5, .sp 3 7 7, .hat 3 6 9, .fan 3 0 5 5, .fan 3 1 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5, .sp 6 6 6]⟩, -- R097 (pair 186, 187)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 7 9, .fan 1 0 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 7, .hat 4 5 5, .sp 5 6 6, .sp 6 7 7]⟩, -- R098 (pair 188, 189)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 7 9, .fan 1 0 6 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 7, .hat 4 6 9, .sp 5 5 5, .sp 6 6 6]⟩, -- R099 (pair 190, 191)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 9, .fan 2 0 5 5, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 7, .hat 4 6 9, .sp 5 6 6, .sp 6 5 5]⟩, -- R100 (pair 192, 193)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 7 7, .sp 2 7 7, .hat 2 6 9, .fan 2 1 6 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 7, .hat 4 6 6, .sp 5 5 5, .sp 6 6 6]⟩, -- R101 (pair 194, 195)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 7 7, .hat 1 6 6, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 5 5, .hat 3 6 6, .sp 4 7 7, .hat 4 6 6, .sp 5 7 7, .sp 6 5 5]⟩, -- R102 (pair 196, 197)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 7 7, .hat 1 6 6, .fan 1 0 5 5, .fan 1 1 6 9, .sp 2 7 7, .hat 2 6 9, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 5 5, .hat 3 5 5, .sp 4 8 8, .hat 4 5 5, .sp 5 5 5, .sp 6 6 6]⟩, -- R103 (pair 198, 199)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 8 8, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 5 5, .fan 1 2 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 1 5 5, .sp 3 5 5, .hat 3 5 5, .sp 4 7 9, .sp 5 7 9, .sp 6 5 5]⟩, -- R104 (pair 200, 201)
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 8 8, .hat 1 5 5, .fan 1 0 5 5, .fan 1 1 5 5, .fan 1 2 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 1 5 5, .sp 3 5 5, .hat 3 6 6, .sp 4 7 7, .hat 4 6 6, .sp 5 7 7, .sp 6 5 5]⟩, -- R105 (pair 202, 203)
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 5 5, .hat 1 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .sp 4 7 7, .hat 4 7 9, .sp 5 6 6, .sp 6 5 5]⟩, -- R106 (pair 204, 205)
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 5 5, .hat 1 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .hat 3 5 5, .fan 3 0 5 5, .fan 3 1 7 9, .sp 4 7 7, .hat 4 6 6, .sp 5 5 5, .sp 6 5 5]⟩, -- R107 (pair 206, 207)
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 6 6, .hat 1 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 9, .sp 5 5 5, .sp 6 5 5]⟩, -- R108 (pair 208, 209)
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 6 6, .hat 1 6 9, .fan 1 0 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 8 8, .hat 4 5 5, .sp 5 5 5, .sp 6 7 7]⟩, -- R109 (pair 210, 211)
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 6 6, .hat 1 7 9, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 8 8, .hat 4 5 5, .sp 5 5 5, .sp 6 6 6]⟩ -- R110 (pair 212, 213)
]

def schemasNeg7 : List RuleSchema := [
  ⟨false, 7, (-2), [.sp 0 5 5, .sp 1 5 5, .hat 1 7 9, .sp 2 7 7, .hat 2 7 7, .sp 3 6 6, .hat 3 6 6, .sp 4 5 5, .hat 4 5 6, .sp 5 5 5, .sp 6 7 9]⟩ -- R037 (pair 69, 70)
]

def schemasPos8 : List RuleSchema := [
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 6, .sp 3 8 9, .hat 3 6 6, .sp 4 5 5, .sp 5 5 5, .sp 6 6 6, .sp 7 7 8]⟩, -- R111 (pair 214, 215)
  ⟨true , 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .hat 4 5 5, .sp 5 6 9, .sp 7 6 9]⟩, -- R112 (achiral idx 216)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .hat 4 6 9, .sp 5 6 9, .sp 7 6 9]⟩, -- R113 (pair 217, 218)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 6 5 5, .sp 7 5 5]⟩, -- R114 (pair 219, 220)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 8 9, .sp 3 7 7, .hat 3 6 6, .fan 3 0 6 6, .fan 3 1 5 5, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5, .sp 6 5 5, .sp 7 7 9]⟩, -- R115 (pair 221, 222)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .hat 1 5 5, .sp 2 9 9, .sp 3 6 6, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5, .sp 6 8 9, .sp 7 7 7]⟩, -- R116 (pair 223, 224)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 5 5, .sp 5 5 5]⟩, -- R117 (pair 225, 226)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 7 9, .sp 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 5 5]⟩, -- R118 (pair 227, 228)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 8 8, .hat 2 6 9, .fan 2 2 6 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 9, .sp 6 6 7, .sp 7 5 5]⟩, -- R119 (pair 229, 230)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 5 5, .sp 2 9 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 9, .sp 6 6 7, .sp 7 5 5]⟩, -- R120 (pair 231, 232)
  ⟨false, 8, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .sp 2 7 7, .hat 2 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 6, .sp 5 6 6, .sp 6 7 7, .sp 7 6 6]⟩, -- R121 (pair 233, 234)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 6 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .hat 3 6 6, .fan 3 0 6 6, .fan 3 1 5 5, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5, .sp 6 7 9, .sp 7 6 6]⟩, -- R122 (pair 235, 236)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 6 6, .sp 2 7 7, .hat 2 5 5, .sp 3 7 9, .sp 4 6 6, .sp 5 5 5, .sp 6 5 5, .sp 7 5 5]⟩, -- R123 (pair 237, 238)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 6 6, .hat 3 6 9, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 6 6, .sp 7 5 5]⟩, -- R124 (pair 239, 240)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 5 5, .sp 7 6 6]⟩, -- R125 (pair 241, 242)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .hat 3 6 6, .fan 3 0 6 6, .fan 3 1 5 5, .sp 4 5 5, .hat 4 6 6, .sp 5 5 5, .sp 6 7 9, .sp 7 5 5]⟩, -- R126 (pair 243, 244)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 5 5, .fan 1 0 6 9, .fan 1 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 6, .sp 3 5 5, .hat 3 6 9, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 5 5, .sp 7 7 7]⟩, -- R127 (pair 245, 246)
  ⟨false, 8, 2, [.sp 0 5 5, .sp 1 7 7, .hat 1 6 9, .fan 1 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 5 5, .sp 3 5 5, .hat 3 5 5, .sp 4 7 7, .hat 4 6 6, .sp 5 5 5, .sp 6 5 5, .sp 7 7 7]⟩, -- R128 (pair 247, 248)
  ⟨false, 8, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 5 5, .sp 7 6 6]⟩, -- R129 (pair 249, 250)
  ⟨false, 8, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 7 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 6 6, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 5 5, .sp 7 5 5]⟩, -- R130 (pair 251, 252)
  ⟨false, 8, 2, [.sp 0 6 6, .sp 1 5 5, .hat 1 5 5, .sp 2 9 9, .hat 2 5 5, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 6 6, .sp 5 6 6, .sp 6 5 5, .sp 7 5 5]⟩, -- R131 (pair 253, 254)
  ⟨false, 8, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 6 6, .hat 3 5 5, .sp 4 6 6, .hat 4 6 9, .sp 5 5 5, .sp 6 6 6, .sp 7 5 5]⟩, -- R132 (pair 255, 256)
  ⟨false, 8, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 5 5, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 6 9, .sp 3 7 7, .sp 4 6 6, .hat 4 5 6, .sp 5 5 5, .sp 6 6 6, .sp 7 5 5]⟩ -- R133 (pair 257, 258)
]

def schemas144 : List RuleSchema :=
  schemasPos5 ++ schemasNeg5 ++ schemasPos6 ++ schemasNeg6 ++ schemasPos7 ++ schemasNeg7 ++ schemasPos8

def rulesPos5 : List Part3B := (expandSchemas schemasPos5).toList
def rulesNeg5 : List Part3B := (expandSchemas schemasNeg5).toList
def rulesPos6 : List Part3B := (expandSchemas schemasPos6).toList
def rulesNeg6 : List Part3B := (expandSchemas schemasNeg6).toList
def rulesPos7 : List Part3B := (expandSchemas schemasPos7).toList
def rulesNeg7 : List Part3B := (expandSchemas schemasNeg7).toList
def rulesPos8 : List Part3B := (expandSchemas schemasPos8).toList

def rulesPosAt : Nat → List Part3B
  | 5 => rulesPos5 | 6 => rulesPos6 | 7 => rulesPos7 | 8 => rulesPos8 | _ => []

def rulesNegAt : Nat → List Part3B
  | 5 => rulesNeg5 | 6 => rulesNeg6 | 7 => rulesNeg7 | _ => []

def rules281 : Array Part3B := expandSchemas schemas144
def mirrorPerm281 : Array Nat := mirrorPermOfSchemas schemas144

theorem rules281_toList_eq_buckets :
    rules281.toList = rulesPos5 ++ rulesNeg5 ++ rulesPos6 ++ rulesNeg6 ++ rulesPos7 ++ rulesNeg7 ++ rulesPos8 := by
  simp only [rules281, schemas144, rulesPos5, rulesNeg5, rulesPos6, rulesNeg6, rulesPos7, rulesNeg7, rulesPos8,
    expandSchemas, List.flatMap_append, List.append_assoc]

def checkMirrorInv281 : Bool :=
  (rules281.size == 281) &&
  (mirrorPerm281.size == 281) &&
  (List.range 281).all fun i =>
    let j := mirrorPerm281.getD i 999
    decide (j < 281) &&
    (mirrorPerm281.getD j 999 == i) &&
    (mirrorPart3B (rules281.getD i default) == rules281.getD j default)

def checkRulesValid281 : Bool :=
  (rules281.size == 281) &&
  (List.range 281).all fun i => validRulePure (rules281.getD i default)

def rangeIsFullFast (r : Range) : Bool := Nat.beq r.lo 5 && Nat.beq r.hi 9

def ruleNoR2 (p : Part3B) : Bool :=
  (List.range p.nU).all fun j =>
    let sj := (p.nU - 2 + j) % p.nU
    let sb := p.subsU.getD j default
    (!Nat.ble 3 sj || !Nat.ble (sj + 2) p.nU || rangeIsFullFast sb.hat) &&
    (!Nat.ble 2 sj || !Nat.ble (sj + 2) p.nU || sb.fans.toList.all rangeIsFullFast)

def checkRulesNegNoR2 : Bool :=
  rules281.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules281_size_ok : rules281.size = 281 := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm281_ok : checkMirrorInv281 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules281_valid_ok : checkRulesValid281 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules281_neg_noR2_ok : checkRulesNegNoR2 = true := by decide +kernel

/-! ## Closed-Form Exact 5-Gram Karp Ceiling (`cp5Nat281 ≤ 12` at `scale = 20`) -/

def cp5Nat281 (a b c dd e : Nat) : Nat :=
  let beta5 (x : Nat) : Nat := if Nat.beq x 0 then 4 else if Nat.beq x 1 then 2 else 0
  let beta6 (x : Nat) : Nat := if Nat.beq x 0 then 6 else if Nat.beq x 1 then 4 else 0
  if Nat.beq c 0 then 4 + beta5 b + beta5 dd
  else if Nat.beq c 1 then beta6 b + beta6 dd
  else if Nat.beq c 2 then
    if Nat.ble b 1 && Nat.ble dd 1 then beta6 b + beta6 dd
    else if (Nat.ble b 1 && Nat.beq dd 2) || (Nat.ble dd 1 && Nat.beq b 2) then 6
    else if Nat.ble b 1 || Nat.ble dd 1 then 4
    else 0
  else if Nat.beq c 3 then
    if Nat.beq b 0 && Nat.beq dd 0 then 8
    else if (Nat.beq b 0 && Nat.beq dd 1) || (Nat.beq b 1 && Nat.beq dd 0) then 2
    else if (Nat.beq b 0 && Nat.beq dd 2 && Nat.beq e 1) ||
            (Nat.beq b 2 && Nat.beq dd 0 && Nat.beq a 1) then 2
    else 0
  else 0

theorem cp5Nat281_le_12 (a b c dd e : Nat) : cp5Nat281 a b c dd e ≤ 12 := by
  unfold cp5Nat281
  dsimp only
  split <;> try omega
  all_goals repeat (first | split | omega)

/-- Analytic tail elimination for ALL `d ≥ 15`: `20*(6-d) + 12*d = 120 - 8*d ≤ 0`. -/
theorem tail_eliminates_deg_ge_15 (d : Nat) (hd : 15 ≤ d) (net : Int)
    (hnet : net ≤ (12 : Int) * (d : Int)) :
    20 * (6 - (d : Int)) + net ≤ 0 := by omega

end Route1Proto586
