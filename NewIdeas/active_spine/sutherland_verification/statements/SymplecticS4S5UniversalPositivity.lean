namespace SymplecticS4S5UniversalPositivity

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * powInt x k

def homogPolyDeg4 (c0 c1 c2 c3 c4 p q : Int) : Int :=
  c0 * powInt q 4 + c1 * p * powInt q 3 + c2 * powInt p 2 * powInt q 2
    + c3 * powInt p 3 * q + c4 * powInt p 4

def homogPolyDeg5 (c0 c1 c2 c3 c4 c5 p q : Int) : Int :=
  c0 * powInt q 5 + c1 * p * powInt q 4 + c2 * powInt p 2 * powInt q 3
    + c3 * powInt p 3 * powInt q 2 + c4 * powInt p 4 * q + c5 * powInt p 5

def homogPolyDeg8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 p q : Int) : Int :=
  c0 * powInt q 8 + c1 * p * powInt q 7 + c2 * powInt p 2 * powInt q 6
    + c3 * powInt p 3 * powInt q 5 + c4 * powInt p 4 * powInt q 4
    + c5 * powInt p 5 * powInt q 3 + c6 * powInt p 6 * powInt q 2
    + c7 * powInt p 7 * q + c8 * powInt p 8

def homogPolyDeg10 (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 p q : Int) : Int :=
  c1 * p * powInt q 9 + c2 * powInt p 2 * powInt q 8 + c3 * powInt p 3 * powInt q 7
    + c4 * powInt p 4 * powInt q 6 + c5 * powInt p 5 * powInt q 5
    + c6 * powInt p 6 * powInt q 4 + c7 * powInt p 7 * powInt q 3
    + c8 * powInt p 8 * powInt q 2 + c9 * powInt p 9 * q + c10 * powInt p 10

def homogPolyDeg15 (c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 p q : Int) : Int :=
  c2 * powInt p 2 * powInt q 13 + c3 * powInt p 3 * powInt q 12
    + c4 * powInt p 4 * powInt q 11 + c5 * powInt p 5 * powInt q 10
    + c6 * powInt p 6 * powInt q 9 + c7 * powInt p 7 * powInt q 8
    + c8 * powInt p 8 * powInt q 7 + c9 * powInt p 9 * powInt q 6
    + c10 * powInt p 10 * powInt q 5 + c11 * powInt p 11 * powInt q 4
    + c12 * powInt p 12 * powInt q 3 + c13 * powInt p 13 * powInt q 2
    + c14 * powInt p 14 * q + c15 * powInt p 15

def k4BlockAHomog (p q : Int) : Int × Int × Int :=
  (homogPolyDeg4 720 960 492 120 12 p q,
   homogPolyDeg4 (-1440) (-1776) (-720) (-96) 0 p q,
   homogPolyDeg8 0 414720 1292544 1635840 1099584 426240 95616 11520 576 p q)

def k4BlockBHomog (p q : Int) : Int × Int × Int :=
  (homogPolyDeg4 576 1200 840 240 24 p q,
   homogPolyDeg4 (-2304) (-2496) (-864) (-96) 0 p q,
   homogPolyDeg8 0 6635520 15704064 15639552 8497152 2721024 513792 52992 2304 p q)

def k4BlockCHomog (p q : Int) : Int × Int × Int :=
  (homogPolyDeg4 192 400 280 80 8 p q,
   homogPolyDeg4 (-768) (-832) (-288) (-32) 0 p q,
   homogPolyDeg8 0 737280 1744896 1737728 944128 302336 57088 5888 256 p q)

def k5GT3x3MinorsHomog (p q : Int) : Int × Int × Int × Int × Int × Int :=
  (homogPolyDeg5 11520 18240 11712 3888 672 48 p q,
   homogPolyDeg10 106168320 383975424 590856192 511561728 276037632 96629760 22007808 3151872 258048 9216 p q,
   homogPolyDeg15 3669177139200 17673203220480 38199191666688 49218529001472 42278744752128 25614197194752 11275910774784 3656159133696 873998843904 152250679296 18798870528 1558904832 77856768 1769472 p q,
   homogPolyDeg5 (-23040) (-34176) (-18624) (-4416) (-384) 0 p q,
   homogPolyDeg5 (-23040) (-29568) (-13632) (-2688) (-192) 0 p q,
   homogPolyDeg10 53084160 178716672 250748928 193093632 89745408 25878528 4534272 442368 18432 0 p q)

def k5GT1x1Homog (p q : Int) : Int :=
  homogPolyDeg5 0 19200 24640 11360 2240 160 p q

def k6WeylHookHomog (p q : Int) : Int :=
  11520 * (p * (p - q) * (p - 2 * q) * (p + q) * (p + 2 * q) * (p + 3 * q))

def Statement : Prop :=
  (∀ (p q y1 y2 y3 y4 y5 y6 : Int), 0 < p → 0 < q →
    (y1 ≠ 0 ∨ y2 ≠ 0 ∨ y3 ≠ 0 ∨ y4 ≠ 0 ∨ y5 ≠ 0 ∨ y6 ≠ 0) →
    let (aA, bA, dA) := k4BlockAHomog p q
    let (aB, bB, dB) := k4BlockBHomog p q
    let (aC, bC, dC) := k4BlockCHomog p q
    0 < ((aA * y1 + bA * y2) * (aA * y1 + bA * y2) + dA * (y2 * y2)) * (aB * aC)
      + ((aB * y3 + bB * y4) * (aB * y3 + bB * y4) + dB * (y4 * y4)) * (aA * aC)
      + ((aC * y5 + bC * y6) * (aC * y5 + bC * y6) + dC * (y6 * y6)) * (aA * aB)) ∧
  (∀ (p q z1 z2 z3 w : Int), 0 < p → 0 < q → (z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) → w ≠ 0 →
    let (d1, d2, d3, b01, b02, c12) := k5GT3x3MinorsHomog p q
    0 < d2 * ((d1 * z1 + b01 * z2 + b02 * z3) * (d1 * z1 + b01 * z2 + b02 * z3))
        + (d2 * z2 + c12 * z3) * (d2 * z2 + c12 * z3)
        + (d1 * d3) * (z3 * z3) ∧
    0 < k5GT1x1Homog p q * (w * w)) ∧
  (k6WeylHookHomog 1 2 > 0 ∧ k6WeylHookHomog 1 1 = 0 ∧ k6WeylHookHomog 3 2 < 0 ∧
   k6WeylHookHomog 2 1 = 0 ∧ (∀ p q : Int, 0 < q → 2 * q < p → 0 < k6WeylHookHomog p q)) ∧
  (∀ (vt et ft sumDeg : Int),
    vt - et + ft = 2 → 3 * ft = 2 * et → sumDeg = 2 * et →
    6 * vt - sumDeg = 12 ∧ ¬ (6 * vt ≤ sumDeg))

end SymplecticS4S5UniversalPositivity
