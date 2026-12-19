namespace K6ConstantPfaffianSplittingAndAllGenusLaw

def ghost6Num (a b : Int) : Int :=
  11520 * a * (a - 2 * b) * (a - b) * (a + b) * (a + 2 * b) * (a + 3 * b)

def ghost42Num (a b : Int) : Int :=
  107520 * a * (a - 2 * b) * (a + b) * (a + 2 * b) * (a + 3 * b) * (a + 4 * b)

def ghost222Num (a b : Int) : Int :=
  663552 * a * (a - 2 * b) * (a + 2 * b) * (a + 3 * b) * (a + 4 * b) * (a + 5 * b)

def Statement : Prop :=
  (1 * 3 + 5 * 1 + 9 * 5 + 16 * 2 + 10 * 1 + 5 * 5 + 5 * 2 = 130 ∧
   (1 * 2 + 5 * 1 + 9 * 4 + 16 * 2 + 10 * 1 + 5 * 4 + 5 * 2 = 115) ∧
   (1 * 1 + 9 * 1 + 5 * 1 = 15)) ∧
  (∀ a b : Int, 0 < a → 0 < b → a < b →
    0 < ghost6Num a b ∧ ghost42Num a b < 0 ∧ ghost222Num a b < 0) ∧
  (∀ a b : Int, 0 < a → 0 < b → b < a → a < 2 * b →
    ghost6Num a b < 0 ∧ ghost42Num a b < 0 ∧ ghost222Num a b < 0) ∧
  (∀ a b : Int, 0 < a → 0 < b → 2 * b < a →
    0 < ghost6Num a b ∧ 0 < ghost42Num a b ∧ 0 < ghost222Num a b) ∧
  (∀ b : Int,
    ghost6Num b b = 0 ∧ ghost6Num (2 * b) b = 0 ∧ ghost42Num (2 * b) b = 0 ∧ ghost222Num (2 * b) b = 0) ∧
  (∀ (n m F p f4 p4 S5 P_ex g : Int),
    n - m + F = 2 → 2 * m = 3 * F + f4 + S5 → m = 3 * p - p4 + P_ex → n - p = 2 * g →
    6 * (g - 1) = P_ex + (f4 - p4) + S5)

end K6ConstantPfaffianSplittingAndAllGenusLaw
