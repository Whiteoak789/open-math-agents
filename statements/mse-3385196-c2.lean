-- corrects: mse-3385196
import Mathlib

/-!
# Four radical inequalities for gcd similarities

Source: https://math.stackexchange.com/questions/3385196

Use the four numerical conjectures at the end of the question, with ε = 1
and K = 2. Divide the inputs by their gcd and order them as a ≤ b.
The normalized inverse similarities are a, b, a+b and a+b−1. For each
three-element choice, the post requires pairwise coprimality before testing
the strict inequality. The preliminary Kulczynski example is unrelated.

A direct check of normalized inputs 1 ≤ a ≤ b ≤ 1000 found no exception.
The statement has no finite search bound.
-/

namespace OMA.S_mse_3385196_c2

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def testTriple (x y z : ℕ) : Prop :=
  Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    max x (max y z) < 2 * rad (x * y * z) ^ 2

theorem main :
    ∀ a b : ℕ, 0 < a → a ≤ b → Nat.Coprime a b →
      testTriple a b (a + b) ∧
      testTriple a b (a + b - 1) ∧
      testTriple b (a + b) (a + b - 1) ∧
      testTriple a (a + b) (a + b - 1) := by sorry

end OMA.S_mse_3385196_c2
