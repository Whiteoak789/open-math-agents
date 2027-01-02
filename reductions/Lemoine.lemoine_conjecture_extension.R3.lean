import FormalConjectures.Wikipedia.Lemoine
import Mathlib

-- Reduction Lemoine.lemoine_conjecture_extension.R3 of Lemoine.lemoine_conjecture_extension
-- Credit: @Zauberio

/-!
# Parameterized Odd Form (`n = 2k + 11`) Plus Verified Base Case `n = 9` for Lemoine's Extension
-/

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R3

open Lemoine

/-- Lemoine extension parameterized over `n = 2 * k + 11` for all `k : ℕ`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ p q r s a b : ℕ, OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
    p + 2 * q = 2 * k + 11 ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

/-- Explicit witness at `n = 9` (`p=3, q=3, r=3, s=5, a=3, b=2`) and odd parameterization above `8`. -/
def H2 : Prop :=
  (∃ p q r s a b : ℕ, OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
    p + 2 * q = 9 ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s) ∧
  (∀ n : ℕ, 8 < n → Odd n → n = 9 ∨ ∃ k : ℕ, n = 2 * k + 11)

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture_extension := by
  rintro h1 ⟨h9, hpar⟩ n hn hodd
  rcases hpar n hn hodd with rfl | ⟨k, rfl⟩
  · exact h9
  · exact h1 k

end OMA.R_Lemoine_lemoine_conjecture_extension_R3
