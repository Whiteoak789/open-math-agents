import FormalConjectures.Wikipedia.Irrational
import Mathlib

-- Reduction Irrational.irrational_pi_to_pi.R3 of Irrational.irrational_pi_to_pi
-- Credit: @Zauberio

/-!
# Integer-Denominator Separation Form (`q * π^π ≠ p`) for Irrationality of `π ^ π`
-/

namespace OMA.R_Irrational_irrational_pi_to_pi_R3

open Real

/-- No integer pair `(p, q)` with `0 < q` satisfies `q * (π ^ π) = p`. -/
def H1 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) * (Real.pi ^ Real.pi) ≠ (p : ℝ)

/-- Integer-denominator non-vanishing implies irrationality over `ℝ`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) * x ≠ (p : ℝ)) → Irrational x

theorem main : H1 → H2 → type_of% @Irrational.irrational_pi_to_pi :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_pi_to_pi_R3
