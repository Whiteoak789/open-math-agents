import FormalConjectures.Wikipedia.Irrational
import Mathlib

-- Reduction Irrational.irrational_e_times_pi.R3 of Irrational.irrational_e_times_pi
-- Credit: @Zauberio

/-!
# Integer-Denominator Separation Form (`q * (e * π) ≠ p`) for Irrationality of `e * π`
-/

namespace OMA.R_Irrational_irrational_e_times_pi_R3

open Real

/-- No integer pair `(p, q)` with `0 < q` satisfies `q * (e * π) = p`. -/
def H1 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) * (Real.exp 1 * Real.pi) ≠ (p : ℝ)

/-- Integer-denominator separation implies irrationality over `ℝ`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) * x ≠ (p : ℝ)) → Irrational x

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_times_pi :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_e_times_pi_R3
