import FormalConjectures.GreensOpenProblems.«9»
import Mathlib

-- Reduction Green9.green_9_iii.R2 of Green9.green_9_iii
-- Credit: @Zauberio

/-!
# Unit-Fraction Power-Saving Form (`1 - 1 / (k + 1)`) of Green Problem #9(iii)
-/

namespace OMA.R_Green9_green_9_iii_R2

open Green9 Filter

/-- Existence of a unit-fraction saving `c = 1 / (k + 1)` in `r_4(𝔽₅^n) ≪ (5^n)^(1 - c)`. -/
def H1 : Prop :=
  ∃ k : ℕ, (fun (n : ℕ) ↦ ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ))
    ≪ fun (n : ℕ) ↦ ((5 : ℝ) ^ n) ^ (1 - 1 / ((k : ℝ) + 1))

/-- Positivity of unit fractions `0 < 1 / (k + 1)` over `ℝ`. -/
def H2 : Prop :=
  ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → type_of% @Green9.green_9_iii := by
  rintro ⟨k, hk⟩ hpos
  exact ⟨1 / ((k : ℝ) + 1), hpos k, hk⟩

end OMA.R_Green9_green_9_iii_R2
