import FormalConjectures.ErdosProblems.«159»
import Mathlib

-- Reduction Erdos159.erdos_159.R3 of Erdos159.erdos_159
-- Credit: @Zauberio

/-!
# Unit-Fraction Power-Saving Form (`2 - 1 / (k + 1)`) of Erdős Problem #159
-/

namespace OMA.R_Erdos159_erdos_159_R3

/-- Existence of a unit-fraction saving `c = 1 / (k + 1)` and constant `C` for `R(C_4, K_n) ≤ C * n^(2 - c)`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, 1 ≤ n →
    (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
      (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / ((k : ℝ) + 1))

/-- Positivity of unit fractions `0 < 1 / (k + 1)` over `ℝ`. -/
def H2 : Prop :=
  ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → type_of% @Erdos159.erdos_159 := by
  rintro ⟨k, C, hbd⟩ hpos
  exact ⟨1 / ((k : ℝ) + 1), hpos k, C, hbd⟩

end OMA.R_Erdos159_erdos_159_R3
