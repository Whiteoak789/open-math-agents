import FormalConjectures.GreensOpenProblems.«87»
import Mathlib

-- Reduction Green87.green_87.decreasing.R3 of Green87.green_87.decreasing
-- Credit: @Zauberio

/-!
# Positive Step-Gap Form (`∀ k, 0 < p k - p (k + 1)`) of Green Problem #87
-/

namespace OMA.R_Green87_green_87_decreasing_R3

open Filter
open scoped Topology

/-- The limiting probability sequence `p : ℕ → ℝ` has strictly positive adjacent gaps `p k - p (k + 1) > 0`. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    ∀ k : ℕ, 0 < p k - p (k + 1)

/-- Strictly positive adjacent differences `0 < p k - p (k + 1)` imply `StrictAnti p`. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k : ℕ, 0 < p k - p (k + 1)) → StrictAnti p

theorem main : H1 → H2 → type_of% @Green87.green_87.decreasing :=
  fun h1 h2 p hp => h2 p (h1 p hp)

end OMA.R_Green87_green_87_decreasing_R3
