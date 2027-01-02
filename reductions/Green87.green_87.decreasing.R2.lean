import FormalConjectures.GreensOpenProblems.«87»
import Mathlib

-- Reduction Green87.green_87.decreasing.R2 of Green87.green_87.decreasing
-- Credit: @Zauberio

/-!
# Stepwise Adjacent-Decrease Form (`∀ k, p (k + 1) < p k`) of Green Problem #87
-/

namespace OMA.R_Green87_green_87_decreasing_R2

open Filter
open scoped Topology

/-- The limiting probability sequence `p : ℕ → ℝ` decreases at every step `p (k + 1) < p k`. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    ∀ k : ℕ, p (k + 1) < p k

/-- Adjacent-step strict decrease `∀ k, p (k + 1) < p k` implies `StrictAnti p`. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k : ℕ, p (k + 1) < p k) → StrictAnti p

theorem main : H1 → H2 → type_of% @Green87.green_87.decreasing :=
  fun h1 h2 p hp => h2 p (h1 p hp)

end OMA.R_Green87_green_87_decreasing_R2
