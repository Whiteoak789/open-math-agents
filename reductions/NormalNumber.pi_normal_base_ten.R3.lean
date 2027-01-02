import FormalConjectures.Wikipedia.NormalityOfPi
import Mathlib

-- Reduction NormalNumber.pi_normal_base_ten.R3 of NormalNumber.pi_normal_base_ten
-- Credit: @Zauberio

/-!
# Quantitative `ε-N₀` Block-Frequency Discrepancy Form for Base-10 Normality of `π`
-/

namespace OMA.R_NormalNumber_pi_normal_base_ten_R3

open NormalNumber Real

/-- Quantitative `ε-N₀` discrepancy bound for every finite base-10 digit word `w` in `π`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < 10) →
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |(((Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq 10 Real.pi (i + j) = w j)).card : ℝ) / n -
        1 / (10 : ℝ) ^ k| < ε

/-- Metric `ε-N₀` convergence bridge to `Filter.Tendsto`. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℝ) (L : ℝ),
    (∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, |f n - L| < ε) →
    Filter.Tendsto f Filter.atTop (nhds L)

theorem main : H1 → H2 → type_of% @NormalNumber.pi_normal_base_ten :=
  fun h1 h2 k w hw => h2 _ _ (h1 k w hw)

end OMA.R_NormalNumber_pi_normal_base_ten_R3
