import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture
import Mathlib

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R3 of MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval
-- Credit: @Zauberio

/-!
# Countable Unit-Fraction (`1 / (k + 1)`) Convergence Form of General-Interval Montgomery Pair Correlation
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R3

open MontgomeryPairCorrelationConjecture
open scoped Classical

/-- Countable `1 / (k + 1)`-tolerance convergence form of Montgomery pair correlation on any `[α, β]`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ (α β : ℝ), α ≤ β → ∀ k : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    |(zetaPairCorrelationCount T α β : ℝ) / ((T / (2 * Real.pi)) * Real.log T) -
      ((∫ u in α..β, guePairKernel u) + if (0 : ℝ) ∈ Set.Icc α β then 1 else 0)| ≤ 1 / ((k : ℝ) + 1)

/-- Archimedean unit-fraction convergence bridge over `ℝ` to `Filter.Tendsto`. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ),
    (∀ k : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀, |f T - L| ≤ 1 / ((k : ℝ) + 1)) →
    Filter.Tendsto f Filter.atTop (nhds L)

theorem main : H1 → H2 → type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval :=
  fun h1 h2 hRH α β hαβ => h2 _ _ (h1 hRH α β hαβ)

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R3
