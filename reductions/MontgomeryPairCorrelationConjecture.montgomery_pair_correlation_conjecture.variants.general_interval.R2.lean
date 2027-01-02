import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture
import Mathlib

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R2 of MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval
-- Credit: @Zauberio

/-!
# Quantitative `ε-T₀` Metric Convergence Form of General-Interval Montgomery Pair Correlation
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R2

open MontgomeryPairCorrelationConjecture
open scoped Classical

/-- Quantitative `ε-T₀` convergence form of Montgomery pair correlation on any `[α, β]`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ (α β : ℝ), α ≤ β → ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
    |(zetaPairCorrelationCount T α β : ℝ) / ((T / (2 * Real.pi)) * Real.log T) -
      ((∫ u in α..β, guePairKernel u) + if (0 : ℝ) ∈ Set.Icc α β then 1 else 0)| < ε

/-- Metric `ε-T₀` convergence bridge over `ℝ` to `Filter.Tendsto`. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ) (L : ℝ),
    (∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀, |f T - L| < ε) →
    Filter.Tendsto f Filter.atTop (nhds L)

theorem main : H1 → H2 → type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval :=
  fun h1 h2 hRH α β hαβ => h2 _ _ (h1 hRH α β hαβ)

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R2
