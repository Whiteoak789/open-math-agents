import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R2
import Mathlib

-- Step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R2.H2
-- Credit: @Zauberio

/-! Metric `ε-T₀` convergence over `ℝ` implies `Filter.Tendsto`. -/

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R2.H2 := by
  intro f L h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := h ε hε
  exact ⟨T₀, fun T hT => by simpa only [Real.dist_eq] using hT₀ T hT⟩
