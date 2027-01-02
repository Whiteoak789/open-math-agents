import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R3
import Mathlib

-- Step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval.R3.H2
-- Credit: @Zauberio

/-! Archimedean `1 / (k + 1)` tolerance yields `Filter.Tendsto` over `ℝ`. -/

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R3.H2 := by
  intro f L h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T₀, hT₀⟩ := h k
  refine ⟨T₀, fun T hT => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hT₀ T hT) hk
