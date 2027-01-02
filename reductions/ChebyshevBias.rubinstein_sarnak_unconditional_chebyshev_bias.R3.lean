import FormalConjectures.Wikipedia.ChebyshevBias

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R3

def H1 : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 2 ∧
    Set.HasLogDensity ChebyshevBias.chebyshevModFourLeadSet ((1 : ℝ) / 2 + η)

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → (1 : ℝ) / 2 < (1 : ℝ) / 2 + η ∧ (1 : ℝ) / 2 + η < 1

theorem main : H1 → H2 →
    type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias := by
  intro ⟨η, h0, hhalf, hdens⟩ h2
  obtain ⟨hlo, hhi⟩ := h2 η h0 hhalf
  exact ⟨(1 : ℝ) / 2 + η, hlo, hhi, hdens⟩

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R3
