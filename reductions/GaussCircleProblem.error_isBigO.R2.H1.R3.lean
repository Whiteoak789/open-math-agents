import OMAReductions.R_GaussCircleProblem_error_isBigO_R2

namespace OMA.R_GaussCircleProblem_error_isBigO_R2_H1_R3

def H1 : Prop :=
  ∃ (o : ℝ → ℝ),
    (∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, |o r| ≤ ε / 2) ∧
    ∃ C : ℝ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      |GaussCircleProblem.E r| ≤ C * r ^ ((1 : ℝ) / 2 + o r)

def H2 : Prop :=
  ∀ (o : ℝ → ℝ), (∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, |o r| ≤ ε / 2) →
    ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, |o r| < ε

theorem main : H1 → H2 → OMA.R_GaussCircleProblem_error_isBigO_R2.H1 := by
  rintro ⟨o, ho, C, R₀, hR₀, hE⟩ h2
  exact ⟨o, h2 o ho, C, R₀, hR₀, hE⟩

end OMA.R_GaussCircleProblem_error_isBigO_R2_H1_R3
