import OMAReductions.R_GaussCircleProblem_error_isBigO_R3

namespace OMA.R_GaussCircleProblem_error_isBigO_R3_H1_R2

def H1 : Prop :=
  ∃ (o : ℝ → ℝ),
    (∀ m : ℕ, ∃ R : ℝ, ∀ r ≥ R, |o r| < 1 / ((m : ℝ) + 2)) ∧
    ∃ C : ℝ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      |GaussCircleProblem.E r| ≤ C * r ^ ((1 : ℝ) / 2 + o r)

def H2 : Prop :=
  ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_GaussCircleProblem_error_isBigO_R3.H1 := by
  rintro ⟨o, ho, C, R₀, hR₀, hE⟩ h2
  refine ⟨o, fun m => ?_, C, R₀, hR₀, hE⟩
  obtain ⟨R, hR⟩ := ho m
  exact ⟨R, fun r hr => le_trans (le_of_lt (hR r hr)) (h2 m)⟩

end OMA.R_GaussCircleProblem_error_isBigO_R3_H1_R2
