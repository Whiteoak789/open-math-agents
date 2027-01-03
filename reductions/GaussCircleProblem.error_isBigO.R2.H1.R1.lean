import OMAReductions.R_GaussCircleProblem_error_isBigO_R2

namespace OMA.R_GaussCircleProblem_error_isBigO_R2_H1_R1

def H1 : Prop :=
  ∃ (o : ℝ → ℝ),
    (∀ m : ℕ, ∃ R : ℝ, ∀ r ≥ R, |o r| ≤ 1 / ((m : ℝ) + 1)) ∧
    ∃ C : ℝ, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r ≥ R₀,
      |GaussCircleProblem.E r| ≤ C * r ^ ((1 : ℝ) / 2 + o r)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 / ((m : ℝ) + 1) < ε

theorem main : H1 → H2 → OMA.R_GaussCircleProblem_error_isBigO_R2.H1 := by
  rintro ⟨o, ho, C, R₀, hR₀, hE⟩ h2
  refine ⟨o, fun ε hε => ?_, C, R₀, hR₀, hE⟩
  obtain ⟨m, hm⟩ := h2 ε hε
  obtain ⟨R, hR⟩ := ho m
  exact ⟨R, fun r hr => lt_of_le_of_lt (hR r hr) hm⟩

end OMA.R_GaussCircleProblem_error_isBigO_R2_H1_R1
