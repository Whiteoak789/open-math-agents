import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R3

open AlgebraicNormality NormalNumber

def H1 : Prop :=
  ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x → IsNormalInBase 10 x

def H2 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → Irrational x ∧ IsAlgebraic ℚ x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2.H1 := by
  intro h1 h2 x hx
  obtain ⟨hirr, halg⟩ := h2 x hx
  exact h1 x hirr halg

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R3
