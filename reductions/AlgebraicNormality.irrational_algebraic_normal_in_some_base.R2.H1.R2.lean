import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R2

open AlgebraicNormality NormalNumber

def H1 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → ∀ k : ℕ, 1 ≤ k → IsNormalInBase (2 * k) x

def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 2 * k = 10

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2.H1 := by
  rintro h1 ⟨k, hk1, hk10⟩ x hx
  rw [← hk10]
  exact h1 x hx k hk1

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R2
