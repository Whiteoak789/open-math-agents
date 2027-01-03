import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R1

open AlgebraicNormality NormalNumber

def H1 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → ∀ b : ℕ, 2 ≤ b → IsNormalInBase b x

def H2 : Prop :=
  ∀ x : ℝ, (∀ b : ℕ, 2 ≤ b → IsNormalInBase b x) → IsNormalInBase 10 x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2.H1 :=
  fun h1 h2 x hx => h2 x (h1 x hx)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2_H1_R1
