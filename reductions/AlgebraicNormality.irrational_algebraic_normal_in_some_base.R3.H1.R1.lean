import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3_H1_R1

open AlgebraicNormality NormalNumber

def H1 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → IsNormalInBase 2 x

def H2 : Prop :=
  Nat.Prime 2

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3.H1 :=
  fun h1 h2 x hx => ⟨2, h2, h1 x hx⟩

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3_H1_R1
