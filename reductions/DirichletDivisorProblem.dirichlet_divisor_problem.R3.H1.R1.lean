import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R1

open DirichletDivisorProblem Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
    |divisorError x| ≤ C * x ^ ((1 : ℝ) / 4 + 1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ (x y : ℝ), 1 ≤ x → ‖x ^ y‖ = x ^ y

theorem main : H1 → H2 → OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3.H1 := by
  intro h1 h2 k
  obtain ⟨C, X, hX1, hbound⟩ := h1 k
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩⟩
  rw [Real.norm_eq_abs, h2 x _ (le_trans hX1 hx)]
  exact hbound x hx

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R1
