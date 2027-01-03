import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R3

open DirichletDivisorProblem Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
    |divisorError x| ≤ (C : ℝ) * x ^ ((1 : ℝ) / 4 + 1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ (x y : ℝ), 1 ≤ x → 0 ≤ x ^ y

theorem main : H1 → H2 → OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3.H1 := by
  intro h1 h2 k
  obtain ⟨C, X, hX1, hbound⟩ := h1 k
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (h2 x _ (le_trans hX1 hx))]
  exact hbound x hx

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R3_H1_R3
