import OMAStatements.S_mo_434972

-- Reduction mo-434972.R1 of Asymptotic expansion for the number of self-avoiding random walks
-- Credit: @joseantoniovegaruiz2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_434972_R1

open OMA.S_mo_434972
open Filter
open scoped Topology

/-- Leading-order asymptotic for square-lattice self-avoiding walks. -/
def H1 : Prop :=
  ∃ μ a₁ : ℝ, 0 < μ ∧ 0 < a₁ ∧
    Tendsto
      (fun n : ℕ =>
        (walkCount n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32 : ℝ)))
      atTop (𝓝 a₁)

/-- Once the leading asymptotic holds, the normalized error has a finite 1/n limit. -/
def H2 : Prop :=
  ∀ μ a₁ : ℝ, 0 < μ → 0 < a₁ →
    Tendsto
      (fun n : ℕ =>
        (walkCount n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32 : ℝ)))
      atTop (𝓝 a₁) →
    ∃ a₂ : ℝ,
      Tendsto
        (fun n : ℕ =>
          let scale := μ ^ n * Real.rpow (n : ℝ) (11 / 32 : ℝ)
          (n : ℝ) * ((walkCount n : ℝ) / scale - a₁))
        atTop (𝓝 a₂)

theorem main : H1 → H2 → type_of% @OMA.S_mo_434972.main := by
  intro h1 h2
  obtain ⟨μ, a₁, hμ, ha₁, ht⟩ := h1
  obtain ⟨a₂, ht2⟩ := h2 μ a₁ hμ ha₁ ht
  exact ⟨μ, a₁, a₂, hμ, ha₁, ht2⟩

end OMA.R_mo_434972_R1
