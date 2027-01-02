import FormalConjectures.ErdosProblems.«400»

namespace OMA.R_Erdos400_erdos_400_parts_ii_R2

def H1 : Prop :=
  ∀ k ≥ 2, ∃ c : ℝ, ∀ ε > 0, ∀ δ > 0, ∃ X : ℕ, 1 ≤ X ∧ ∀ x ≥ X,
    1 - δ < (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε * Real.log x)).card : ℝ) / x

def H2 : Prop :=
  ∀ (k : ℕ) (c ε : ℝ) (x : ℕ), 1 ≤ x →
    (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε * Real.log x)).card : ℝ) / x ≤ 1

theorem main : H1 → H2 → type_of% @Erdos400.erdos_400.parts.ii := by
  intro h1 h2 k hk
  obtain ⟨c, hc⟩ := h1 k hk
  refine ⟨c, fun ε hε => Metric.tendsto_atTop.mpr fun δ hδ => ?_⟩
  obtain ⟨X, hX1, hX⟩ := hc ε hε δ hδ
  refine ⟨X, fun x hx => ?_⟩
  have hlo := hX x hx
  have hhi := h2 k c ε x (le_trans hX1 hx)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos400_erdos_400_parts_ii_R2
