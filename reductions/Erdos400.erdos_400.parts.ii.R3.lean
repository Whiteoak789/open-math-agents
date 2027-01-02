import FormalConjectures.ErdosProblems.«400»

namespace OMA.R_Erdos400_erdos_400_parts_ii_R3

def H1 : Prop :=
  ∀ k ≥ 2, ∃ c : ℝ, ∀ m j : ℕ, ∃ X : ℕ, 1 ≤ X ∧ ∀ x ≥ X,
    1 - 1 / ((j : ℝ) + 1) ≤ (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ (1 / ((m : ℝ) + 1)) * Real.log x)).card : ℝ) / x

def H2 : Prop :=
  ∀ (k : ℕ) (c ε₁ ε₂ : ℝ) (x : ℕ), 1 ≤ x → ε₁ ≤ ε₂ →
    (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₁ * Real.log x)).card : ℝ) / x ≤
    (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₂ * Real.log x)).card : ℝ) / x ∧
    (((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₂ * Real.log x)).card : ℝ) / x ≤ 1

theorem main : H1 → H2 → type_of% @Erdos400.erdos_400.parts.ii := by
  intro h1 h2 k hk
  obtain ⟨c, hc⟩ := h1 k hk
  refine ⟨c, fun ε hε => Metric.tendsto_atTop.mpr fun δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨X, hX1, hX⟩ := hc m j
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hmono, hhi⟩ := h2 k c (1 / ((m : ℝ) + 1)) ε x (le_trans hX1 hx) (le_of_lt hm)
  have hlo := le_trans (hX x hx) hmono
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos400_erdos_400_parts_ii_R3
