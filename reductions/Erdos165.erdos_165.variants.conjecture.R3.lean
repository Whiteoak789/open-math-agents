import FormalConjectures.ErdosProblems.«165»

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R3

def H1 : Prop :=
  ∀ n : ℕ, ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K,
    |(SimpleGraph.classicalRamsey 3 k : ℝ) - (k : ℝ) ^ 2 / (2 * Real.log k)| ≤
      (1 / ((n : ℝ) + 1)) * ((k : ℝ) ^ 2 / (2 * Real.log k))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → 0 ≤ (k : ℝ) ^ 2 / (2 * Real.log k)

theorem main : H1 → H2 → type_of% @Erdos165.erdos_165.variants.conjecture := by
  intro h1 h2
  change (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 k : ℝ) - (k : ℝ) ^ 2 / (2 * Real.log k))
    =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / (2 * Real.log k))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨K, hK2, hK⟩ := h1 n
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have hnn := h2 k (le_trans hK2 hk)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact le_trans (hK k hk) (mul_le_mul_of_nonneg_right (le_of_lt hn) hnn)

end OMA.R_Erdos165_erdos_165_variants_conjecture_R3
