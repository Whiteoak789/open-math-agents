import FormalConjectures.ErdosProblems.«233»

namespace OMA.R_Erdos233_erdos_233_R3

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
    ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ) ≤ C * ((N : ℝ) * (Real.log N) ^ 2)

def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    0 ≤ ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ) ∧ 0 ≤ (N : ℝ) * (Real.log N) ^ 2

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233 := by
  intro ⟨C, _, N₀, hN₀, hbound⟩ h2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩⟩
  obtain ⟨hl, hr⟩ := h2 N (le_trans hN₀ hN)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hr]
  exact hbound N hN

end OMA.R_Erdos233_erdos_233_R3
