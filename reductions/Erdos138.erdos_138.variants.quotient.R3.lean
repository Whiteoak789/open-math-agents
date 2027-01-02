import FormalConjectures.ErdosProblems.«138»

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R3

def H1 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, (2 ^ m : ℚ) ≤ (Erdos138.W (k + 1) : ℚ) / (Erdos138.W k)

def H2 : Prop :=
  ∀ q : ℚ, ∃ m : ℕ, q ≤ (2 ^ m : ℚ)

theorem main : H1 → H2 → type_of% @Erdos138.erdos_138.variants.quotient := by
  intro h1 h2
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := h2 b
  obtain ⟨K, hK⟩ := h1 m
  exact ⟨K, fun k hk => le_trans hm (hK k hk)⟩

end OMA.R_Erdos138_erdos_138_variants_quotient_R3
