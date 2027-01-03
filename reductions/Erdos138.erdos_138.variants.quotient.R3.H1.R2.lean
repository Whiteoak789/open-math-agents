import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R3

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R3_H1_R2

def H1 : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, (2 ^ (m + 1) : ℚ) < (Erdos138.W (k + 1) : ℚ) / (Erdos138.W k)

def H2 : Prop :=
  ∀ m : ℕ, (2 ^ m : ℚ) ≤ (2 ^ (m + 1) : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R3.H1 := by
  intro h1 h2 m
  obtain ⟨K, hK⟩ := h1 m
  exact ⟨K, fun k hk => le_trans (h2 m) (le_of_lt (hK k hk))⟩

end OMA.R_Erdos138_erdos_138_variants_quotient_R3_H1_R2
