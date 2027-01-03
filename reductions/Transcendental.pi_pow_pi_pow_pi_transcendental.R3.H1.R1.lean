import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3_H1_R1

def H1 : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ), c (Fin.last d) = 1 →
    ∑ i : Fin (d + 1), (c i : ℝ) * (Real.pi ^ (Real.pi ^ Real.pi)) ^ (i : ℕ) ≠ 0

def H2 : Prop :=
  ∀ (x : ℝ) (d : ℕ) (c : Fin (d + 1) → ℚ), c (Fin.last d) ≠ 0 →
    ∑ i : Fin (d + 1), (c i : ℝ) * x ^ (i : ℕ) = 0 →
    ∃ c' : Fin (d + 1) → ℚ, c' (Fin.last d) = 1 ∧
      ∑ i : Fin (d + 1), (c' i : ℝ) * x ^ (i : ℕ) = 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3.H1 := by
  intro h1 h2 d c hc hsum
  obtain ⟨c', hc', hsum'⟩ := h2 _ d c hc hsum
  exact h1 d c' hc' hsum'

end OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3_H1_R1
