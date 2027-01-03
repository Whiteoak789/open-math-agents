import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3_H1_R3

def H1 : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 2) → ℚ), c (Fin.last (d + 1)) ≠ 0 →
    ∑ i : Fin (d + 2), (c i : ℝ) * (Real.pi ^ (Real.pi ^ Real.pi)) ^ (i : ℕ) ≠ 0

def H2 : Prop :=
  ∀ (x : ℝ) (c : Fin 1 → ℚ), c (Fin.last 0) ≠ 0 →
    ∑ i : Fin 1, (c i : ℝ) * x ^ (i : ℕ) ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3.H1 := by
  intro h1 h2 d c hc
  rcases d with _ | d
  · exact h2 _ c hc
  · exact h1 d c hc

end OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R3_H1_R3
