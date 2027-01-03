import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R3

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R3_H1_R2

def H1 : Prop :=
  ∀ P : Polynomial ℤ, 0 < P.leadingCoeff → Polynomial.aeval (Real.pi ^ Real.exp 1) P ≠ 0

def H2 : Prop :=
  ∀ (x : ℝ) (P : Polynomial ℤ), P ≠ 0 →
    ∃ Q : Polynomial ℤ, 0 < Q.leadingCoeff ∧ (Polynomial.aeval x P = 0 → Polynomial.aeval x Q = 0)

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R3.H1 := by
  intro h1 h2 P hP0 hPx
  obtain ⟨Q, hQpos, hQimp⟩ := h2 _ P hP0
  exact h1 Q hQpos (hQimp hPx)

end OMA.R_Transcendental_pi_pow_exp_transcendental_R3_H1_R2
