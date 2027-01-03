import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2_H1_R3

def H1 : Prop :=
  ∀ P : Polynomial ℤ, 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    Polynomial.aeval (Real.pi ^ (Real.pi ^ Real.pi)) P ≠ 0

def H2 : Prop :=
  ∀ (x : ℝ) (P : Polynomial ℤ), P ≠ 0 → Polynomial.aeval x P = 0 →
    ∃ Q : Polynomial ℤ, 1 ≤ Q.natDegree ∧ 0 < Q.leadingCoeff ∧ Polynomial.aeval x Q = 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2.H1 := by
  intro h1 h2 P hP0 hPx
  obtain ⟨Q, hQdeg, hQpos, hQx⟩ := h2 _ P hP0 hPx
  exact h1 Q hQdeg hQpos hQx

end OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2_H1_R3
