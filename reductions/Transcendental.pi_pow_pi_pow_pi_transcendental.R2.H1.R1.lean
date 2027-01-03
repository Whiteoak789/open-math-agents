import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2_H1_R1

def H1 : Prop :=
  ∀ P : Polynomial ℤ, 1 ≤ P.natDegree →
    Polynomial.aeval (Real.pi ^ (Real.pi ^ Real.pi)) P ≠ 0

def H2 : Prop :=
  ∀ (x : ℝ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree = 0 → Polynomial.aeval x P ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2.H1 := by
  intro h1 h2 P hP0
  by_cases hd : 1 ≤ P.natDegree
  · exact h1 P hd
  · exact h2 _ P hP0 (by omega)

end OMA.R_Transcendental_pi_pow_pi_pow_pi_transcendental_R2_H1_R1
