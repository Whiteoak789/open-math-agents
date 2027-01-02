import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the short-interval exponent range (21/40, 1] at Huxley's threshold delta = 7/12. -/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter

/-- Lower subinterval 21/40 < delta <= 7/12. -/
def H1 : Prop :=
  ∀ (δ : ℝ), (21 : ℝ) / 40 < δ → δ ≤ (7 : ℝ) / 12 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

/-- Huxley range 7/12 < delta <= 1. -/
def H2 : Prop :=
  ∀ (δ : ℝ), (7 : ℝ) / 12 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    (n : ℝ) ^ δ / 16 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ / 8)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ _ _ _ hlo hhi
  by_cases hc : δ ≤ (7 : ℝ) / 12
  · exact h1 δ hlo hc
  · exact h2 δ (lt_of_not_ge hc) hhi

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
