import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3_H1_R2

open EllipticCurveRank.RatEllipticCurve

def H1 : Prop :=
  ∀ m : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀,
    |({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ) - 1 / 2| < 1 / ((m : ℝ) + 2) ∧
    |({E ∈ heightLE H | E.rank = 1}.ncard / (heightLE H).ncard : ℝ) - 1 / 2| < 1 / ((m : ℝ) + 2)

def H2 : Prop :=
  ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3.H1 := by
  intro h1 h2 m
  obtain ⟨H₀, hH₀⟩ := h1 m
  exact ⟨H₀, fun H hH =>
    ⟨le_trans (le_of_lt (hH₀ H hH).1) (h2 m), le_trans (le_of_lt (hH₀ H hH).2) (h2 m)⟩⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3_H1_R2
