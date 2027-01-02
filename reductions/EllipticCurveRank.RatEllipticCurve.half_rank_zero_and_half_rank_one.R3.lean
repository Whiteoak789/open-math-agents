import FormalConjectures.Wikipedia.EllipticCurveRank

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3

open EllipticCurveRank.RatEllipticCurve

def H1 : Prop :=
  ∀ m : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀,
    |({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ) - 1 / 2| ≤ 1 / ((m : ℝ) + 1) ∧
    |({E ∈ heightLE H | E.rank = 1}.ncard / (heightLE H).ncard : ℝ) - 1 / 2| ≤ 1 / ((m : ℝ) + 1)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 / ((m : ℝ) + 1) < ε

theorem main : H1 → H2 →
    type_of% @EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one := by
  intro h1 h2 r hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := h2 ε hε
  obtain ⟨H₀, hH₀⟩ := h1 m
  refine ⟨H₀, fun H hH => ?_⟩
  rw [Real.dist_eq]
  rcases hr with rfl | rfl
  · exact lt_of_le_of_lt (hH₀ H hH).1 hm
  · exact lt_of_le_of_lt (hH₀ H hH).2 hm

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3
