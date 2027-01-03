import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3_H1_R3

open EllipticCurveRank.RatEllipticCurve

def H1 : Prop :=
  ∀ m : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀,
    (1 / 2 - 1 / ((m : ℝ) + 1) ≤ ({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ) ∧
     ({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ) ≤ 1 / 2 + 1 / ((m : ℝ) + 1)) ∧
    (1 / 2 - 1 / ((m : ℝ) + 1) ≤ ({E ∈ heightLE H | E.rank = 1}.ncard / (heightLE H).ncard : ℝ) ∧
     ({E ∈ heightLE H | E.rank = 1}.ncard / (heightLE H).ncard : ℝ) ≤ 1 / 2 + 1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ x a δ : ℝ, a - δ ≤ x → x ≤ a + δ → |x - a| ≤ δ

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3.H1 := by
  intro h1 h2 m
  obtain ⟨H₀, hH₀⟩ := h1 m
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ := hH₀ H hH
  exact ⟨h2 _ _ _ h0l h0r, h2 _ _ _ h1l h1r⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3_H1_R3
