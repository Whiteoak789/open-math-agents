import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R3

open EllipticCurveRank

def H1 : Prop :=
  ∀ k : ℕ, {E : RatEllipticCurve | 2 ^ k ≤ E.rank}.Infinite

def H2 : Prop :=
  ∀ S : Set RatEllipticCurve, S.Infinite → ∃ E : RatEllipticCurve, E ∈ S

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2.H1 :=
  fun h1 h2 k => h2 _ (h1 k)

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R3
