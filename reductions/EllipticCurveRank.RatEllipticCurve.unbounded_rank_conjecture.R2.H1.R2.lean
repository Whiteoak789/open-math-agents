import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R2

open EllipticCurveRank

def H1 : Prop :=
  ∀ k : ℕ, ∃ E : RatEllipticCurve, 2 ^ (k + 1) ≤ E.rank

def H2 : Prop :=
  ∀ k : ℕ, 2 ^ k ≤ 2 ^ (k + 1)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2.H1 := by
  intro h1 h2 k
  obtain ⟨E, hE⟩ := h1 k
  exact ⟨E, le_trans (h2 k) hE⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R2
