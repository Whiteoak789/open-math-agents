import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R1

open EllipticCurveRank

def H1 : Prop :=
  ∀ n H : ℕ, ∃ E : RatEllipticCurve, H < E.naiveHeight ∧ n ≤ E.rank

def H2 : Prop :=
  ∀ S : Set RatEllipticCurve, (∀ H : ℕ, ∃ E ∈ S, H < E.naiveHeight) → S.Infinite

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3.H1 := by
  intro h1 h2 n
  refine h2 _ fun H => ?_
  obtain ⟨E, hH, hr⟩ := h1 n H
  exact ⟨E, hr, hH⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R1
