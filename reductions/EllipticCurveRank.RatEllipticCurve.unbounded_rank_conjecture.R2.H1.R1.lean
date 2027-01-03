import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R1

open EllipticCurveRank

def H1 : Prop :=
  ∃ f : ℕ → RatEllipticCurve, StrictMono (fun i => (f i).rank)

def H2 : Prop :=
  ∀ f : ℕ → RatEllipticCurve, StrictMono (fun i => (f i).rank) →
    ∀ k : ℕ, 2 ^ k ≤ (f (2 ^ k)).rank

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2.H1 := by
  rintro ⟨f, hf⟩ h2 k
  exact ⟨f (2 ^ k), h2 f hf k⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R1
