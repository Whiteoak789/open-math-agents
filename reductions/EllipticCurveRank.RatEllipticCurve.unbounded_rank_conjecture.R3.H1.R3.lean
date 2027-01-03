import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R3

open EllipticCurveRank

def H1 : Prop :=
  ∃ f : ℕ → RatEllipticCurve, StrictMono (fun i => (f i).rank)

def H2 : Prop :=
  ∀ f : ℕ → RatEllipticCurve, StrictMono (fun i => (f i).rank) →
    ∀ n : ℕ, (Set.range (fun i : ℕ => f (n + i))).Infinite ∧ ∀ i : ℕ, n ≤ (f (n + i)).rank

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3.H1 := by
  rintro ⟨f, hf⟩ h2 n
  obtain ⟨hinf, hrank⟩ := h2 f hf n
  apply hinf.mono
  rintro _ ⟨i, rfl⟩
  exact hrank i

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R3
