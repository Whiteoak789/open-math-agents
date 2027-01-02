import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R2

open EllipticCurveRank

def H1 : Prop :=
  ∀ n : ℕ, ∃ f : ℕ → RatEllipticCurve, Function.Injective f ∧ ∀ i : ℕ, n ≤ (f i).rank

def H2 : Prop :=
  ∀ f : ℕ → RatEllipticCurve, Function.Injective f → (Set.range f).Infinite

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3.H1 := by
  intro h1 h2 n
  obtain ⟨f, hinj, hrank⟩ := h1 n
  apply (h2 f hinj).mono
  rintro _ ⟨i, rfl⟩
  exact hrank i

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R2
