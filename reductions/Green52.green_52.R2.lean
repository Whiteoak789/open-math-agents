import FormalConjectures.GreensOpenProblems.«52»

namespace OMA.R_Green52_green_52_R2

open scoped Pointwise

def H1 : Prop :=
  ∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    1 ≤ K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + c K

def H2 : Prop :=
  ∀ (n : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    A + (S : Set (𝔽₂ n)) = Set.univ → 1 ≤ S.card

theorem main : H1 → H2 → type_of% @Green52.green_52 := by
  intro ⟨c, hc⟩ h2
  refine ⟨c, fun n K A S hK hcov => ?_⟩
  have h1 : 1 ≤ K := hK ▸ h2 n A S hcov
  exact hc n K A S h1 hK hcov

end OMA.R_Green52_green_52_R2
