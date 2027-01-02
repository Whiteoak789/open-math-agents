import FormalConjectures.GreensOpenProblems.«52»

namespace OMA.R_Green52_green_52_R3

open scoped Pointwise

def H1 : Prop :=
  ∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) W + c K

def H2 : Prop :=
  ∀ (n : ℕ) (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)),
      (V : Set (𝔽₂ n)) = v +ᵥ (W : Set (𝔽₂ n)) ∧ V.direction = W

theorem main : H1 → H2 → type_of% @Green52.green_52 := by
  intro ⟨c, hc⟩ h2
  refine ⟨c, fun n K A S hK hcov => ?_⟩
  obtain ⟨W, v, hsub, hdim⟩ := hc n K A S hK hcov
  obtain ⟨V, hVcoe, hVdir⟩ := h2 n W v
  exact ⟨V, hVcoe ▸ hsub, hVdir ▸ hdim⟩

end OMA.R_Green52_green_52_R3
