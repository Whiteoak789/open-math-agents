import FormalConjectures.GreensOpenProblems.«50»

namespace OMA.R_Green50_green_50_R3

open scoped Pointwise

def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ∀ A : Finset (𝔽₂ n), A.Nonempty →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
      (n : ℝ) - (C : ℝ) * Real.logb 2 (1 / (A.dens : ℝ)) ≤ Module.finrank (ZMod 2) W

def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → (0 : ℝ) < (C : ℝ)

theorem main : H1 → H2 → type_of% @Green50.green_50 := by
  intro ⟨C, hC1, h1⟩ h2
  exact ⟨(C : ℝ), h2 C hC1, h1⟩

end OMA.R_Green50_green_50_R3
