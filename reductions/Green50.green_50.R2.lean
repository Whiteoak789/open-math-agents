import FormalConjectures.GreensOpenProblems.«50»

namespace OMA.R_Green50_green_50_R2

open scoped Pointwise

def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (𝔽₂ n), A.Nonempty →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      v +ᵥ (W : Set (𝔽₂ n)) ⊆ ↑(10 • A) ∧
      (n : ℝ) - C * Real.logb 2 (1 / (A.dens : ℝ)) ≤ Module.finrank (ZMod 2) W

def H2 : Prop :=
  ∀ (C : ℝ) (A : Finset (𝔽₂ 0)), A.Nonempty →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ 0)) (v : 𝔽₂ 0),
      v +ᵥ (W : Set (𝔽₂ 0)) ⊆ ↑(10 • A) ∧
      ((0 : ℕ) : ℝ) - C * Real.logb 2 (1 / (A.dens : ℝ)) ≤ Module.finrank (ZMod 2) W

theorem main : H1 → H2 → type_of% @Green50.green_50 := by
  intro ⟨C, hC, h1⟩ h2
  refine ⟨C, hC, fun n A hA => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact h2 C A hA
  · exact h1 n hpos A hA

end OMA.R_Green50_green_50_R2
