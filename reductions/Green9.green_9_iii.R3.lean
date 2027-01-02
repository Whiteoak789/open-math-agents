import FormalConjectures.GreensOpenProblems.«9»
import Mathlib

-- Reduction Green9.green_9_iii.R3 of Green9.green_9_iii
-- Credit: @Zauberio

/-!
# Explicit Constant-and-Threshold Form (`∃ c > 0, C, N₀, ∀ n ≥ N₀`) of Green Problem #9(iii)
-/

namespace OMA.R_Green9_green_9_iii_R3

open Green9 Filter

/-- Explicit constant `C` and threshold `N₀` form of `r_4(𝔽₅^n) ≤ C * (5^n)^(1 - c)`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ (C : ℝ) (N₀ : ℕ), ∀ n ≥ N₀,
    ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ) ≤ C * ((5 : ℝ) ^ n) ^ (1 - c)

/-- Bridge from explicit `(C, N₀)` bound for nonnegative functions to `≪` (`IsBigO atTop`). -/
def H2 : Prop :=
  ∀ (f g : ℕ → ℝ), (∀ n, 0 ≤ f n) → (∀ n, 0 ≤ g n) →
    (∃ (C : ℝ) (N₀ : ℕ), ∀ n ≥ N₀, f n ≤ C * g n) → f ≪ g

theorem main : H1 → H2 → type_of% @Green9.green_9_iii := by
  rintro ⟨c, hc, C, N₀, hbd⟩ hBig
  refine ⟨c, hc, hBig _ _ (fun n => Nat.cast_nonneg _) (fun n => by positivity) ⟨C, N₀, hbd⟩⟩

end OMA.R_Green9_green_9_iii_R3
