import FormalConjectures.GreensOpenProblems.«32»
import Mathlib

-- Reduction Green32.green_32.R3 of Green32.green_32
-- Credit: @Zauberio

/-!
# Stripped Square-Root Range Form (`100 < √p < p` discharged for `p ≥ 10001`) of Green Problem #32
-/

namespace OMA.R_Green32_green_32_R3

open Green32 Filter
open scoped Pointwise

/-- Green #32 gap-dilate property for all sufficiently large primes (without the redundant `100 < √p < p` clauses). -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ A : Finset (ZMod p), A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / Real.sqrt p⌋₊

/-- Every natural number `p ≥ 10001` satisfies `100 < Real.sqrt p ∧ Real.sqrt p < p`. -/
def H2 : Prop :=
  ∀ p : ℕ, 10001 ≤ p → 100 < Real.sqrt p ∧ Real.sqrt p < (p : ℝ)

theorem main : H1 → H2 → type_of% @Green32.green_32 := by
  intro h1 h2
  filter_upwards [h1, eventually_ge_atTop 10001] with p hp hge hprime
  obtain ⟨hlo, hhi⟩ := h2 p hge
  exact ⟨hlo, hhi, hp hprime⟩

end OMA.R_Green32_green_32_R3
