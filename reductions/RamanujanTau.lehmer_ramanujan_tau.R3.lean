import FormalConjectures.Wikipedia.RamanujanTau
import Mathlib

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R3 of RamanujanTau.lehmer_ramanujan_tau
-- Credit: @Zauberio

/-!
# Base Case `τ(1) = 1 ≠ 0` Split (`∀ n ≥ 2, τ n ≠ 0`) for Lehmer's Tau Conjecture
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R3

open RamanujanTau

/-- Ramanujan's tau function never vanishes on integers `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → τ n ≠ 0

/-- Base case `τ 1 ≠ 0` (from `τ 1 = 1`). -/
def H2 : Prop :=
  τ 1 ≠ 0

theorem main : H1 → H2 → type_of% @RamanujanTau.lehmer_ramanujan_tau := by
  intro h1 h2 n hn
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2n
  · exact h2
  · exact h1 n h2n

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R3
