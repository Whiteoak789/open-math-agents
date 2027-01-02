import FormalConjectures.Wikipedia.SolitaryNumber
import Mathlib

-- Reduction SolitaryNumber.is_ten_solitary.R3 of SolitaryNumber.is_ten_solitary
-- Credit: @Zauberio

/-!
# Reduced Abundancy Equation (`5 * σ(m) = 9 * m → m = 10`) for Solitary Status of 10
-/

namespace OMA.R_SolitaryNumber_is_ten_solitary_R3

open SolitaryNumber ArithmeticFunction.sigma

/-- Every positive integer `m` with `5 * σ(m) = 9 * m` must equal `10`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 5 * σ 1 m = 9 * m → m = 10

/-- Evaluation `σ 1 10 = 18` reduces `Friendly m 10` to `0 < m ∧ 5 * σ 1 m = 9 * m`. -/
def H2 : Prop :=
  σ 1 10 = 18 ∧ ∀ m : ℕ, Friendly m 10 → 0 < m ∧ 5 * σ 1 m = 9 * m

theorem main : H1 → H2 → type_of% @SolitaryNumber.is_ten_solitary := by
  rintro h1 ⟨_, hred⟩
  refine ⟨by omega, fun m hm => ?_⟩
  obtain ⟨hpos, heq⟩ := hred m hm
  exact h1 m hpos heq

end OMA.R_SolitaryNumber_is_ten_solitary_R3
