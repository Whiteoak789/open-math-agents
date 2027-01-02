import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.rlog_rlog_two_transcendental.R3 of Transcendental.rlog_rlog_two_transcendental
-- Credit: @Zauberio

/-!
# Integer-Polynomial Non-Vanishing Form (`∀ P : Polynomial ℤ, P ≠ 0 → aeval x P ≠ 0`) for log(log 2)
-/

namespace OMA.R_Transcendental_rlog_rlog_two_transcendental_R3

open Real Polynomial

/-- No nonzero integer polynomial vanishes at `log(log 2)`. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval ((2 : ℝ).log.log) P ≠ 0

/-- Clearing denominators: non-vanishing of all nonzero `P : Polynomial ℤ` at `x : ℝ` implies `Transcendental ℚ x`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval x P ≠ 0) → Transcendental ℚ x

theorem main : H1 → H2 → type_of% @Transcendental.rlog_rlog_two_transcendental :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_rlog_rlog_two_transcendental_R3
