import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental.R3 of Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental
-- Credit: @Zauberio

/-!
# Explicit Finite-Sum Rational Independence Form (`∑ c_i x^i ≠ 0`) for pi ^ (pi ^ (pi ^ pi))
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R3

open Real

/-- No nonzero finite rational linear combination of powers `1, x, ..., x^d` vanishes at `pi ^ (pi ^ (pi ^ pi))`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ), c (Fin.last d) ≠ 0 →
    ∑ i : Fin (d + 1), (c i : ℝ) * (Real.pi ^ (Real.pi ^ (Real.pi ^ Real.pi))) ^ (i : ℕ) ≠ 0

/-- Explicit finite-sum rational independence of powers implies `Transcendental ℚ x`. -/
def H2 : Prop :=
  ∀ x : ℝ,
    (∀ (d : ℕ) (c : Fin (d + 1) → ℚ), c (Fin.last d) ≠ 0 →
      ∑ i : Fin (d + 1), (c i : ℝ) * x ^ (i : ℕ) ≠ 0) →
    Transcendental ℚ x

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R3
