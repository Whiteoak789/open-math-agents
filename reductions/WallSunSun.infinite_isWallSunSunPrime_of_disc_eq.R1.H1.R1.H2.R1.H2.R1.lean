import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1

/-! Separate the classical Fibonacci discriminant d = 5 from all other squarefree discriminants d = 1 mod 4. -/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1_H2_R1

open scoped NumberField
open OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1

/-- Classical Fibonacci discriminant d = 5. -/
def H1 : Prop :=
  ∀ (A e : ℤ), (e = 1 ∨ e = -1) → 3 ≤ A ^ 2 - 2 * e →
    (∃ r : ℚ, (A : ℚ) ^ 2 - 4 * (e : ℚ) = (5 : ℚ) * r ^ 2) →
    {p : ℕ | IsLucasWieferichPrime A e p}.Infinite

/-- Remaining discriminants d != 5. -/
def H2 : Prop :=
  ∀ (d A e : ℤ), 2 ≤ d → d ≠ 5 → Squarefree d → d ≡ 1 [ZMOD 4] →
    (e = 1 ∨ e = -1) → 3 ≤ A ^ 2 - 2 * e →
    (∃ r : ℚ, (A : ℚ) ^ 2 - 4 * (e : ℚ) = (d : ℚ) * r ^ 2) →
    {p : ℕ | IsLucasWieferichPrime A e p}.Infinite

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d A e _ h2d hsf hmod he hA hr
  by_cases hd5 : d = 5
  · subst hd5
    exact h1 A e he hA hr
  · exact h2 d A e h2d hd5 hsf hmod he hA hr

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1_H2_R1
