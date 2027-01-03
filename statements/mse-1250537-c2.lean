-- corrects: mse-1250537
import Mathlib

/-!
# Equiharmonic numbers and Flajolet’s continued fraction

Source: https://math.stackexchange.com/questions/1250537

The source correction gives d₁ = 10800/13 and d₂ = 3810240/247.
Both follow from the same rational formula as every later coefficient.
This edition retains the lattice sum and formal interpretation of the
original formalization by @Dugongue. A tail change at depth m+1 cannot
affect the coefficient of degree m, since each step contributes a factor X.
-/

namespace OMA.S_mse_1250537_c2

noncomputable def period : ℂ :=
  Complex.Gamma (1 / 3 : ℂ) ^ 3 / (2 * (Real.pi : ℂ))

noncomputable def lattice (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (-2 * Complex.I * (Real.pi : ℂ) / 3) +
  (p.2 : ℂ) * Complex.exp (2 * Complex.I * (Real.pi : ℂ) / 3)

noncomputable def K (ν : ℕ) : ℂ :=
  ((6 * ν).factorial : ℂ) / period ^ (6 * ν) *
    ∑' p : {q : ℤ × ℤ // q ≠ (0, 0)}, (1 : ℂ) / lattice p.val ^ (6 * ν)

noncomputable def d (n : ℕ) : ℂ :=
  let x : ℂ := 3 * (n : ℂ)
  x * (x + 1) ^ 2 * (x + 2) ^ 2 * (x + 3) ^ 2 * (x + 4) /
    (4 * (2 * x + 1) * (2 * x + 7))

noncomputable def fraction (start : ℕ) : ℕ → PowerSeries ℂ
  | 0 => 1
  | k + 1 =>
    (1 - PowerSeries.C (d start) * PowerSeries.X * fraction (start + 1) k)⁻¹

theorem main :
    ∀ m : ℕ, PowerSeries.coeff m (fraction 1 (m + 1)) = (7 / 36 : ℂ) * K (m + 1) := by sorry

end OMA.S_mse_1250537_c2
