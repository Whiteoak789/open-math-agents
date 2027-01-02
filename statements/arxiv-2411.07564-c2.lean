-- corrects: arxiv-2411.07564
import Mathlib

/-!
# The clamped round plate has only trivial multiplicities

Source: https://arxiv.org/abs/2411.07564 (version 2), Conjecture 1.3: "There do not exist x₀ > 0 and
m₁, m₂ ∈ ½ℕ₀ with |m₁ - m₂| ∈ ℕ such that W_(m₁)(x₀) = W_(m₂)(x₀) = 0. Equivalently, there are no
non-trivial multiplicities in the spectrum of the clamped round plate, or, alternatively, any
eigenfunction of the clamped round plate is separated."

**What was wrong.** The statement was the pair of recurrences for W_m in Theorem 3.1, which is
proved there. Common zeros and multiplicities did not appear.

**What changed.** Conjecture 1.3 is stated.

Notes.
* J_m and I_m are the Bessel function and the modified Bessel function of the first kind, given by
  their power series, for real order m ≥ 0 and x > 0.
* W_m = I_(m+1) J_m + I_m J_(m+1), which is one of the three equal forms in formula (3) of the
  source. It is used here since no negative order occurs in it.
* In dimension d ≥ 2 the eigenvalues of the plate (the unit ball) are the numbers x⁴ for which x > 0
  is a zero of W_m with m = l + d/2 - 1, where l is the degree of a spherical harmonic. So the two
  orders are written k/2 and k/2 + n, with natural numbers k ≥ 0 and n ≥ 1. The difference must not
  be 0, as the source says in Section 1.2.
* The source proves that three such functions have no common zero (Theorem 1.1), and that the claim
  follows from Schanuel's conjecture if d is odd.
-/

namespace OMA.S_arxiv_2411_07564_c2

/-- The Bessel function of the first kind, of order m. -/
noncomputable def besselJ (m x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + (k : ℝ) + 1))) *
    (x / 2) ^ (m + 2 * (k : ℝ))

/-- The modified Bessel function of the first kind, of order m. -/
noncomputable def besselI (m x : ℝ) : ℝ :=
  ∑' k : ℕ, ((1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (m + (k : ℝ) + 1))) *
    (x / 2) ^ (m + 2 * (k : ℝ))

/-- The cross product of Bessel functions whose zeros give the eigenvalues of the plate. -/
noncomputable def W (m x : ℝ) : ℝ :=
  besselI (m + 1) x * besselJ m x + besselI m x * besselJ (m + 1) x

/-- Two cross products whose orders are half-integers and differ by a positive integer have no
common positive zero. -/
theorem main : ∀ (k n : ℕ) (x : ℝ), 1 ≤ n → 0 < x →
    ¬ (W ((k : ℝ) / 2) x = 0 ∧ W ((k : ℝ) / 2 + (n : ℝ)) x = 0) := by
  sorry

end OMA.S_arxiv_2411_07564_c2
