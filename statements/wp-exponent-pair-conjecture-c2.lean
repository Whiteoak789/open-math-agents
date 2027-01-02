-- corrects: wp-exponent-pair-conjecture
import Mathlib

/-!
# The exponent pair conjecture

Source: https://en.wikipedia.org/wiki/Van_der_Corput%27s_method, section "Exponent pairs".
The method bounds the sums of e(f(n)) over n in [a, b] ⊆ [N, 2N], with e(x) = exp(2πix), for the
functions f whose derivatives are close to those of a function with first derivative T x^(-s). The
pair (k, l), 0 ≤ k ≤ 1/2 ≤ l ≤ 1, is an exponent pair if for each exponent s > 0 there are δ and R
such that the sum is ≪ (T/N^s)^k N^l uniformly in f. The source: "The exponent pair conjecture
states that for all ε > 0, the pair (ε, 1/2 + ε) is an exponent pair."

**What was wrong.** The numbers δ, R and the constant were chosen before the exponent s of the
functions, and the exponent σ in the bound was not tied to s. Also, T/N^s, the size of the first
derivative, had no lower bound. When it is very small the sum has about N terms close to each other
and the bound fails. The accepted disproof uses this with large s.

**What changed.** The exponent in the bound is s, which is fixed first, and T ≥ N^s.

Notes.
* The source prints the product s(s+1)⋯(s+r) in the condition on the derivative of order r + 1. For
  fixed s and small δ the conditions for r = 0 and r = 1 then contradict each other. The product
  must end at s + r - 1, as in the derivatives of T x^(-s), and this is used here.
* In the definition of Graham and Kolesnik (*Van der Corput's Method of Exponential Sums*) the bound
  has a second term N^s/T. It is at most 1 for T ≥ N^s, so it can be left out there.
* The numbers δ, R and the constant C depend on ε and s only.
* Derivatives are taken within [N, 2N], so the values of f elsewhere do not matter.
* The pair must satisfy 1/2 + ε ≤ 1, hence ε ≤ 1/2.
* The conjecture implies the Lindelöf hypothesis.
-/

namespace OMA.S_wp_exponent_pair_conjecture_c2

open Set

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The size of the derivative of order `r` of `T x^(-s)`: `s(s+1)⋯(s+r-1) T x^(-s-r)`. -/
noncomputable def modelSize (s T : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (∏ i ∈ Finset.range r, (s + i)) * T * x ^ (-s - (r : ℝ))

/-- `f` is `R` times continuously differentiable on `[N, 2N]`, and for `r < R` its derivative of
order `r + 1` is the derivative of order `r` of `T x^(-s)` up to a relative error `δ`. -/
def Admissible (R : ℕ) (s T δ N : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ R f (Icc N (2 * N)) ∧
    ∀ r : ℕ, r < R → ∀ x ∈ Icc N (2 * N),
      |iteratedDerivWithin (r + 1) f (Icc N (2 * N)) x - (-1) ^ r * modelSize s T r x| ≤
        δ * modelSize s T r x

/-- `(k, l)` is an exponent pair. -/
def IsExponentPair (k l : ℝ) : Prop :=
  0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧
    ∀ s : ℝ, 0 < s → ∃ (δ : ℝ) (R : ℕ) (C : ℝ), 0 < δ ∧
      ∀ (N T : ℝ) (f : ℝ → ℝ) (a b : ℤ), 1 ≤ N → N ^ s ≤ T → Admissible R s T δ N f →
        N ≤ a → (b : ℝ) ≤ 2 * N →
          ‖∑ n ∈ Finset.Icc a b, e (f n)‖ ≤ C * (T / N ^ s) ^ k * N ^ l

/-- The exponent pair conjecture. -/
theorem main : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → IsExponentPair ε (1 / 2 + ε) := by sorry

end OMA.S_wp_exponent_pair_conjecture_c2
