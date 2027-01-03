-- corrects: oeis-a293239
import Mathlib

/-!
# A293239: the number of terms in the fully expanded n-th derivative of x^x

Source: https://oeis.org/A293239 (Vladimir Reshetnikov, 2017), comment: "Conjecture: the 2nd differences are
eventually periodic: 1, 1, 1, 0, 2, 1, 0, 1, [2, 1, 1, 0]", and formula: "Conjecture: a(n) ~ n^2/2. - Vaclav
Kotesovec, Oct 05 2017".

**What was wrong.** The first edition added to these the generating function and the recurrence "for n>6" of
Colin Barker. These two disagree at n = 8, as the numerator of the generating function has degree 13. So the
statement was refuted by this slip in the printed range alone.

**What changed.** The two conjectures quoted above are stated, without the recurrence.

Notes.
* The n-th derivative of x^x is x^x times a polynomial P_n in L = log x and y = 1/x, with P_0 = 1. Since
  (x^x)' = x^x (L + 1), L' = y and y' = -y^2, we have P_{n+1} = (L + 1) P_n + y ∂P_n/∂L - y^2 ∂P_n/∂y. The number
  of terms is the number of monomials of P_n with a nonzero coefficient.
* The offset is 0. The first terms from this definition are 1, 2, 4, 7, 11, 15, 21, 28, 35, 43, as listed.
  The first conjecture was checked by computer for all terms up to n = 170.
* The brackets mark the period, which starts at the second difference of index 8. The second conjecture
  follows from the first. Barker's generating function and his closed formula for n > 7 are equivalent to it.
-/

namespace OMA.S_oeis_a293239_c2

open MvPolynomial

/-- `P n` is the polynomial in `X 0 = log x` and `X 1 = 1/x` with `(d/dx)^n x^x = x^x * P n`. -/
noncomputable def P : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 1
  | n + 1 => (X 0 + 1) * P n + X 1 * pderiv 0 (P n) - X 1 ^ 2 * pderiv 1 (P n)

/-- A293239: the number of terms of `P n`. -/
noncomputable def a (n : ℕ) : ℕ := (P n).support.card

/-- The conjectured second differences: 1, 1, 1, 0, 2, 1, 0, 1, and then 2, 1, 1, 0 repeated. -/
def d (n : ℕ) : ℤ :=
  if n < 8 then ([1, 1, 1, 0, 2, 1, 0, 1] : List ℤ).getD n 0
  else ([2, 1, 1, 0] : List ℤ).getD (n % 4) 0

/-- The second differences are as listed, and `a n` is asymptotic to `n^2 / 2`. -/
theorem main :
    (∀ n : ℕ, (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) = d n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2 / 2) := by sorry

end OMA.S_oeis_a293239_c2
