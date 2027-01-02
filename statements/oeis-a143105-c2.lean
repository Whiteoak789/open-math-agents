-- corrects: oeis-a143105
import Mathlib

/-!
# Infinitude of the degrees where the Lebl--Lichtblau construction fails

Source: OEIS A143105, https://oeis.org/A143105 (OEIS Foundation, CC BY-SA 4.0),
and J. Lebl and D. Lichtblau, *Uniqueness of certain polynomials constant on a
hyperplane*, arXiv:0808.0284, sections 7--8, equations (19)--(22).

The OEIS entry records:

  It is unknown if this sequence is infinite (conjectured to be so). Furthermore A143106 is
  definitely a subsequence of this sequence, but it is unknown if the two are in fact equal.

The literal OEIS NAME has two defects. First, it omits the negation: it describes the odd
degrees for which the construction *succeeds*, whereas the data and comments describe the
odd degrees where the construction fails to give a new noninvariant mapping. Second, its
displayed recurrence contains the malformed argument `g_{n+1}(x+y)` in place of
`g_{n+1}(x,y)`, and the resulting polynomials `g_k = S_{2k+1}` have odd degree `2k+1`; the
symbols `g_d` and `g_m` in the NAME therefore do not match the degree indexes used by the
construction. The corrected construction uses the power-sum recurrence `S_0 = 2`,
`S_1 = x`, `S_{n+2} = x S_{n+1} + y S_n`. For odd `d` the group invariant sharp polynomial
is `f_d = S_d + y^d`; for even `m` the auxiliary polynomial is `f_m = S_m - y^m`. The
negative pure `y^m` term is essential for the construction.

The construction is applied exactly once, with one even `m` satisfying `2 ≤ m < d`, one
scalar `c > 0`, and one monomial `x^j y^k`:

  P = f_d - c x^j y^k (f_m - 1).

A successful one-step construction requires `P` to be a new sharp polynomial: it has degree
`d`, all coefficients are nonnegative, it differs from `f_d` and from the polynomial obtained
by swapping `x` and `y`, and it has at most `(d + 3) / 2` terms. The scalar may be taken
rational: nonnegativity forces `j + m + 2k = d`, and the support bound forces two exact
coefficient matches of integer-coefficient polynomials, so `c` is a ratio of positive
integers. Under nonnegativity the original two-common-monomials condition is equivalent to
these requirements; in particular the support bound forces two cancellations.

It is conjectured in Lebl--Lichtblau, arXiv:0808.0284, section 7, that infinitely many odd
degrees fail this construction; the conjecture is not proved in the cited literature. The
statement below is that conjecture; it does not mention the distinct uniqueness sequence
A143106.

The previous `statements/oeis-a143105.lean` hard-coded a finite list of 55 entries,
ending with the corrupted value `48` (a truncation of `489`, with `501` missing), and its
`main` asserted only `∀ n < 54, a n % 2 = 1`; it did not express the polynomial
construction or the infinitude question.
-/

namespace OMA.S_oeis_a143105_c2

/-- Two-variable polynomials over `ℚ`, with `X 0 = x` and `X 1 = y`. -/
abbrev Poly := MvPolynomial (Fin 2) ℚ

/-- The variable `x`. -/
noncomputable def x : Poly := MvPolynomial.X 0

/-- The variable `y`. -/
noncomputable def y : Poly := MvPolynomial.X 1

/-- Power sums `S_n = α^n + β^n`, where `α + β = x` and `αβ = -y`. -/
noncomputable def S : ℕ → Poly
  | 0 => 2
  | 1 => x
  | n + 2 => x * S (n + 1) + y * S n

/-- The degree-`n` polynomial `f_n = S_n + (-1)^(n+1) y^n`.
For odd `d` this is `S_d + y^d`; for even `m` this is `S_m - y^m`. -/
noncomputable def f (n : ℕ) : Poly :=
  S n + MvPolynomial.C ((-1 : ℚ) ^ (n + 1)) * y ^ n

/-- Every coefficient of `P` is nonnegative. -/
def NonnegCoeffs (P : Poly) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, 0 ≤ MvPolynomial.coeff e P

/-- Exchange the variables `x` and `y`. -/
noncomputable def swapXY (P : Poly) : Poly :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P

/-- One application of Lebl--Lichtblau equation (22):
`P = f_d - c x^j y^k (f_m - 1)`. -/
noncomputable def constructed (d m j k : ℕ) (c : ℚ) : Poly :=
  f d - MvPolynomial.C c * x ^ j * y ^ k * (f m - 1)

/-- The explicit success conditions for a one-step construction. -/
def ConstructionSuccess (d m j k : ℕ) (c : ℚ) : Prop :=
  Odd d ∧ 2 ≤ m ∧ Even m ∧ m < d ∧ 0 < c ∧
  let P := constructed d m j k c
  NonnegCoeffs P ∧
  P ≠ f d ∧
  P ≠ swapXY (f d) ∧
  MvPolynomial.totalDegree P = d ∧
  P.support.card ≤ (d + 3) / 2

/-- A143105: odd degrees for which no successful one-step construction exists. -/
def IsA143105 (d : ℕ) : Prop :=
  Odd d ∧ ¬ ∃ m j k : ℕ, ∃ c : ℚ, ConstructionSuccess d m j k c

/-- OEIS A143105 is infinite (conjectured by Lebl--Lichtblau, arXiv:0808.0284, section 7). -/
theorem main : Set.Infinite {d : ℕ | IsA143105 d} := by
  sorry

end OMA.S_oeis_a143105_c2
