-- corrects: arxiv-2406.14321
import Mathlib

/-!
# The error in MacMahon's formula for higher dimensional partitions

Source: https://arxiv.org/abs/2406.14321 (version 1), Section 9.3, Conjecture 9.6
(Conjecture 1.6 in the Introduction; Conjecture 8.7 in the version printed in
Proc. London Math. Soc. 132 (2026), e70140): "For every d ≥ 6 there exists an irreducible
  polynomial r_d(t) ∈ ℚ[t] of degree d - 6
such that ε_d(n) = C(n, 4) r_d(n) for all n ≥ 1." Here ε_d(n) = C(d + n - 3, n - 2) - χ(Ω^n_d).

**What was wrong.** The statement was a set of identities for Gaussian binomials (Proposition 4.4
to Corollary 4.7 of the source), which are proved there. Partitions did not appear.

**What changed.** Conjecture 9.6 is stated.

Notes.
* An (n - 1)-dimensional partition of d is a set of d points of ℕⁿ that contains with each point x
  all points y ≤ x (Definition 9.5 of the source). Their number is `partitions n d`.
* By (9.8) of the source the numbers c_d = χ(Ω^n_d) are given by
  ∑ partitions n d t^d = ∏_{d > 0} (1 - t^d)^(-c_d). The logarithmic derivative of this identity is
  d * partitions n d = ∑_{k = 1}^{d} (∑_{e ∣ k} e c_e) * partitions n (d - k). The term k = d
  contains d c_d with the coefficient 1, so these equations have exactly one solution c, which
  `IsExponent` describes.
* The binomial C(d + n - 3, n - 2) is written C(d + n - 3, d - 1). For n ≥ 2 the two are equal, and
  for n = 1 both are 0 in the source's convention (there ε_d(1) = 0). With d ≥ 6 and n ≥ 1 no
  subtraction of natural numbers is cut off.
* For d = 6 the polynomial has the degree 0. In Lean a constant is not irreducible, so for d = 6
  the statement asks only for a constant that is not 0. The constant is 1.
* Values for n = 4, 5: ε_6 = 1, 5, ε_7 = 2, 15, ε_8 = 2, 29. So r_7(n) = n - 2.
* The source checks the conjecture by computer for d ≤ 26 (d ≤ 30 in the printed version).
-/

namespace OMA.S_arxiv_2406_14321_c2

/-- The number of (n - 1)-dimensional partitions of d. -/
noncomputable def partitions (n d : ℕ) : ℕ :=
  Nat.card {A : Finset (Fin n → ℕ) // A.card = d ∧ ∀ x ∈ A, ∀ y : Fin n → ℕ, y ≤ x → y ∈ A}

/-- c d is the exponent χ(Ω^n_d): the generating function of the (n - 1)-dimensional partitions is
the product of the powers (1 - t^d)^(-c d), written by the logarithmic derivative. -/
def IsExponent (n : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℚ) * (partitions n d : ℚ) =
    ∑ k ∈ Finset.Icc 1 d, (∑ e ∈ k.divisors, (e : ℚ) * c e) * (partitions n (d - k) : ℚ)

/-- The error in MacMahon's formula is C(n, 4) times an irreducible polynomial of degree d - 6. -/
theorem main : ∀ c : ℕ → ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → IsExponent n (c n)) →
    ∀ d : ℕ, 6 ≤ d → ∃ r : Polynomial ℚ,
      r ≠ 0 ∧ r.natDegree = d - 6 ∧ (7 ≤ d → Irreducible r) ∧
      ∀ n : ℕ, 1 ≤ n →
        ((d + n - 3).choose (d - 1) : ℚ) - c n d = (n.choose 4 : ℚ) * r.eval (n : ℚ) := by
  sorry

end OMA.S_arxiv_2406_14321_c2
