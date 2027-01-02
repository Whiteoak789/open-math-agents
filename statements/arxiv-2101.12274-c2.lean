-- corrects: arxiv-2101.12274
import Mathlib

/-!
# Equicontinuity for the derivative nonlinear Schrödinger equation on the circle

Source: https://arxiv.org/abs/2101.12274 (version 2), Section 1, Conjecture 1.1: "For any Q ⊆ S that
is L²-bounded and equicontinuous, the totality of states reached by (DNLS) orbits originating from
Q" "is also L²-equicontinuous." Here "S denotes Schwartz class in the line case and" C^∞ "on the
torus."

**What was wrong.** The statement was a pair of elementary inequalities for complex logarithms and
products, which are used in proofs.

**What changed.** The conjecture is stated in the case of the circle ℝ/ℤ.

Notes.
* The case of the line is a theorem now (arXiv:2106.13333, Theorem 1.2). That paper says that the
  authors are unable to prove the analogue on the circle. So only the circle is left.
* (DNLS) is i q_t + q'' + i (|q|² q)' = 0. A function on the circle is a function on ℝ with
  period 1.
* The solutions are smooth, on a time interval (a, b) that contains 0. The source says, after the
  conjecture, that one can ask the question for as long as the orbits exist, and that the answer
  for such partial solutions settles the conjecture. Solutions for all times are contained in this:
  one restricts them to bounded intervals. By a later preprint (arXiv:2609.10005) the equation is
  globally well-posed in H¹ of the circle.
* A set Q is equicontinuous in L² if the supremum over q in Q of ∫ |q(x + h) - q(x)|² dx tends to
  0 for h → 0.
* The source proves the claim if all the integrals ∫ |q|² are less than a constant below 4π
  (Theorem 1.3).
-/

namespace OMA.S_arxiv_2101_12274_c2

/-- A smooth function q(t, x) on a time interval (a, b) that contains 0, with period 1 in x, which
solves the derivative nonlinear Schrödinger equation. -/
structure Solution where
  /-- the start of the time interval -/
  a : ℝ
  /-- the end of the time interval -/
  b : ℝ
  /-- the function q(t, x) -/
  q : ℝ → ℝ → ℂ
  a_neg : a < 0
  b_pos : 0 < b
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2)
    (Set.Ioo a b ×ˢ Set.univ)
  periodic : ∀ t ∈ Set.Ioo a b, ∀ x, q t (x + 1) = q t x
  equation : ∀ t ∈ Set.Ioo a b, ∀ x,
    Complex.I * deriv (fun s => q s x) t + deriv (deriv (q t)) x +
      Complex.I * deriv (fun y => ((‖q t y‖ ^ 2 : ℝ) : ℂ) * q t y) x = 0

/-- A family of functions of period 1, with index in ι, is equicontinuous in L². -/
def Equicontinuous {ι : Type} (u : ι → ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (i : ι) (h : ℝ), |h| < δ →
    ∫ x in (0 : ℝ)..1, ‖u i (x + h) - u i x‖ ^ 2 ≤ ε

/-- If the initial data of a set Q of solutions are bounded and equicontinuous in L², then all
states that these solutions reach are equicontinuous in L². -/
theorem main : ∀ Q : Set Solution,
    (∃ M : ℝ, ∀ s ∈ Q, ∫ x in (0 : ℝ)..1, ‖s.q 0 x‖ ^ 2 ≤ M) →
    Equicontinuous (fun s : Q => s.1.q 0) →
    Equicontinuous (fun p : {p : Solution × ℝ // p.1 ∈ Q ∧ p.2 ∈ Set.Ioo p.1.a p.1.b} =>
      p.1.1.q p.1.2) := by
  sorry

end OMA.S_arxiv_2101_12274_c2
