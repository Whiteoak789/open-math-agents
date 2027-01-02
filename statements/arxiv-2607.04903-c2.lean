-- corrects: arxiv-2607.04903
import Mathlib

/-!
# Partition regularity of a x² + b y² = c z²

Source: https://arxiv.org/abs/2607.04903 (Pythagorean triples in level sets of completely
multiplicative functions), version 2, Conjecture 1.3: "Given coefficients a, b, c ∈ ℕ, the equation
ax² + by² = cz² is partition regular if and only if c ∈ {a, b, a + b}."

**What was wrong.** The statement was Theorem 1.2 of the source, on finitely many completely
multiplicative functions, which the source proves.

**What changed.** Conjecture 1.3 is stated. The source says that the condition on c is necessary and
that it is open whether it is sufficient. The case a = b = c = 1 is its Conjecture 1.1, the question
of Erdős and Graham on Pythagorean triples.

Notes.
* ℕ is the set of positive integers in the source, so the coefficients and the unknowns are positive.
* When c = a + b, x = y = z is always a solution and every colouring has a monochromatic one. So x, y
  and z are asked to be distinct, the usual convention for these equations. The source does not
  write this word. When c = a or c = b and the three unknowns are not distinct, the equation still
  asks for a true solution, and the conjecture for distinct unknowns implies the one without this
  condition.
-/

namespace OMA.S_arxiv_2607_04903_c2

/-- Every finite colouring of the positive integers has a monochromatic solution of
a x² + b y² = c z² with x, y, z distinct. -/
def PartitionRegular (a b c : ℕ) : Prop :=
  ∀ (r : ℕ) (color : ℕ → Fin r), ∃ x y z : ℕ,
    0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      a * x ^ 2 + b * y ^ 2 = c * z ^ 2 ∧ color x = color y ∧ color y = color z

/-- The equation is partition regular exactly when c is a, b or a + b. -/
theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    (PartitionRegular a b c ↔ c = a ∨ c = b ∨ c = a + b) := by sorry

end OMA.S_arxiv_2607_04903_c2
