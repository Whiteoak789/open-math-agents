-- corrects: arxiv-1901.03555
import Mathlib

/-!
# Representable star-regular rings are directly finite

Source: https://arxiv.org/abs/1901.03555 (version 8), Section 0 (Erratum): "To the best of this
authors knowledge, the problem of direct finiteness remains open for the class of ∗-regular rings as
well as for its subclass of representables". The abstract says the same of the sufficient condition:
"it remains open whether this condition can be used to establish direct finiteness of R".

**What was wrong.** The statement was the sufficient condition (∗) for a unit, which the source
proves (Proposition 4). Direct finiteness did not occur in it.

**What changed.** The open question itself is stated, with the answer yes: every representable
∗-regular ring is directly finite. Earlier versions of the source claimed this as a theorem.

Notes. The definitions are those of Section 2 of the source.
* The source does not say which answer is expected. A counterexample that its author announced in
  2024 (arXiv:2408.16437) was withdrawn. A correct counterexample would also be an answer.
* A ring R (with unit) is regular if for every a there is x with a x a = a. A regular ring with
  involution is ∗-regular if x x* = 0 only for x = 0.
* R is directly finite if s r = 1 implies r s = 1.
* F is a division ring with involution, and V is an F-vector space with a non-degenerate
  sesquilinear form that is orthosymmetric: ⟨v, w⟩ = 0 iff ⟨w, v⟩ = 0. A representation of R is an
  injective homomorphism of R into the endomorphisms of V that turns the involution into the
  adjoint.
* V is a left vector space here and a right vector space in the source. This is the same after F is
  replaced by the opposite ring. The form is linear in the second variable.
* The source asks for dim V > 1. If dim V is at most 1, then R is the zero ring or has no zero
  divisors, so the statement holds there and nothing is added.
* The swap of the two factors of S × S^op is an involution that is not proper (x x* = 0 for
  x = (1, 0)), so the known example in the source, which is not finite, is not a counterexample.
-/

namespace OMA.S_arxiv_1901_03555_c2

/-- A non-degenerate orthosymmetric sesquilinear form on the vector space V. -/
structure Form (F V : Type*) [DivisionRing F] [StarRing F] [AddCommGroup V] [Module F V] where
  pair : V → V → F
  add_left : ∀ x y z, pair (x + y) z = pair x z + pair y z
  add_right : ∀ x y z, pair x (y + z) = pair x y + pair x z
  smul_left : ∀ (c : F) x y, pair (c • x) y = pair x y * star c
  smul_right : ∀ (c : F) x y, pair x (c • y) = c * pair x y
  orthosym : ∀ x y, pair x y = 0 ↔ pair y x = 0
  nondegenerate : ∀ y, (∀ x, pair x y = 0) → y = 0

/-- A representable ∗-regular ring is directly finite. -/
theorem main :
    ∀ (F R V : Type*) [DivisionRing F] [StarRing F] [Ring R] [StarRing R]
      [AddCommGroup V] [Module F V] (B : Form F V) (ρ : R →+* Module.End F V),
      Function.Injective ρ →
      (∀ (r : R) (x y : V), B.pair (ρ r x) y = B.pair x (ρ (star r) y)) →
      (∀ a : R, ∃ x, a * x * a = a) →
      (∀ x : R, x * star x = 0 → x = 0) →
      ∀ r s : R, s * r = 1 → r * s = 1 := by
  sorry

end OMA.S_arxiv_1901_03555_c2
