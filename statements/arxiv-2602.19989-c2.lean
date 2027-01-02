-- corrects: arxiv-2602.19989
import Mathlib

/-!
# Graham's rearrangement conjecture for all abelian groups

Source: https://arxiv.org/abs/2602.19989 (version 1), abstract: "A famous conjecture of Graham
asserts that every set A ⊆ ℤ_p \ {0} can be ordered so that all partial sums are distinct. Although
this conjecture was recently proved for sufficiently large primes [...], it remains open for general
abelian groups, even in the cyclic case ℤ_k."

**What was wrong.** The statement was Theorem 1.3, which is proved in the source: the claim for
cyclic groups ℤ_k and sets with at most exp(c (log p)^(1/3)) elements, where p is the least prime
factor of k.

**What changed.** The conjecture is stated for all abelian groups and all finite sets A without 0.

Notes.
* The partial sums are a₁, a₁ + a₂, ..., a₁ + ... + a_n, with at least one term. An ordering for
  which they are distinct is called valid in the source. One of them may be 0. The name of Alspach
  is also used for this conjecture (for finite abelian groups).
* State of the question: it is proved for |A| ≤ 20 (https://arxiv.org/abs/2603.20961, Theorem 1.4)
  and for all sets with at least n₀ elements, where n₀ is an absolute constant
  (https://arxiv.org/abs/2610.34424, Theorem 1.6, and https://arxiv.org/abs/2610.40712,
  Theorem 1.5). The sizes between these bounds are open.
-/

namespace OMA.S_arxiv_2602_19989_c2

/-- The list contains each element of A once, and its nonempty initial segments have distinct
sums. -/
def IsValidOrdering {G : Type} [AddCommGroup G] (A : Finset G) (l : List G) : Prop :=
  l.Nodup ∧ (∀ x : G, x ∈ l ↔ x ∈ A) ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ l.length → (l.take i).sum ≠ (l.take j).sum

/-- Each finite set of nonzero elements of an abelian group has a valid ordering. -/
theorem main : ∀ (G : Type) [AddCommGroup G] (A : Finset G), 0 ∉ A →
    ∃ l : List G, IsValidOrdering A l := by
  sorry

end OMA.S_arxiv_2602_19989_c2
