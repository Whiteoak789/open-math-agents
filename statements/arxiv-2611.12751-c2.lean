-- corrects: arxiv-2611.12751
import Mathlib

/-!
# Weak k-booleanness is a pattern avoidance condition

Source: https://arxiv.org/abs/2611.12751 (Josephine Hlavinka, Functorial Homological Mirror Symmetry
for Acyclic Cluster Varieties), Definition 5.2 and Conjecture 5.5: "A permutation w ∈ S_n [...] is
called weak k-boolean if there exists a reduced word for w [...] which only uses each elementary
transposition s_1, ..., s_{n-1} [...] at most k times." "Conjecture 5.5. Weak k-booleanness is a
pattern avoidance condition."

**What was wrong.** The statement was Lemma 3.15 of the source, a splitting of lattices that the
source proves on the way to its main theorem. It is not a question of the source.

**What changed.** Conjecture 5.5 is stated, for every k ≥ 1. The other conjectures of the source
(1.3 and 1.4) are about Fukaya categories of cluster varieties and are not stated here.

Notes.
* A pattern avoidance condition is a property of permutations of all sizes that holds exactly for
  the permutations which contain no member of some fixed set of patterns. The set may be infinite:
  the source expects infinitely many forbidden patterns for k = 3.
* The source notes the case k = 1 as known (boolean permutations) and proves the case k = 2
  (Lemma 5.4). The cases k ≥ 3 are open.
* Positions and values are counted from 0. The letter i stands for the transposition of i and i + 1.
-/

namespace OMA.S_arxiv_2611_12751_c2

/-- The elementary transposition of i and i + 1 in the permutations of n letters
(the identity when i + 1 is not a letter; such i are excluded from words below). -/
def simple (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 1

/-- The list l of letters is a word for w. -/
def IsWord {n : ℕ} (l : List ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  (∀ i ∈ l, i + 1 < n) ∧ (l.map (simple n)).prod = w

/-- A reduced word is a word of least length. -/
def IsReducedWord {n : ℕ} (l : List ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  IsWord l w ∧ ∀ l' : List ℕ, IsWord l' w → l.length ≤ l'.length

/-- Some reduced word of w uses each elementary transposition at most k times. -/
def WeakBoolean (k : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ l : List ℕ, IsReducedWord l w ∧ ∀ i : ℕ, l.count i ≤ k

/-- The one-line notation of w has a subsequence in the same relative order as that of p. -/
def Contains {n m : ℕ} (w : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin m)) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j : Fin m, p i < p j ↔ w (f i) < w (f j)

/-- Conjecture 5.5: for each k there is a set of patterns such that a permutation is weak k-boolean
exactly when it contains none of them. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ B : Set (Σ m : ℕ, Equiv.Perm (Fin m)),
    ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), WeakBoolean k w ↔ ∀ p ∈ B, ¬ Contains w p.2 := by sorry

end OMA.S_arxiv_2611_12751_c2
