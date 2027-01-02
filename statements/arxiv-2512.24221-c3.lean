-- corrects: arxiv-2512.24221-c2
import Mathlib

/-!
# Grundy values of Node-Kayles on level-regular trees are eventually periodic with period 2

Source: Nuttanon Songsuwan, *Grundy Values of Node-Kayles on Level-Regular Trees*,
https://arxiv.org/abs/2512.24221, abstract and Section 4, Conjecture 1: for all `a_1, ..., a_{i-1}`
and `a_{i+1}, ..., a_d`, the sequence which sends `n` to the Grundy value of
`T(a_1, ..., a_{i-1}, n, a_{i+1}, ..., a_d)` is eventually periodic with period 2.

**What was wrong.** The earlier edition is a partial answer: the Grundy value of Node-Kayles on a
set of isolated vertices and on the trees `T(a)` of depth one. The conjecture was not stated.

**What changed.** `main` is Conjecture 1, for every depth and every level. The Grundy value is
defined as before.

Notes.
* In Node-Kayles a move chooses a vertex, and deletes it with all its neighbours. The Grundy value
  of a position is the least natural number that is not the Grundy value of a position after one
  move.
* `T(a_1, ..., a_d)` is the rooted tree in which each vertex at level `i - 1` has exactly `a_i`
  children, all `a_i` being positive (Definition 1). A vertex is written here as the list of the
  choices made on the way from the root, so the root is the empty list, and the children of `v` are
  the lists `v ++ [k]`. The list `a` may be empty: then the tree is one vertex.
* The sequence is eventually periodic with period 2 when its values at `n` and at `n + 2` are the
  same for all large `n`.
* The source proves the conjecture for depth at most two, and for the last level `i = d`. Its
  Conjecture 3, on runs of ones, is another question and is not stated here.
-/

namespace OMA.S_arxiv_2512_24221_c3

/-- The least natural number outside a finite set. -/
noncomputable def mex (s : Finset ℕ) : ℕ := sInf {n | n ∉ s}

open Classical in
/-- The position after a move at `v`: delete `v` and its neighbours. -/
noncomputable def move {α : Type} (G : SimpleGraph α) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)

open Classical in
/-- The Grundy value of Node-Kayles on the graph induced by `G` on `S`. -/
noncomputable def grundy {α : Type} (G : SimpleGraph α) (S : Finset α) : ℕ :=
  mex (S.attach.image (fun v => grundy G (move G S v.1)))
termination_by S.card
decreasing_by
  have h : move G S v.1 ⊂ S := by
    unfold move
    exact Finset.filter_ssubset.mpr ⟨v.1, v.2, fun h => h.1 rfl⟩
  exact Finset.card_lt_card h

/-- Two lists are adjacent when one of them is the other one with one more entry at the end. -/
def childGraph : SimpleGraph (List ℕ) :=
  SimpleGraph.fromRel fun v w => ∃ k : ℕ, w = v ++ [k]

/-- The vertices of the level-regular tree `T(a)`. -/
def levelTree : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | n :: s => insert [] ((Finset.range n ×ˢ levelTree s).image fun p => p.1 :: p.2)

/-- The Grundy value of Node-Kayles on the level-regular tree `T(a)`. -/
noncomputable def value (a : List ℕ) : ℕ := grundy childGraph (levelTree a)

/-- **Conjecture 1.** In each branching parameter, the Grundy values of the level-regular trees are
eventually periodic with period 2. -/
theorem main : ∀ s t : List ℕ, (∀ x ∈ s, 0 < x) → (∀ x ∈ t, 0 < x) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → value (s ++ (n + 2) :: t) = value (s ++ n :: t) := by sorry

end OMA.S_arxiv_2512_24221_c3
