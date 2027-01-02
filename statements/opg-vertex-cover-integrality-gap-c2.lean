-- corrects: opg-vertex-cover-integrality-gap
import Mathlib

/-!
# Vertex-cover integrality gap

Source: https://www.openproblemgarden.org/op/vertex_cover_integrality_gap , Conjecture: "For every
ε > 0 there is δ > 0 such that, for every large n, there are n-vertex graphs G and H such that
G ≡^C_{δn} H and vc(G) ≥ (2 - ε) · vc(H)." Authors of the problem: A. Atserias and A. Dawar.

**What was wrong.** Graphs without edges were allowed. With G = H the graph without edges, both
vertex covers have size 0, the inequality is 0 ≥ 0, and the statement is trivially true. A gap of
2 - ε is a ratio of two vertex-cover numbers, so vc(H) has to be positive.

**What changed.** The condition 0 < vc(H) is added, that is, H has at least one edge. The
definitions are those of the first statement.

Notes.
* ≡^C_k is indistinguishability in first-order logic with counting quantifiers and k variables. It
  is given by Hella's bijective pebble game with k pairs of pebbles: Duplicator has a winning
  strategy, which is a set W of positions that contains the empty one, consists of partial
  isomorphisms, and is closed under the moves of Spoiler.
* k is the integer part of δ n. "For every large n" means for all n from some N on, and N may
  depend on ε and δ.
* vc(G) is the minimum size of a vertex cover.
* For ε ≥ 1 the statement is easy, with G = H. The question is about small ε.
* The source recalls that G ≡^C_3 H implies vc(G) ≤ 2 vc(H), so that 2 is the largest possible gap.
* In the report of Dagstuhl Seminar 17361 (2017), https://doi.org/10.4230/dagrep.7.9.1 , Atserias
  gives a weaker form, with a fixed number k of variables, as open already for k = 3.
-/

namespace OMA.S_opg_vertex_cover_integrality_gap_c2

open SimpleGraph

variable {n : ℕ}

/-- A position: for each pebble pair, either unplaced or placed on `(a, b)`. -/
abbrev Position (n k : ℕ) := Fin k → Option (Fin n × Fin n)

/-- The pebbled pairs form a partial isomorphism from `G` to `H`. -/
def PartialIso (G H : SimpleGraph (Fin n)) {k : ℕ} (p : Position n k) : Prop :=
  ∀ i j a b a' b', p i = some (a, b) → p j = some (a', b') →
    (a = a' ↔ b = b') ∧ (G.Adj a a' ↔ H.Adj b b')

/-- `G ≡^C_k H`, via the bijective `k`-pebble game. -/
def CountingEquiv (k : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ W : Set (Position n k), (fun _ => none) ∈ W ∧
    (∀ p ∈ W, PartialIso G H p) ∧
    ∀ p ∈ W, ∀ i : Fin k, ∃ f : Fin n ≃ Fin n,
      ∀ v : Fin n, Function.update p i (some (v, f v)) ∈ W

/-- Minimum vertex cover size. -/
noncomputable def vc (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {c | ∃ C : Finset (Fin n), C.card = c ∧ ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C}

/-- Atserias-Dawar conjecture, for graphs H with a positive vertex-cover number. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ G H : SimpleGraph (Fin n), CountingEquiv ⌊δ * n⌋₊ G H ∧
        0 < vc H ∧ (2 - ε) * (vc H : ℝ) ≤ vc G := by sorry

end OMA.S_opg_vertex_cover_integrality_gap_c2
