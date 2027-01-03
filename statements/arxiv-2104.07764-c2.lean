-- corrects: arxiv-2104.07764
import Mathlib

/-!
# When is the list switch homomorphism problem of a pr-graph easy?

Source: Hyobin Kim and Mark Siggers, "Towards a dichotomy for the list switch homomorphism
problem for signed graphs", https://arxiv.org/abs/2104.07764 (version 4), Conjecture 1.2: "For a
pr-graph H, the following are equivalent. (i) B_H has no invertible pairs and no chains. (ii) B_H
has a special bipartite-min ordering. (iii) S_H has a semi-conservative WNU-polymorphism."

**What was wrong.** The old statement was Conjecture 1.3, a stronger form in which the ordering in
(ii) must be the same on the two sides of B_H. That form fails for a very small reason: a single
red edge between two vertices without loops has no such ordering. This says nothing about
Conjecture 1.2, the main conjecture of the source.

**What changed.** In (ii) the two sides of B_H are now ordered independently, as in Conjecture 1.2.
The rest is as before.

Notes.
* A pr-graph has red and purple edges, and loops are allowed. As in Section 5 of the source, the
  graph is taken after the switching that removes all pure blue edges. `red` is the relation "red
  or purple", so a pure red edge is `red` and not `purple`.
* B_H is the bipartite resolution: two copies of the vertex set, with edges only between them.
* A special bipartite-min ordering is an ordering of each side with the underbar property (2), such
  that for every vertex its purple neighbours come before its other neighbours (Definition 5.1).
* S_H is the switching graph (Definition 2.3). A polymorphism is semi-conservative when it
  preserves every set of vertices that is closed under the switch map.
* Known: the source proves the conjecture when every vertex has a loop, and arXiv:2206.01068
  proves it for bipartite graphs. The question is about all pr-graphs.
-/

namespace OMA.S_arxiv_2104_07764_c2

/-- A pr-graph on `Fin n`; `red` means red or purple. -/
structure PrGraph (n : ℕ) where
  red : Fin n → Fin n → Prop
  purple : Fin n → Fin n → Prop
  redSymm : ∀ x y, red x y → red y x
  purpleSymm : ∀ x y, purple x y → purple y x
  purpleRed : ∀ ⦃x y⦄, purple x y → red x y

abbrev BipartiteVertex (n : ℕ) := Bool × Fin n
abbrev SwitchVertex (n : ℕ) := Fin n × Bool

def PrGraph.bipEdge {n : ℕ} (H : PrGraph n) (u v : BipartiteVertex n) : Prop :=
  u.1 ≠ v.1 ∧ H.red u.2 v.2

def PrGraph.bipPurple {n : ℕ} (H : PrGraph n) (u v : BipartiteVertex n) : Prop :=
  u.1 ≠ v.1 ∧ H.purple u.2 v.2

def PrGraph.avoids {n : ℕ} (H : PrGraph n)
    (u v : BipartiteVertex n × BipartiteVertex n) : Prop :=
  H.bipEdge u.1 v.1 ∧ H.bipEdge u.2 v.2 ∧ ¬ H.bipEdge u.1 v.2

def PrGraph.InvertiblePair {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ u v : BipartiteVertex n, u ≠ v ∧ u.1 = v.1 ∧
    Relation.ReflTransGen H.avoids (u, v) (v, u) ∧
    Relation.ReflTransGen H.avoids (v, u) (u, v)

def PrGraph.Chain {n : ℕ} (H : PrGraph n) : Prop :=
  let single := fun u v => H.bipEdge u v ∧ ¬ H.bipPurple u v
  ∃ (m : ℕ) (u d : ℕ → BipartiteVertex n), 1 ≤ m ∧
    u 0 = d 0 ∧ u m = d m ∧
    single (u 0) (u 1) ∧ single (d (m - 1)) (d m) ∧
    H.bipPurple (d 0) (d 1) ∧ H.bipPurple (u (m - 1)) (u m) ∧
    ∀ i, 1 ≤ i → i + 1 < m →
      (H.bipEdge (u i) (u (i + 1)) ∧ H.bipEdge (d i) (d (i + 1)) ∧
        ¬ H.bipEdge (d i) (u (i + 1))) ∨
      (H.bipPurple (u i) (u (i + 1)) ∧ H.bipPurple (d i) (d (i + 1)) ∧
        ¬ H.bipPurple (d i) (u (i + 1)))

/-- B_H has a special bipartite-min ordering; `rank p` is the ordering of side `p`. -/
def PrGraph.SpecialMin {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ rank : Bool → Equiv.Perm (Fin n),
    (∀ a b c d : Fin n, rank false a ≤ rank false b → rank true c ≤ rank true d →
      H.red a d → H.red b c → H.red a c) ∧
    ∀ p a b c, H.purple a b → H.red a c → ¬ H.purple a c →
      rank p b < rank p c

def PrGraph.switchRed {n : ℕ} (H : PrGraph n) (u v : SwitchVertex n) : Prop :=
  if u.2 = v.2 then H.red u.1 v.1 else H.purple u.1 v.1

def PrGraph.switchBlue {n : ℕ} (H : PrGraph n) (u v : SwitchVertex n) : Prop :=
  if u.2 = v.2 then H.purple u.1 v.1 else H.red u.1 v.1

/-- Semi-conservativity is preservation of all lists closed under the switch map. -/
def PrGraph.HasSemiConservativeWNU {n : ℕ} (H : PrGraph n) : Prop :=
  ∃ (k : ℕ) (φ : (Fin k → SwitchVertex n) → SwitchVertex n), 3 ≤ k ∧
    (∀ s t, (∀ i, H.switchRed (s i) (t i)) → H.switchRed (φ s) (φ t)) ∧
    (∀ s t, (∀ i, H.switchBlue (s i) (t i)) → H.switchBlue (φ s) (φ t)) ∧
    (∀ s, ∃ i, (φ s).1 = (s i).1) ∧
    (∀ x, φ (fun _ => x) = x) ∧
    ∀ (x y : SwitchVertex n) (i j : Fin k),
      φ (Function.update (fun _ => x) i y) =
        φ (Function.update (fun _ => x) j y)

/-- Conjecture 1.2 of the source: conditions (i), (ii) and (iii) are equivalent. -/
theorem main : ∀ (n : ℕ) (H : PrGraph n),
    ((¬ H.InvertiblePair ∧ ¬ H.Chain) ↔ H.SpecialMin) ∧
      (H.SpecialMin ↔ H.HasSemiConservativeWNU) := by sorry

end OMA.S_arxiv_2104_07764_c2
