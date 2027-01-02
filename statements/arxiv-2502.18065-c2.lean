-- corrects: arxiv-2502.18065
import Mathlib

/-!
# Bounded merge-width, bounded flip-width and the dense analogue of bounded expansion

Source: https://arxiv.org/abs/2502.18065 (v2), J. Dreier and S. Toruńczyk, Merge-width and
first-order model checking, Conjecture 1.17:
"The following conditions are equivalent for a graph class C:
1. C has bounded merge-width, 2. C has bounded flip-width,
3. C is in the dense analogue of bounded expansion."
The paper adds: (1)→(2) is Theorem 1.7, (2)→(3) is known, (3)→(2) was conjectured before, and "We
propose the stronger conjecture, (3)→(1)."

**What was wrong.** The first statement had only the conditions 1 and 2. The condition 3, and with it
the stronger conjecture (3)→(1), was left out.

**What changed.** All three conditions are stated.

Notes.
* C is in the dense analogue of bounded expansion if every weakly sparse class D such that C
  transduces D has bounded expansion; the paper says that in this context this is the same as bounded
  degeneracy of D, and this form is used. Weakly sparse means: some K_{t,t} is not a subgraph.
* C transduces D if there is one first-order formula φ(x, y) in the edge relation and finitely many
  unary relations such that each graph of D is made from a graph G of C: choose the unary relations
  on G, choose a set W of vertices, and join u ≠ v in W when φ(u, v) holds. The injective map `e`
  below is the choice of W.
* In `Formula` the variables are natural numbers: variable 0 is x, and each other free variable is
  y.
* A graph class is a property of graphs on the sets Fin (n + 1). Isomorphic copies need not be in the
  class; merge-width, flip-width and transductions do not depend on the labels.
* Merge-width is Definitions 3.1 and 3.2 (merge sequences). Flip-width is the game of Section 7.3.
* Known: the three conditions are equivalent for weakly sparse classes and for classes of ordered
  graphs (Corollaries 1.8 and 1.9). The equivalence of 1 and 2 was proved for the first statement.
-/

namespace OMA.S_arxiv_2502_18065_c2

def Within {V : Type} (H : SimpleGraph V) (r : ℕ) (v w : V) : Prop :=
  ∃ p : H.Walk v w, p.length ≤ r

/-- A flip changes adjacency on all distinct pairs in the same chosen
pair of blocks, with at most `k` nonempty blocks. -/
def IsFlip {V : Type} (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (P : V → V) (flip : V → V → Bool),
    (Set.range P).ncard ≤ k ∧
    ∀ v w, v ≠ w →
      (H.Adj v w ↔ if flip (P v) (P w) then ¬ G.Adj v w else G.Adj v w)

/-- The runner moves in the previous graph and is caught if isolated
in the new flip. Every announced graph is a flip of the original. -/
def WinsIn {V : Type} (G : SimpleGraph V) (r k : ℕ) :
    ℕ → SimpleGraph V → V → Prop
  | 0, _, _ => False
  | t + 1, previous, v =>
    ∃ next : SimpleGraph V, IsFlip G next k ∧
      ∀ w, Within previous r v w →
        (∀ z, ¬ next.Adj w z) ∨ WinsIn G r k t next w

def HasFlipWidth {V : Type} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∀ v, ∃ t, WinsIn G r k t G v

/-- The adjacency of unresolved pairs depends only on their two blocks. -/
def UniformUnresolved {V : Type} (G R : SimpleGraph V) (P : V → V) : Prop :=
  ∃ defaultAdj : V → V → Bool,
    ∀ v w, v ≠ w → ¬ R.Adj v w → (G.Adj v w ↔ defaultAdj (P v) (P w) = true)

/-- The graph of resolved pairs is monotone. At each transition the
width counts old blocks reachable using the new resolved pairs. -/
def HasMergeWidth {V : Type} (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ (t : ℕ) (P : Fin (t + 1) → V → V) (R : Fin (t + 1) → SimpleGraph V),
    Function.Injective (P 0) ∧
    (∀ v w, P (Fin.last t) v = P (Fin.last t) w) ∧
    (∀ i, UniformUnresolved G (R i) (P i)) ∧
    ∀ i : Fin t,
      R i.castSucc ≤ R i.succ ∧
      (∀ v w, P i.castSucc v = P i.castSucc w → P i.succ v = P i.succ w) ∧
      ∀ v, (P i.castSucc '' {w | Within (R i.succ) r v w}).ncard ≤ k

/-- The class `C` has bounded flip-width. -/
def BoundedFlipWidth (C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasFlipWidth G r k

/-- The class `C` has bounded merge-width. -/
def BoundedMergeWidth (C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ n G, C n G → HasMergeWidth G r k

/-- First-order formulas in the edge relation, equality and `c` unary relations. -/
inductive Formula (c : ℕ) : Type
  | edge (i j : ℕ) : Formula c
  | eq (i j : ℕ) : Formula c
  | color (a : Fin c) (i : ℕ) : Formula c
  | neg (φ : Formula c) : Formula c
  | and (φ ψ : Formula c) : Formula c
  | ex (i : ℕ) (φ : Formula c) : Formula c

/-- The formula holds in the graph `G` with the unary relations `U`, for the values `s` of the
variables. -/
def Formula.Holds {V : Type} (G : SimpleGraph V) {c : ℕ} (U : Fin c → Set V) :
    Formula c → (ℕ → V) → Prop
  | .edge i j, s => G.Adj (s i) (s j)
  | .eq i j, s => s i = s j
  | .color a i, s => s i ∈ U a
  | .neg φ, s => ¬ φ.Holds G U s
  | .and φ ψ, s => φ.Holds G U s ∧ ψ.Holds G U s
  | .ex i φ, s => ∃ v : V, φ.Holds G U (fun j => if j = i then v else s j)

/-- The class `C` transduces the class `D`. -/
def Transduces (C D : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∃ (c : ℕ) (φ : Formula c), ∀ m H, D m H → ∃ n G, C n G ∧
    ∃ (U : Fin c → Set (Fin (n + 1))) (e : Fin (m + 1) → Fin (n + 1)), Function.Injective e ∧
      ∀ u v, u ≠ v → (H.Adj u v ↔ φ.Holds G U (fun i => if i = 0 then e u else e v))

/-- Some biclique `K_{t,t}` is a subgraph of no graph of the class. -/
def WeaklySparse (D : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∃ t : ℕ, ∀ m H, D m H → ¬ ∃ A B : Finset (Fin (m + 1)),
    A.card = t ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, H.Adj a b

/-- There is a `d` such that every nonempty subset of every graph of the class has a vertex with at
most `d` neighbours in the subset. -/
def BoundedDegeneracy (D : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∃ d : ℕ, ∀ m H, D m H → ∀ S : Set (Fin (m + 1)), S.Nonempty →
    ∃ v ∈ S, {w | w ∈ S ∧ H.Adj v w}.ncard ≤ d

/-- The class `C` is in the dense analogue of bounded expansion. -/
def DenseBoundedExpansion (C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop) : Prop :=
  ∀ D : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    Transduces C D → WeaklySparse D → BoundedDegeneracy D

theorem main : ∀ C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop,
    (BoundedMergeWidth C ↔ BoundedFlipWidth C) ∧
    (BoundedFlipWidth C ↔ DenseBoundedExpansion C) := by sorry

end OMA.S_arxiv_2502_18065_c2
