-- corrects: arxiv-1908.07946
import Mathlib

/-!
# Compactly presented subgroups of hyperbolic groups of asymptotic dimension at most 2

Source: https://arxiv.org/abs/1908.07946 (version 7), Introduction, Question 2: "Let G be a locally
compact hyperbolic group such that asdim G ≤ 2. Are compactly presented subgroups of G hyperbolic?"

**What was wrong.** The statement was Proposition 4.1 of the source, a proved fact on equivariant
maps between rational permutation modules. Nothing on subgroups, hyperbolicity or asymptotic
dimension was stated.

**What changed.** The question itself is stated, with the answer yes. The source proves it for
discrete groups (Theorem 1.6) and expects it for totally disconnected groups (Remark 1.7).

Notes.
* Hyperbolic, as in the source: the group has a continuous proper cocompact isometric action on some
  proper geodesic hyperbolic metric space. The space is not empty. Hyperbolicity of the space is the
  four-point condition, which is equivalent to thin triangles for geodesic spaces.
* A proper metric space has at most the cardinality of the continuum, so spaces in Type are enough.
* Subgroups are closed, as in Theorem 1.1 of the source. A subgroup that is locally compact for the
  induced topology is closed.
* Compactly presented: there is a compact generating set S such that all relations between elements
  of S follow from the relations of length at most N, for some N.
* asdim G ≤ 2 is written for the coarse structure of the locally compact group: for every compact K
  there are a colouring of G with 3 colours and a compact L such that two elements joined by a chain
  of one colour with steps in K differ by an element of L. For a compactly generated group this is
  the asymptotic dimension of a word metric, by the description of asymptotic dimension with
  uniformly bounded r-components.
* A compact group acts on a point, so it is hyperbolic and causes no difficulty.
-/

namespace OMA.S_arxiv_1908_07946_c2

/-- Locally compact hyperbolic groups: G acts continuously, properly, cocompactly and by isometries
on some proper geodesic hyperbolic metric space X. -/
def IsHyperbolicGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction G X),
    Nonempty X ∧ ProperSpace X ∧
    Continuous (fun p : G × X => p.1 • p.2) ∧
    (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) ∧
    (∀ K : Set X, IsCompact K → IsCompact {g : G | ∃ x ∈ K, g • x ∈ K}) ∧
    (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K) ∧
    (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|) ∧
    (∃ δ : ℝ, ∀ x y z w : X,
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + δ)

/-- The asymptotic dimension of the locally compact group G is at most n. -/
def AsdimLE (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) : Prop :=
  ∀ K : Set G, IsCompact K → ∃ (L : Set G) (colour : G → Fin (n + 1)), IsCompact L ∧
    ∀ (i : Fin (n + 1)) (g h : G),
      Relation.ReflTransGen (fun a b => colour a = i ∧ colour b = i ∧ a⁻¹ * b ∈ K) g h →
        g⁻¹ * h ∈ L

/-- H has a compact generating set S for which the relations of length at most N, for some N, are
enough to present H. -/
def IsCompactlyPresented (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (S : Set H) (N : ℕ), IsCompact S ∧ Subgroup.closure S = ⊤ ∧
    (FreeGroup.lift (fun s : S => (s : H))).ker =
      Subgroup.normalClosure {w : FreeGroup S |
        w ∈ (FreeGroup.lift (fun s : S => (s : H))).ker ∧
          ∃ l : List (S × Bool), l.length ≤ N ∧ FreeGroup.mk l = w}

/-- Compactly presented closed subgroups of a locally compact hyperbolic group of asymptotic
dimension at most 2 are hyperbolic. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    IsHyperbolicGroup G → AsdimLE G 2 →
    ∀ H : Subgroup G, IsClosed (H : Set G) → IsCompactlyPresented H → IsHyperbolicGroup H := by
  sorry

end OMA.S_arxiv_1908_07946_c2
