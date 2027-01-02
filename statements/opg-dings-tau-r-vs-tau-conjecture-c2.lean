-- corrects: opg-dings-tau-r-vs-tau-conjecture
import Mathlib

/-!
# Ding's tau_r vs. tau conjecture

Source: https://www.openproblemgarden.org/op/dings_tau_r_vs_tau_conjecture , Conjecture: "Let r ≥
2 be an integer and let H be a minor minimal clutter with τ_r(H)/r < τ(H). Then either H has a J_k
minor for some k ≥ 2 or H has Lehman's property." Original: G. Ding, Clutters with τ₂ = 2τ,
Discrete Math. 115 (1993), 141-152, https://doi.org/10.1016/0012-365X(93)90484-B , Conjecture
(1.6), which refers to the properties of Theorem (1.5) there.

**What was wrong.** In Lehman's property, A₁, ..., A_n were all edges of H and B₁, ..., B_n all
edges of the blocker, as on the web page. In the original, (1.5), "there are precisely n members
A₁, ..., A_n of E(H) of cardinality r, n members B₁, ..., B_n of E(b(H)) of cardinality s": only
the edges of minimum size are listed. With the reading of the web page the cycle with 9 vertices
is a counterexample for r = 2, a case that Ding proved.

**What changed.** A₁, ..., A_n are the edges of H of cardinality r, and B₁, ..., B_n are the edges
of b(H) of cardinality s. The other definitions are those of the first statement.

Notes.
* A clutter is a finite ground set with a family of pairwise incomparable subsets, its edges.
* τ_r(H) is the minimum size of a multiset of vertices that meets every edge at least r times. The
  web page says largest, which is a slip: the original has the minimum. The infimum of the empty
  set is 0; this occurs only if the empty set is an edge, and then τ_r(H) < r τ(H) is false here.
  This agrees with the original, where both sides are infinite.
* A minor deletes X and contracts Y, and its edges are the minimal sets among A minus Y, for the
  edges A disjoint from X. H is minor-minimal if it has the property and no proper minor has it.
* The edges of b(H) are the minimal sets that meet every edge of H.
* J_k has the vertices 0, ..., k and the edges {0, i} for 1 ≤ i ≤ k and {1, ..., k}, as in the
  original, where it is called F_k.
* In Lehman's property n = |V(H)|, s = τ(H) and the number r is τ(b(H)), as in the source. It is a
  new number, which is not required to be the r of the hypothesis.
* A program checked all clutters with at most 5 vertices for r = 2, 3, 4: each minor-minimal one
  has a J_k minor or Lehman's property in the sense of this file.
* The case r = 2 is a theorem of Ding. The case r ≥ 3 is open.
-/

namespace OMA.S_opg_dings_tau_r_vs_tau_conjecture_c2

open Finset

/-- A clutter on vertices drawn from V. -/
structure Clutter (V : Type) [DecidableEq V] where
  ground : Finset V
  edges : Finset (Finset V)
  sub : ∀ A ∈ edges, A ⊆ ground
  antichain : ∀ A ∈ edges, ∀ B ∈ edges, A ⊆ B → A = B

variable {V : Type} [DecidableEq V]

/-- The inclusion-minimal members of a family. -/
def minimals (F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter fun A => ∀ B ∈ F, B ⊆ A → B = A

/-- The minor H \ X / Y. -/
def minor (H : Clutter V) (X Y : Finset V) : Clutter V where
  ground := H.ground \ (X ∪ Y)
  edges := minimals ((H.edges.filter fun A => Disjoint A X).image fun A => A \ Y)
  sub := by
    intro A hA
    simp only [minimals, mem_filter, mem_image] at hA
    obtain ⟨⟨B, ⟨hB, hBX⟩, rfl⟩, -⟩ := hA
    intro v hv
    simp only [mem_sdiff, mem_union] at hv ⊢
    exact ⟨H.sub B hB hv.1, fun h => h.elim (fun hx => disjoint_left.mp hBX hv.1 hx) hv.2⟩
  antichain := by
    intro A hA B hB hAB
    simp only [minimals, mem_filter] at hA hB
    exact hB.2 A hA.1 hAB

/-- The blocker b(H): inclusion-minimal transversals. -/
def blocker (H : Clutter V) : Clutter V where
  ground := H.ground
  edges := minimals (H.ground.powerset.filter fun T => ∀ A ∈ H.edges, (T ∩ A).Nonempty)
  sub := by
    intro A hA
    simp only [minimals, mem_filter, mem_powerset] at hA
    exact hA.1.1
  antichain := by
    intro A hA B hB hAB
    simp only [minimals, mem_filter] at hA hB
    exact hB.2 A hA.1 hAB

/-- τ_r(H): minimum size of a multiset of ground vertices meeting every edge ≥ r times. -/
noncomputable def tauR (r : ℕ) (H : Clutter V) : ℕ :=
  sInf {t | ∃ w : V → ℕ, (∀ v, v ∉ H.ground → w v = 0) ∧
    (∀ A ∈ H.edges, r ≤ ∑ v ∈ A, w v) ∧ ∑ v ∈ H.ground, w v = t}

/-- τ(H) = τ_1(H). -/
noncomputable def tau (H : Clutter V) : ℕ := tauR 1 H

/-- The property in the conjecture: τ_r(H) / r < τ(H). -/
def Gap (r : ℕ) (H : Clutter V) : Prop := tauR r H < r * tau H

/-- H is a minor-minimal clutter with τ_r(H) / r < τ(H). -/
def MinorMinimalGap (r : ℕ) (H : Clutter V) : Prop :=
  Gap r H ∧ ∀ X Y : Finset V, X ⊆ H.ground → Y ⊆ H.ground → Disjoint X Y →
    (X ∪ Y).Nonempty → ¬ Gap r (minor H X Y)

/-- The edges of the degenerate projective plane J_k on Fin (k+1). -/
def jEdges (k : ℕ) : Set (Finset (Fin (k + 1))) :=
  {A | (∃ i : Fin (k + 1), i ≠ 0 ∧ A = {0, i}) ∨ A = univ.erase 0}

/-- H has a minor isomorphic to J_k. -/
def HasJMinor (H : Clutter V) (k : ℕ) : Prop :=
  ∃ X Y : Finset V, X ⊆ H.ground ∧ Y ⊆ H.ground ∧ Disjoint X Y ∧
    ∃ f : Fin (k + 1) → V, Function.Injective f ∧
      (∀ i, f i ∈ (minor H X Y).ground) ∧ (∀ v ∈ (minor H X Y).ground, ∃ i, f i = v) ∧
      ∀ A : Finset (Fin (k + 1)), A ∈ jEdges k ↔ A.image f ∈ (minor H X Y).edges

/-- Lehman's property: the edges of H of minimum size r and the edges of the blocker of minimum
size s can be numbered A₁, ..., A_n and B₁, ..., B_n with the stated intersections. -/
def LehmanProperty (H : Clutter V) : Prop :=
  let n := H.ground.card
  let s := tau H
  let r := tau (blocker H)
  n < r * s ∧
  ∃ A B : Fin n → Finset V,
    Function.Injective A ∧ (∀ X, (X ∈ H.edges ∧ X.card = r) ↔ ∃ i, A i = X) ∧
    Function.Injective B ∧ (∀ X, (X ∈ (blocker H).edges ∧ X.card = s) ↔ ∃ i, B i = X) ∧
    (∀ i, (A i ∩ B i).card + n = r * s + 1) ∧
    (∀ i j, i ≠ j → (A i ∩ B j).card = 1) ∧
    ∀ v ∈ H.ground,
      (univ.filter fun i => v ∈ A i).card = r ∧
      (univ.filter fun i => v ∈ B i).card = s ∧
      (univ.filter fun i => v ∈ A i ∩ B i).card + n = r * s + 1

/-- Ding's conjecture. -/
theorem main :
    ∀ (V : Type) [DecidableEq V] (r : ℕ), 2 ≤ r → ∀ H : Clutter V,
      MinorMinimalGap r H → (∃ k, 2 ≤ k ∧ HasJMinor H k) ∨ LehmanProperty H := by
  sorry

end OMA.S_opg_dings_tau_r_vs_tau_conjecture_c2
