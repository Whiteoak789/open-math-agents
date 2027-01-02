import FormalConjectures.ErdosProblems.«800»

-- Credit: @mikkolaaks0 (revised embedding and explicit bound)
-- Source: https://www.erdosproblems.com/800
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed4c8a864cc418f82512a2c65d97ff6784c82b5f/proofs/Erdos800.erdos_800.lean (via LTS Wiki)
/-!
# A linear Ramsey bound for graphs without adjacent high-degree vertices

We sharpen the earlier 6n−2 estimate in this file. For n ≥ 6 the bound below
is 6n−12. The uniform formula is 2 max(2n, 3n−6).

The partial embedding always includes the independent core. Thus when a
singleton with two different anchors is placed, neither anchor consumes
a common neighbour. For an outside pair at most n−2 images are used and
each anchor saves one more place in its own neighbourhood. If no cross
edge is available, put the core outside the opposite pool. The same saved
place now gives the complementary embedding.

This adapts the two-pool proof already in the project, including its sparse
embedding lemma and partial maps. The original source credits follow.
Use the high-degree core and auxiliary graph approach from Noga Alon,
[Subdivided graphs have linear Ramsey numbers](https://web.math.princeton.edu/~nalon/PDFS/rams.pdf),
which proves a bound of 12n. Yusheng Li, C. C. Rousseau, and Ľ. Šoltés
proved a bound of 6n in [Ramsey linear families and generalized
subdivided graphs](https://doi.org/10.1016/S0012-365X(96)00311-1), Discrete Mathematics 170 (1997), 269–275.

The sparse embedding, independent core, triple estimate, and final transfer
are adapted from the previous formalization by @BetAdmin237, credited below.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a17f7792f170d5775e6ffc9ea53dc3a0b49373c1/proofs/Erdos800.erdos_800.lean (via LTS Wiki)
/-
The core of this file (namespace E800P) is adapted from the formalization of Erdős Problem 800
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos800.lean), credited there
to its formal authors. Informal result: Noga Alon (graphs with no edge joining two vertices of
degree at least three have linear diagonal Ramsey number; previously with constant 12).
The bridge to the formal-conjectures statement is adapted here.
-/

open Finset

namespace E800P

noncomputable section

universe u v

/-- The host graph contains an ordinary (not necessarily induced) copy of the target. -/
abbrev HasCopy {α : Type u} {β : Type v}
    (H : SimpleGraph α) (G : SimpleGraph β) : Prop := SimpleGraph.IsContained H G

/-- Every red/blue colouring of `K_N` has a monochromatic copy of `H`. -/
def RamseyFor {α : Type u} (H : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasCopy H G ∨ HasCopy H Gᶜ

/-- The hypothesis in Problem 800: no edge has two endpoints of degree at least three. -/
def NoAdjacentHighDegree {α : Type u} [Fintype α]
    (H : SimpleGraph α) : Prop := by
  classical
  exact ∀ ⦃x y : α⦄, H.Adj x y → H.degree x < 3 ∨ H.degree y < 3

/-- A convenient pointwise formulation of “there is no independent triple”. -/
def NoIndependentTriple {α : Type u} (G : SimpleGraph α) : Prop :=
  ∀ ⦃a b c : α⦄, a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- The number of edges of a finite graph, packaged without exposing
decidability instances in theorem statements. -/
def edgeCount {α : Type u} [Fintype α] (G : SimpleGraph α) : ℕ :=
  Nat.card G.edgeSet

/-- A clique containing at least as many vertices as the target contains a copy
of the target. -/
lemma hasCopy_of_clique {α : Type u} {β : Type v}
    [Fintype α] (H : SimpleGraph α) (G : SimpleGraph β)
    {Q : Finset β} (hQ : G.IsClique Q) (hcard : Fintype.card α ≤ Q.card) :
    HasCopy H G := by
  classical
  let e : α ↪ Q := (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  refine ⟨{
    toHom := {
      toFun := fun x ↦ (e x : β)
      map_rel' := ?_
    }
    injective' := fun x y hxy ↦ e.injective (Subtype.ext hxy)
  }⟩
  exact fun {x y} hxy ↦ hQ (e x).property (e y).property
    (fun h ↦ H.ne_of_adj hxy (e.injective (Subtype.ext h)))


/-- Non-neighbours of z, excluding z itself. -/
def nonneighbors {β : Type v} [Fintype β] (G : SimpleGraph β) (z : β) : Finset β := by
  classical
  exact (univ.erase z).filter fun x ↦ ¬ G.Adj z x

lemma card_nonneighbors_lt {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (H : SimpleGraph α) (G : SimpleGraph β)
    (hG : NoIndependentTriple G) (hno : ¬ HasCopy H G) (z : β) :
    (nonneighbors G z).card < Fintype.card α := by
  classical
  by_contra! h
  refine hno (hasCopy_of_clique H G ?_ h)
  intro x hx y hy hxy
  simp [nonneighbors] at hx hy
  exact ((hG (Ne.symm hx.1) (Ne.symm hy.1) hxy).resolve_left hx.2).resolve_left hy.2

/-- A coarse form of the Sidorenko--Goddard--Kleitman size Ramsey lemma,
sufficient for Alon's argument.  A graph with no independent triple and at
least `2 * e(H) + v(H)` vertices contains `H`. -/
theorem sparse_target_embedding {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] (H : SimpleGraph α) (G : SimpleGraph β)
    (hG : NoIndependentTriple G)
    (hcard : 2 * edgeCount H + Fintype.card α ≤ Fintype.card β) :
    HasCopy H G := by
  classical
  induction p : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h p ih =>
      cases isEmpty_or_nonempty α with
      | inl hα => exact SimpleGraph.IsContained.of_isEmpty
      | inr hα =>
          by_contra hno
          obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
          let A : Type u := {x : α // x ≠ v}
          let H' : SimpleGraph A := H.induce {v}ᶜ
          have hpos : 0 < Fintype.card α := Fintype.card_pos
          have hAcard : Fintype.card A < Fintype.card α := by
            simpa [A] using hpos
          have hedges : edgeCount H' ≤ edgeCount H := by
            exact Finite.card_le_of_embedding (SimpleGraph.Copy.induce H {v}ᶜ).mapEdgeSet
          have hsmall : 2 * edgeCount H' + Fintype.card A ≤ Fintype.card β := by omega
          obtain ⟨f⟩ := ih (Fintype.card A) (by rw [← p]; exact hAcard)
            H' hsmall rfl
          let used : Finset β := univ.image fun x : A ↦ f x
          let unused : Finset β := univ \ used
          have hunused : 2 * edgeCount H < unused.card := by
            have hu : used.card ≤ Fintype.card A := by simpa [used] using
              (card_image_le (s := (univ : Finset A)) (f := fun x => f x))
            simp only [unused, card_sdiff, inter_univ, card_univ]
            omega
          have hdegree : H.degree v * Fintype.card α ≤ 2 * edgeCount H := by
            calc
              H.degree v * Fintype.card α = ∑ x : α, H.degree v := by
                simp [Nat.mul_comm]
              _ ≤ ∑ x : α, H.degree x := by
                exact sum_le_sum fun x _ ↦ by
                  rw [← hv]
                  exact H.minDegree_le_degree x
              _ = 2 * edgeCount H := by
                rw [H.sum_degrees_eq_twice_card_edges, edgeCount,
                  Nat.card_eq_fintype_card]
                congr 1
                exact H.edgeFinset_card
          let bad : Finset β := H.neighborFinset v |>.biUnion fun x ↦
            if hx : x ≠ v then nonneighbors G (f ⟨x, hx⟩) else ∅
          have hbad : bad.card ≤ 2 * edgeCount H := by
            calc
              bad.card ≤ ∑ x ∈ H.neighborFinset v,
                  (if hx : x ≠ v then nonneighbors G (f ⟨x, hx⟩) else ∅).card := by
                exact card_biUnion_le
              _ ≤ ∑ _x ∈ H.neighborFinset v, Fintype.card α := by
                refine sum_le_sum fun x hx => ?_
                have hxv := (H.ne_of_adj ((H.mem_neighborFinset _ _).mp hx)).symm
                rw [dif_pos hxv]
                exact (card_nonneighbors_lt H G hG hno _).le
              _ = H.degree v * Fintype.card α := by simp
              _ ≤ 2 * edgeCount H := hdegree
          obtain ⟨z,hzunused,hzbad⟩ := not_subset.mp
            (show ¬ unused ⊆ bad from fun h => (hbad.trans_lt hunused).not_ge (card_le_card h))
          have hz (x : A) (hvx : H.Adj v x) : G.Adj z (f x) := by
            by_contra he
            apply hzbad
            refine mem_biUnion.mpr ⟨x, by simpa using hvx, ?_⟩
            simp only [dif_pos x.property, nonneighbors, mem_filter, mem_erase, mem_univ, and_true]
            exact ⟨fun h => (mem_sdiff.mp hzunused).2 (mem_image.mpr ⟨x, mem_univ _, h.symm⟩),
              fun h => he h.symm⟩
          let g : α → β := fun x ↦ if hx : x = v then z else f ⟨x, hx⟩
          have hginj : Function.Injective g := by
            have ne (x : A) : f x ≠ z :=
              fun h => (mem_sdiff.mp hzunused).2 (mem_image.mpr ⟨x, mem_univ _, h⟩)
            intro x y he
            by_cases hx : x = v <;> by_cases hy : y = v <;> simp [g, hx, hy] at he
            · exact hx.trans hy.symm
            · exact (ne ⟨y,hy⟩ he.symm).elim
            · exact (ne ⟨x,hx⟩ he).elim
            · exact congrArg Subtype.val (f.injective he)
          apply hno
          refine ⟨{
            toHom := {
              toFun := g
              map_rel' := ?_
            }
            injective' := hginj
          }⟩
          intro x y hxy
          by_cases hx : x = v <;> by_cases hy : y = v
          · subst x
            subst y
            exact (H.irrefl hxy).elim
          · subst x
            simp only [g, dite_true, hy, dite_false]
            exact hz ⟨y, hy⟩ hxy
          · subst y
            simp only [g, hx, dite_false, dite_true]
            exact (hz ⟨x, hx⟩ hxy.symm).symm
          · simp only [g, hx, dite_false, hy]
            apply f.toHom.map_rel
            exact hxy


/- A maximal independent core contains every vertex of degree at least three. -/
open scoped Classical
section
variable {α : Type u} [Fintype α]

def highVertices (H : SimpleGraph α) : Finset α := univ.filter fun x => 3 ≤ H.degree x

lemma exists_independent_core (H : SimpleGraph α) (hH : NoAdjacentHighDegree H) :
    ∃ W : Finset α, highVertices H ⊆ W ∧ H.IsIndepSet W ∧
        ∀ x ∉ W, ∃ w ∈ W, H.Adj x w := by
  let C := (univ : Finset (Finset α)).filter fun W => highVertices H ⊆ W ∧ H.IsIndepSet W
  have hc : highVertices H ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, Subset.rfl, ?_⟩
    intro x hx y hy _ e
    simp [highVertices] at hx hy
    rcases hH e with h|h <;> omega
  obtain ⟨W, hW, hm⟩ := C.exists_maximalFor card ⟨_,hc⟩
  obtain ⟨high,ind⟩ := (mem_filter.mp hW).2
  refine ⟨W,high,ind,?_⟩
  intro x hx
  by_contra! none
  have h : insert x W ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, high.trans (subset_insert _ _), ?_⟩
    intro a ha b hb ne e
    simp only [coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact ne rfl
    · exact none _ hb e
    · exact none _ ha e.symm
    · exact ind ha hb ne e
  have := hm h (card_le_card (subset_insert _ _))
  rw [card_insert_of_notMem hx] at this
  omega

abbrev Outside (W : Finset α) := {x : α // x ∉ W}

variable (H : SimpleGraph α) (W : Finset α)
  (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)

def coreAnchor (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (x : Outside W) : W :=
  ⟨(dom x x.property).choose, (dom x x.property).choose_spec.1⟩

omit [Fintype α] in
lemma coreAnchor_adj (x : Outside W) :
    H.Adj x (coreAnchor H W dom x) := (dom x x.property).choose_spec.2

/-- All neighbours of x except its anchor coincide. This covers the second
core neighbour and the possible outside partner with a single lemma. -/
lemma uniqueOther (high : highVertices H ⊆ W) (x : Outside W) {y z : α}
    (hy : H.Adj x y) (hz : H.Adj x z)
    (ay : y ≠ coreAnchor H W dom x) (az : z ≠ coreAnchor H W dom x) : y = z := by
  have lo : H.degree x < 3 := by
    by_contra! h
    exact x.property (high (by simp [highVertices,h]))
  have h : ((H.neighborFinset x).erase (coreAnchor H W dom x)).card ≤ 1 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr (coreAnchor_adj H W dom x)),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  exact card_le_one.mp h y (by simp [hy,ay]) z (by simp [hz,az])

def secondAnchor (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (x : Outside W) : W :=
  if h : ∃ w : W, H.Adj x w ∧ w ≠ coreAnchor H W dom x then h.choose
  else coreAnchor H W dom x

lemma core_neighbour_cases (high : highVertices H ⊆ W) (x : Outside W) (w : W)
    (hw : H.Adj x w) : w = coreAnchor H W dom x ∨ w = secondAnchor H W dom x := by
  by_cases e : w = coreAnchor H W dom x
  · exact Or.inl e
  have h : ∃ v : W, H.Adj x v ∧ v ≠ coreAnchor H W dom x := ⟨w,hw,e⟩
  rw [secondAnchor, dif_pos h]
  exact Or.inr (Subtype.ext (uniqueOther H W dom high x hw h.choose_spec.1
    (e ∘ Subtype.ext) (h.choose_spec.2 ∘ Subtype.ext)))

lemma paired_unique_anchor (high : highVertices H ⊆ W) (x y : Outside W)
    (e : H.Adj x y) (w : W) (hw : H.Adj x w) : w = coreAnchor H W dom x := by
  by_contra ne
  have h := uniqueOther H W dom high x e hw (fun h => y.property (h ▸ (coreAnchor H W dom x).property))
    (ne ∘ Subtype.ext)
  exact y.property (h ▸ w.property)

end
/-- Common neighbours of two host vertices. -/
def commonNeighbours {β : Type v} [Fintype β]
    (G : SimpleGraph β) (a b : β) : Finset β := by
  classical
  exact G.neighborFinset a ∩ G.neighborFinset b

lemma mem_commonNeighbors {β : Type v} [Fintype β]
    (G : SimpleGraph β) (a b z : β) :
    z ∈ commonNeighbours G a b ↔ G.Adj a z ∧ G.Adj b z := by
  classical
  simp [commonNeighbours]

/-- Two vertices of `U` are adjacent when they have at least `n` common
neighbours in the chosen colour. -/
def auxiliaryGraph {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ)
    (U : Finset (Fin N)) : SimpleGraph U :=
  SimpleGraph.fromRel fun a b ↦ n ≤ (commonNeighbours G a b).card

lemma auxiliary_adj {N n : ℕ} (G : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (a b : U) :
    (auxiliaryGraph G n U).Adj a b ↔
      a ≠ b ∧ n ≤ (commonNeighbours G a b).card := by
  classical
  rw [auxiliaryGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hab | hba⟩
    · exact ⟨hne, hab⟩
    · exact ⟨hne, by simpa [commonNeighbours, inter_comm] using hba⟩
  · rintro ⟨hne, hab⟩
    exact ⟨hne, Or.inl hab⟩


/-- Each of the two colours is tested against D, half the size of the host.
Only n−2 common neighbours are needed for two distinct core vertices. -/
lemma auxiliary_noIndependentTriple {n D : ℕ} (hD : 3*n ≤ D+6)
    (G : SimpleGraph (Fin (2*D))) (U : Finset (Fin (2*D)))
    (dense : ∀ u ∈ U, D ≤ G.degree u) :
    NoIndependentTriple (auxiliaryGraph G (n-2) U) := by
  let _ : DecidableEq (Fin (2*D)) := Classical.decEq _
  intro a b c ab ac bc
  simp only [auxiliary_adj, commonNeighbours]
  by_contra! h
  let A (x : U) := G.neighborFinset x
  have large (x : U) : D ≤ (A x).card := dense x x.property
  have ha := large a
  have hb := large b
  have hc := large c
  have h₁ := card_union_add_card_inter (A a) (A b)
  have h₂ := card_union_add_card_inter (A a ∪ A b) (A c)
  have h₃ : ((A a ∪ A b) ∩ A c).card ≤ (A a ∩ A c).card + (A b ∩ A c).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have h₄ : (A a ∪ A b ∪ A c).card ≤ 2*D := by simpa using card_le_univ (A a ∪ A b ∪ A c)
  have hab : (A a ∩ A b).card < n-2 := h.1 ab
  have hac : (A a ∩ A c).card < n-2 := h.2.1 ac
  have hbc : (A b ∩ A c).card < n-2 := h.2.2 bc
  omega

/-- If the complementary colour contains no target copy, every set of at
least target order contains an edge in the present colour. -/
lemma exists_edge_of_no_compl_copy {n N : ℕ} (H : SimpleGraph (Fin n))
    (G : SimpleGraph (Fin N)) (hno : ¬ HasCopy H Gᶜ)
    (P : Finset (Fin N)) (hP : n ≤ P.card) :
    ∃ a ∈ P, ∃ b ∈ P, G.Adj a b := by
  classical
  by_contra hn
  push Not at hn
  apply hno
  apply hasCopy_of_clique H Gᶜ
  · intro a ha b hb hab
    simp only [SimpleGraph.compl_adj]
    exact ⟨hab, hn a ha b hb⟩
  · simpa using hP

section
open scoped Classical
variable {n N : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)}
  {W : Finset (Fin n)} {φ : W → Fin N}

private structure Partial (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (W : Finset (Fin n)) (φ : W → Fin N) (S : Finset (Fin n)) where
  f : Fin n → Fin N
  inj : Set.InjOn f S
  adj : ∀ ⦃x y⦄, x ∈ S → y ∈ S → H.Adj x y → G.Adj (f x) (f y)
  core : ∀ w : W, f w = φ w

private lemma put {S : Finset (Fin n)} (p : Partial H G W φ S)
    {x : Fin n} (hx : x ∉ W) {z : Fin N} (hz : z ∉ S.image p.f)
    (good : ∀ u ∈ S, H.Adj x u → G.Adj z (p.f u)) :
    ∃ q : Partial H G W φ (insert x S), q.f x = z ∧ ∀ u, u ≠ x → q.f u = p.f u := by
  let f (i : Fin n) := if i = x then z else p.f i
  have inj : Set.InjOn f (insert x S : Finset (Fin n)) := by
    intro i hi j hj he
    simp only [mem_coe,mem_insert] at hi hj
    by_cases ei : i = x <;> by_cases ej : j = x <;> simp [f,ei,ej] at he
    · exact ei.trans ej.symm
    · exact (hz (mem_image.mpr ⟨j,hj.resolve_left ej,he.symm⟩)).elim
    · exact (hz (mem_image.mpr ⟨i,hi.resolve_left ei,he⟩)).elim
    · exact p.inj (hi.resolve_left ei) (hj.resolve_left ej) he
  have adj : ∀ ⦃i j⦄, i ∈ insert x S → j ∈ insert x S → H.Adj i j → G.Adj (f i) (f j) := by
    intro i j hi hj e
    simp only [mem_insert] at hi hj
    by_cases ei : i = x
    · subst i
      simpa [f,e.ne.symm] using good j (hj.resolve_left e.ne.symm) e
    by_cases ej : j = x
    · subst j
      simpa [f,ei] using (good i (hi.resolve_left ei) e.symm).symm
    simpa [f,ei,ej] using p.adj (hi.resolve_left ei) (hj.resolve_left ej) e
  have core (w : W) : f w = φ w := by
    have hn : w.val ≠ x := fun he => hx (he ▸ w.property)
    simp [f,hn,p.core]
  exact ⟨⟨f,inj,adj,core⟩,by simp [f],fun i h => by simp [f,h]⟩

private def Fits (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (W : Finset (Fin n)) (φ : W → Fin N) (x : Outside W) (z : Fin N) : Prop :=
  ∀ w : W, H.Adj x w → G.Adj z (φ w)


/-- Extend an embedding of the core. For a pair two slots are still
vacant. Every set of used host vertices contains every core image. -/
private theorem complete [Nonempty (Fin N)]
    (hW : H.IsIndepSet W) (high : highVertices H ⊆ W)
    (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w) (inj : Function.Injective φ)
    (one : ∀ x : Outside W, ∀ used : Finset (Fin N), used.card < n →
      (∀ w, φ w ∈ used) → ∃ z ∉ used, Fits H G W φ x z)
    (two : ∀ x y : Outside W, H.Adj x y → ∀ used : Finset (Fin N), used.card + 2 ≤ n →
      (∀ w, φ w ∈ used) →
      ∃ z ∉ used, ∃ t ∉ used, G.Adj z t ∧ Fits H G W φ x z ∧ Fits H G W φ y t) :
    HasCopy H G := by
  have uniqueMate (x : Outside W) {y z : Fin n} (hy : y ∉ W) (hz : z ∉ W)
      (ey : H.Adj x y) (ez : H.Adj x z) : y = z :=
    uniqueOther H W dom high x ey ez
      (fun h => hy (h ▸ (coreAnchor H W dom x).property))
      (fun h => hz (h ▸ (coreAnchor H W dom x).property))
  have cover {S : Finset (Fin n)} (p : Partial H G W φ S) (hs : W ⊆ S) (w : W) :
      φ w ∈ S.image p.f := mem_image.mpr ⟨w,hs w.property,p.core w⟩
  have fill (S : Finset (Fin n)) (hs : W ⊆ S) : Nonempty (Partial H G W φ S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases sub : S ⊆ W
      · let f (i : Fin n) := if hi : i ∈ W then φ ⟨i,hi⟩ else Classical.choice inferInstance
        refine ⟨⟨f,?_,?_,fun w => by simp [f,w.property]⟩⟩
        · intro i hi j hj he
          simp only [f,dif_pos (sub hi),dif_pos (sub hj)] at he
          exact congrArg Subtype.val (inj he)
        · exact fun _ _ hi hj e => (hW (sub hi) (sub hj) e.ne e).elim
      obtain ⟨i,hi,hw⟩ := not_subset.mp sub
      let x : Outside W := ⟨i,hw⟩
      let T := S.erase i
      have ht : T ⊂ S := erase_ssubset hi
      have htW : W ⊆ T := subset_erase.mpr ⟨hs,hw⟩
      have htN : T.card < n := (card_lt_card ht).trans_le (by simpa using card_le_univ S)
      by_cases mate : ∃ j ∈ T, j ∉ W ∧ H.Adj i j
      · obtain ⟨j,hj,hw',e⟩ := mate
        let y : Outside W := ⟨j,hw'⟩
        let R := T.erase j
        have hr : R ⊂ T := erase_ssubset hj
        have hrW : W ⊆ R := subset_erase.mpr ⟨htW,hw'⟩
        obtain ⟨p⟩ := ih R (hr.trans ht) hrW
        have less := (card_image_le (f := p.f) (s := R)).trans_lt (card_lt_card hr)
        obtain ⟨z,hz,t,ht',hzt,fx,fy⟩ := two x y e _ (by omega) (cover p hrW)
        have gy (u) (hu : u ∈ R) (ey : H.Adj j u) : G.Adj t (p.f u) := by
          by_cases uw : u ∈ W
          · have g := fy ⟨u,uw⟩ ey
            rwa [← p.core] at g
          exact ((mem_erase.mp (mem_erase.mp hu).2).1 (uniqueMate y uw hw ey e.symm)).elim
        have hq' : ∃ q : Partial H G W φ T, q.f j = t ∧ ∀ u, u ≠ j → q.f u = p.f u := by
          have put' := put p hw' ht' gy
          rw [show insert j R = T from insert_erase hj] at put'
          exact put'
        obtain ⟨q,hq,same⟩ := hq'
        have zfree : z ∉ T.image q.f := by
          intro hz'
          obtain ⟨u,hu,he⟩ := mem_image.mp hz'
          by_cases h : u = j
          · subst u
            exact hzt.ne (he.symm.trans hq)
          exact hz (mem_image.mpr ⟨u,mem_erase.mpr ⟨h,hu⟩,(same u h).symm.trans he⟩)
        have gx (u) (hu : u ∈ T) (ex : H.Adj i u) : G.Adj z (q.f u) := by
          by_cases uw : u ∈ W
          · have g := fx ⟨u,uw⟩ ex
            rwa [← q.core] at g
          rw [uniqueMate x uw hw' ex e,hq]
          exact hzt
        obtain ⟨q',_⟩ := put q hw zfree gx
        rw [show insert i T = S from insert_erase hi] at q'
        exact ⟨q'⟩
      · obtain ⟨p⟩ := ih T ht htW
        obtain ⟨z,hz,fx⟩ := one x _ (card_image_le.trans_lt htN) (cover p htW)
        have gx (u) (hu : u ∈ T) (ex : H.Adj i u) : G.Adj z (p.f u) := by
          have uw : u ∈ W := by_contra fun h => mate ⟨u,hu,h,ex⟩
          have g := fx ⟨u,uw⟩ ex
          rwa [← p.core] at g
        obtain ⟨q,_⟩ := put p hw hz gx
        rw [show insert i T = S from insert_erase hi] at q
        exact ⟨q⟩
  obtain ⟨p⟩ := fill univ (subset_univ _)
  exact ⟨{ toHom := { toFun := p.f, map_rel' := fun {_ _} => p.adj (mem_univ _) (mem_univ _) },
           injective' := fun {_ _} => p.inj (mem_univ _) (mem_univ _) }⟩

end
open scoped Classical


/-- A used vertex outside a pool costs no place in that pool. -/
private lemma room {β : Type} [DecidableEq β] (A S : Finset β) {v : β}
    (hv : v ∈ S) (ha : v ∉ A) : A.card + 1 ≤ (A \ S).card + S.card := by
  rw [card_sdiff_add_card]
  exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
    ⟨v, mem_union_right _ hv,ha⟩)

/-- If neither colour contains H, any two sufficiently large sets have an
edge of the first colour between them. The sets are allowed to overlap. -/
private lemma cross_edge {n N : ℕ} [Nonempty (Fin N)]
    (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N)) (W : Finset (Fin n))
    (hW : H.IsIndepSet W) (high : highVertices H ⊆ W)
    (dom : ∀ x ∉ W, ∃ w ∈ W, H.Adj x w)
    (red : ¬ HasCopy H G) (blue : ¬ HasCopy H Gᶜ) (A B : Finset (Fin N))
    (hw : W.card + 2 ≤ n) (ha : 2*n ≤ A.card + 3) (hb : 2*n ≤ B.card + 3) :
    ∃ z ∈ A, ∃ t ∈ B, G.Adj z t := by
  by_contra! none
  have small : (B ∩ A).card < n := by
    by_contra! le
    obtain ⟨a,h₁,b,h₂,e⟩ := exists_edge_of_no_compl_copy H G blue _ le
    exact none a (mem_inter.mp h₁).2 b (mem_inter.mp h₂).1 e
  have large : W.card ≤ (B \ A).card := by
    have := card_sdiff_add_card_inter B A
    omega
  let f : W ↪ (B \ A : Finset _) :=
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using large)).some
  let φ (w : W) := (f w).val
  have inj : Function.Injective φ := fun _ _ h => f.injective (Subtype.ext h)
  have fit (x : Outside W) (z) (hz : z ∈ A) : Fits H Gᶜ W φ x z := by
    intro w _
    have hw := mem_sdiff.mp (f w).property
    exact ⟨fun h => hw.2 (show φ w ∈ A by rw [← h];exact hz), none z hz _ hw.1⟩
  have space (x : Outside W) (S : Finset (Fin N)) (cov : ∀ w, φ w ∈ S) :
      A.card + 1 ≤ (A \ S).card + S.card :=
    room A S (cov (coreAnchor H W dom x)) (mem_sdiff.mp (f _).property).2
  apply blue
  apply complete hW high dom inj
  · intro x used hu cov
    have := space x used cov
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A \ used).card by omega)
    exact ⟨z,(mem_sdiff.mp hz).2,fit x z (mem_sdiff.mp hz).1⟩
  · intro x y _ used hu cov
    have := space x used cov
    obtain ⟨z,hz,t,ht,e⟩ := exists_edge_of_no_compl_copy H Gᶜ (by simpa using red)
      (A \ used) (by omega)
    exact ⟨z,(mem_sdiff.mp hz).2,t,(mem_sdiff.mp ht).2,e,
      fit x z (mem_sdiff.mp hz).1,fit y t (mem_sdiff.mp ht).1⟩

theorem oneColorRamsey {n D : ℕ} (H : SimpleGraph (Fin n)) (hH : NoAdjacentHighDegree H)
    (hN : 2*n ≤ D) (hD : 3*n ≤ D+6) (G : SimpleGraph (Fin (2*D)))
    (U : Finset (Fin (2*D))) (hU : D ≤ U.card) (dense : ∀ u ∈ U, D ≤ G.degree u) :
    HasCopy H G ∨ HasCopy H Gᶜ := by
  by_cases hn : n = 0
  · subst n
    exact Or.inl SimpleGraph.IsContained.of_isEmpty
  let _ : Nonempty (Fin (2*D)) := ⟨⟨0,by omega⟩⟩
  by_contra bad
  obtain ⟨red,blue⟩ := not_or.mp bad
  obtain ⟨W,high,hW,dom⟩ := exists_independent_core H hH
  let a := coreAnchor H W dom
  let b := secondAnchor H W dom
  let edges : Finset (Sym2 W) := univ.image (fun x : Outside W => s(a x,b x))
  let K := SimpleGraph.fromEdgeSet (edges : Set (Sym2 W))
  have bound : edgeCount K ≤ n - W.card := by
    have sub : K.edgeSet ⊆ (edges : Set (Sym2 W)) := by
      rw [show K = _ from rfl, SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have upper : edgeCount K ≤ edges.card := by
      unfold edgeCount
      simpa using Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
    have le : edges.card ≤ Fintype.card (Outside W) := by
      simpa [edges] using (card_image_le (s := (univ : Finset (Outside W))) (f := fun x => s(a x,b x)))
    have eq : Fintype.card (Outside W) = n - W.card := by
      simp [Outside, Fintype.card_subtype_compl]
    omega
  have hs : 2 * edgeCount K + Fintype.card W ≤ Fintype.card U := by
    rw [Fintype.card_coe,Fintype.card_coe]
    have : W.card ≤ n := by simpa using card_le_univ W
    omega
  obtain ⟨e⟩ := sparse_target_embedding K _ (auxiliary_noIndependentTriple hD G U dense) hs
  let φ (w : W) := (e w).val
  have inj : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  have many (w : W) : D ≤ (G.neighborFinset (φ w)).card := dense _ (e w).property
  apply red
  apply complete hW high dom inj
  · intro x used hu cov
    let A := commonNeighbours G (φ (a x)) (φ (b x))
    have free : ¬ A ⊆ used := by
      intro sub
      by_cases same : a x = b x
      · have ht := card_le_card sub
        unfold A at ht
        rw [same] at ht
        have he : commonNeighbours G (φ (b x)) (φ (b x)) = G.neighborFinset (φ (b x)) := by
          ext z
          simp [mem_commonNeighbors]
        rw [he] at ht
        have := many (b x)
        omega
      have adj : K.Adj (a x) (b x) := ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,same⟩
      have low : n-2 ≤ A.card := ((auxiliary_adj G U _ _).mp (e.toHom.map_rel adj)).2
      have ha : φ (a x) ∉ insert (φ (b x)) A := by
        simp [A, mem_commonNeighbors, inj.ne same]
      have hb : φ (b x) ∉ A := by simp [A,mem_commonNeighbors]
      have le := card_le_card (insert_subset (cov (a x)) (insert_subset (cov (b x)) sub))
      rw [card_insert_of_notMem ha, card_insert_of_notMem hb] at le
      omega
    obtain ⟨z,hz,hzu⟩ := not_subset.mp free
    have pair := (mem_commonNeighbors _ _ _ _).mp hz
    refine ⟨z,hzu,?_⟩
    intro w hw
    rcases core_neighbour_cases H W dom high x w hw with rfl|rfl
    · exact pair.1.symm
    · exact pair.2.symm
  · intro x y hxy used hu cov
    let P (u : Outside W) := G.neighborFinset (φ (a u)) \ used
    have many' (u : Outside W) : 2*n ≤ (P u).card + 3 := by
      have h := many (a u)
      have := room (G.neighborFinset (φ (a u))) used (cov (a u)) (by simp)
      unfold P
      omega
    have hw : W.card + 2 ≤ n := by
      have h : (univ.image φ).card ≤ used.card :=
        card_le_card (image_subset_iff.mpr fun w _ => cov w)
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at h
      omega
    obtain ⟨z,hz,t,ht,hzt⟩ := cross_edge H G W hW high dom red blue _ _ hw (many' x) (many' y)
    have fit (u v : Outside W) (uv : H.Adj u v) (z) (hz : z ∈ P u) : Fits H G W φ u z := by
      intro w hw
      rw [paired_unique_anchor H W dom high u v uv w hw]
      exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1).symm
    exact ⟨z,(mem_sdiff.mp hz).2,t,(mem_sdiff.mp ht).2,hzt,
      fit x y hxy z hz,fit y x hxy.symm t ht⟩


/-- The order of the host can be twice any D satisfying these two inequalities. -/
theorem erdos_800 (n D : ℕ) (H : SimpleGraph (Fin n)) (hH : NoAdjacentHighDegree H)
    (hN : 2*n ≤ D) (hD : 3*n ≤ D+6) : RamseyFor H (2*D) := by
  intro G
  let U := univ.filter fun v => D ≤ G.degree v
  by_cases h : D ≤ U.card
  · exact oneColorRamsey H hH hN hD G U h fun u hu => (mem_filter.mp hu).2
  have big : D ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let _ : DecidableRel Gᶜ.Adj := Classical.decRel _
  have dense (u) (hu : u ∈ univ \ U) : D ≤ Gᶜ.degree u := by
    have low : G.degree u < D := by simpa [U] using (mem_sdiff.mp hu).2
    rw [SimpleGraph.degree_compl, Fintype.card_fin]
    omega
  simpa only [compl_compl, or_comm] using oneColorRamsey H hH hN hD Gᶜ _ big dense

end

end E800P

namespace OMA800Bridge

/-- In particular, for n ≥ 6 one may use 6n−12 vertices. -/
theorem diagonal_bound (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = n)
    (hG : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    SimpleGraph.diagonalGraphRamsey G ≤ 2 * max (2*n) (3*n - 6) := by
  classical
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hV)
  let H : SimpleGraph (Fin n) := G.map e.toEmbedding
  let iso : G ≃g H := SimpleGraph.Iso.map e G
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hH : E800P.NoAdjacentHighDegree H := by
    intro x y hxy
    have h := hG _ _ (iso.symm.map_adj_iff.mpr hxy)
    have d (z) : H.degree z = G.degree (iso.symm z) := by
      convert (iso.symm.degree_eq z).symm
    rw [d x, d y]
    omega
  apply Nat.sInf_le
  intro C
  have hR := E800P.erdos_800 n (max (2*n) (3*n - 6)) H hH (by omega) (by omega) C
  exact hR.imp iso.isContained.trans iso.isContained.trans

end OMA800Bridge

theorem OMA.solution : type_of% @Erdos800.erdos_800 := by
  refine ⟨6, by norm_num, ?_⟩
  intro n V _ G _ hV hG
  have hle : SimpleGraph.diagonalGraphRamsey G ≤ 6*n :=
    (OMA800Bridge.diagonal_bound n V G hV hG).trans (by omega)
  exact_mod_cast hle
