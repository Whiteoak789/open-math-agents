import OMAStatements.S_oeis_a007030

-- Reduction oeis-a007030.R1 of A007030: Non-Hamiltonian simplicial polyhedra with n nodes.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007030_R1

open OMA.S_oeis_a007030
open SimpleGraph

-- M. B. Dillencourt conjectured the order 18 count. Sean A. Irvine computed it.
-- Source: https://oeis.org/A007030/internal
--
-- We delete every vertex of degree three in one pass. A is the induced
-- graph on the remaining m vertices, B records the deleted neighborhoods.
-- A vertex of A must not still have degree three after reconstruction.
--
-- The first step isolates the case of fewer than three cubic vertices.
-- For the subcase with none, see Goedgebeur, Gringore and Zamfirescu,
-- On Non-Hamiltonian Polyhedra Without Cubic Vertices, Table 1.
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 18), Planar G → Nat.card G.edgeSet = 48 →
    Nat.card {v // Nat.card (G.neighborSet v) = 3} < 3 → Hamiltonian G

-- Geometry of the deletion. In the right hand condition r x is the rotation
-- around x on its neighbors. The rule r y (r x y) = x closes the face of
-- each dart x y in three steps. Each marked triple must be a different face.
-- This statement also allows unmarked cubic vertices on the left side.
def H2 : Prop :=
  ∀ (m : ℕ), m ≤ 15 → ∀ (G : SimpleGraph (Fin 18)) (A : SimpleGraph (Fin m))
    (B : Fin (18-m) → Set (Fin m)) (e : Fin m ⊕ Fin (18-m) ≃ Fin 18),
    (∀ x y, G.Adj (e (.inl x)) (e (.inl y)) ↔ A.Adj x y) →
    (∀ x i, G.Adj (e (.inl x)) (e (.inr i)) ↔ x ∈ B i) →
    (((Planar G ∧ Nat.card G.edgeSet = 48) ∧
      (∀ i, Nat.card (G.neighborSet (e (.inr i))) = 3)) ↔
    8 ≤ m ∧ (∀ i j, ¬G.Adj (e (.inr i)) (e (.inr j))) ∧
    (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y}))

-- Count orbits of marked cores. Neither a rotation witnessing planarity nor
-- the numbering of the marked faces is counted. The map c describes a single
-- cycle by closure under successors. The injection s chooses distinct edges
-- from s i to c (s i) for inserting the respective vertices.
-- Numerical targets for m = 8, 9, 10, 11 are 414, 40410, 382913, 830451.
def H3 : Prop :=
  let count := fun m : ℕ =>
    let S := SimpleGraph (Fin m) × (Fin (18-m) → Set (Fin m))
    let Q := fun (A : SimpleGraph (Fin m)) (B : Fin (18-m) → Set (Fin m)) =>
      ((∀ x, Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} ≠ 3) ∧
      (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y})) ∧
      ¬ ∃ (c : Fin m → Fin m) (s : Fin (18-m) ↪ Fin m),
        (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
        ∀ P : Fin m → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y
    let orbit := fun a : S => {Z : S | ∃ (f : a.1 ≃g Z.1) (p : Equiv.Perm (Fin (18-m))),
        ∀ i x, x ∈ a.2 i ↔ f x ∈ Z.2 (p i)}
    Nat.card {u : Set S // ∃ a : S, Q a.1 a.2 ∧ u = orbit a}
  ∑ m ∈ Finset.Icc 8 11, count m = 1254188

-- The same finite test with only three to six marked faces.
-- Numerical targets for m = 12, 13, 14, 15 are 523365, 97230, 4834, 48.
-- One way to organize a count is to split at separating triangles.
-- Give a block with b vertices weight b minus three. The total weight is
-- fifteen, so the unique central block has branches of weight at most seven.
-- For each triangular disk one can track spanning paths between two corners
-- with and without the third corner. Symmetries must act on the marks too.
def H4 : Prop :=
  let count := fun m : ℕ =>
    let S := SimpleGraph (Fin m) × (Fin (18-m) → Set (Fin m))
    let Q := fun (A : SimpleGraph (Fin m)) (B : Fin (18-m) → Set (Fin m)) =>
      ((∀ x, Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} ≠ 3) ∧
      (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y})) ∧
      ¬ ∃ (c : Fin m → Fin m) (s : Fin (18-m) ↪ Fin m),
        (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
        ∀ P : Fin m → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y
    let orbit := fun a : S => {Z : S | ∃ (f : a.1 ≃g Z.1) (p : Equiv.Perm (Fin (18-m))),
        ∀ i x, x ∈ a.2 i ↔ f x ∈ Z.2 (p i)}
    Nat.card {u : Set S // ∃ a : S, Q a.1 a.2 ∧ u = orbit a}
  ∑ m ∈ Finset.Icc 12 15, count m = 625477

-- Relabelling preserves the given straight-line and cyclic-order predicates.
lemma plane_transport {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (h : Planar G) : Planar H := by
  obtain ⟨p, hp, hq⟩ := h
  refine ⟨e.symm.toEquiv.toEmbedding.trans p, ?_, ?_⟩
  · intro a b c hab hca hcb
    exact hp _ _ _ (e.symm.map_rel_iff.mpr hab) (e.symm.injective.ne hca) (e.symm.injective.ne hcb)
  · intro a b c d hab hcd h₁ h₂ x hx hy
    exact hq _ _ _ _ (e.symm.map_rel_iff.mpr hab) (e.symm.map_rel_iff.mpr hcd)
      (h₁.imp e.symm.injective.ne e.symm.injective.ne)
      (h₂.imp e.symm.injective.ne e.symm.injective.ne) x hx hy

lemma ham_transport {G H : SimpleGraph (Fin 18)} (e : G ≃g H) (h : Hamiltonian G) :
    Hamiltonian H := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.trans e.toEquiv, fun i j h => e.map_rel_iff.mpr (hp i j h)⟩

lemma eligible_equiv {G H : SimpleGraph (Fin 18)} (e : G ≃g H) (h : Eligible G) : Eligible H :=
  ⟨plane_transport e h.1, (Nat.card_congr e.mapEdgeSet).symm.trans h.2.1,
    fun hh => h.2.2 (ham_transport e.symm hh)⟩

-- An adjacent successor map with no proper nonempty forward-closed set
-- has one orbit. Its least period recovers the required indexing modulo 18.
lemma spanning {X : Type} (G : SimpleGraph (Fin 18)) (e : X ≃ Fin 18) :
    Hamiltonian G ↔ ∃ f : X → X, (∀ x, G.Adj (e x) (e (f x))) ∧
      ∀ P : X → Prop, (∀ a, P a → P (f a)) → ∀ a b, P a → P b := by
  constructor
  · rintro ⟨p,hp⟩
    let q := p.trans e.symm
    refine ⟨fun x => q (finRotate 18 (q.symm x)), ?_, ?_⟩
    · intro x
      obtain ⟨i,rfl⟩ := q.surjective x
      simp only [Equiv.symm_apply_apply]
      simp only [q, Equiv.trans_apply, Equiv.apply_symm_apply]
      apply hp
      rw [finRotate_apply]
      rfl
    · intro P hs a b ha
      obtain ⟨i,rfl⟩ := q.surjective a
      obtain ⟨j,rfl⟩ := q.surjective b
      have h : ∀ n : ℕ, P (q ⟨(i.val+n)%18, by omega⟩) := by
        intro n
        induction n with
        | zero => simpa [Nat.mod_eq_of_lt i.isLt] using ha
        | succ n ih =>
          have w := hs _ ih
          simp only [Equiv.symm_apply_apply] at w
          have hh : finRotate 18 ⟨(i.val+n)%18, by omega⟩ =
              (⟨(i.val+n.succ)%18, by omega⟩ : Fin 18) := by
            rw [finRotate_apply]
            apply Fin.ext
            change ((i.val+n)%18+1)%18 = (i.val+n.succ)%18
            omega
          exact hh ▸ w
      have hj : (⟨(i.val+(18-i.val+j.val))%18, by omega⟩ : Fin 18) = j := by
        ext
        simp only
        omega
      exact hj ▸ h (18-i.val+j.val)
  · rintro ⟨f, hf, htrans⟩
    let x := e.symm 0
    have reach (a b : X) : ∃ n : ℕ, f^[n] a = b := by
      apply htrans (fun z => ∃ n : ℕ, f^[n] a = z) _ a b ⟨0, rfl⟩
      rintro z ⟨k,rfl⟩
      exact ⟨k+1, Function.iterate_succ_apply' f k a⟩
    obtain ⟨k, hk⟩ := reach (f x) x
    have pos : 0 < Function.minimalPeriod f x :=
      Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr
        ⟨k+1, Nat.succ_pos _, (Function.iterate_succ_apply f k x).trans hk⟩)
    let g := fun i : Fin (Function.minimalPeriod f x) => e (f^[i.val] x)
    have onto : Function.Surjective g := by
      intro y
      obtain ⟨n, hn⟩ := reach x (e.symm y)
      refine ⟨⟨n % Function.minimalPeriod f x, Nat.mod_lt _ pos⟩, ?_⟩
      dsimp [g]
      rw [Function.iterate_mod_minimalPeriod_eq, hn, Equiv.apply_symm_apply]
    let _ := Fintype.ofEquiv _ e.symm
    have period : Function.minimalPeriod f x = 18 := by
      apply le_antisymm
      · simpa only [Fintype.card_congr e, Fintype.card_fin] using
          (Function.minimalPeriod_le_card (f := f) (x := x))
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective g onto
    let p : Fin 18 → Fin 18 := fun i => e (f^[i.val] x)
    have sur : Function.Surjective p := by
      intro y
      obtain ⟨i, rfl⟩ := onto y
      exact ⟨⟨i.val, period ▸ i.isLt⟩, rfl⟩
    refine ⟨Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨sur,rfl⟩), ?_⟩
    intro i j hij
    change G.Adj (e (f^[i.val] x)) (e (f^[j.val] x))
    have modEq := Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i.val+1)
    rw [period] at modEq
    rw [← hij, modEq, Function.iterate_succ_apply']
    exact hf _

open Sum

-- For independent insertions into cliques, compress a spanning cycle by
-- skipping each inserted vertex. Its predecessor records the assigned edge.
-- Conversely subdivide those edges. This works even if the cliques overlap.
lemma compressed {X Y : Type} (G : SimpleGraph (Fin 18)) (e : X ⊕ Y ≃ Fin 18)
    (A : SimpleGraph X) (B : Y → Set X)
    (aa : ∀ x y, G.Adj (e (inl x)) (e (inl y)) ↔ A.Adj x y)
    (ab : ∀ x i, G.Adj (e (inl x)) (e (inr i)) ↔ x ∈ B i)
    (bb : ∀ i j, ¬ G.Adj (e (inr i)) (e (inr j)))
    (cl : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → A.Adj x y)
    (large : ∀ x : X, ∃ y, x ≠ y) :
    Hamiltonian G ↔ ∃ (c : X → X) (s : Y ↪ X),
      (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
      ∀ P : X → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y := by
  classical
  rw [spanning G e]
  constructor
  · rintro ⟨f,hf,htr⟩
    have nex (i : Y) : ∃ x, f (inr i) = inl x := by
      obtain ⟨x,hx⟩ | ⟨j,hj⟩ : (∃ x, f (inr i) = inl x) ∨ (∃ j, f (inr i) = inr j) := by
        cases f (inr i) <;> aesop
      · exact ⟨x,hx⟩
      · exact (bb i j (hj ▸ hf (inr i))).elim
    choose t ht using nex
    have pre (i : Y) : ∃ x, f (inl x) = inr i := by
      obtain ⟨a,ha⟩ := htr (fun z => ∃ w, f w = z)
        (fun w _ => ⟨w,rfl⟩) (f (inr i)) (inr i) ⟨_,rfl⟩
      cases a with
      | inl x => exact ⟨x,ha⟩
      | inr j => rw [ht j] at ha; contradiction
    choose u hu using pre
    let s : Y ↪ X := ⟨u, fun i j h => inr.inj ((hu i).symm.trans
      ((congrArg (fun x => f (inl x)) h).trans (hu j)))⟩
    let r : X ⊕ Y → X := Sum.elim id t
    let c := fun x => r (f (inl x))
    have hc : ∀ P : X → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y := by
      intro P hp x y h
      apply htr (fun z => P (r z)) _ (inl x) (inl y) h
      rintro (w | i) hw
      · exact hp w hw
      · rw [ht i]; exact hw
    have ne (x : X) : x ≠ c x := by
      intro h
      obtain ⟨y, hy⟩ := large x
      apply hy
      exact hc (fun a => x = a) (by rintro _ rfl; exact h) x y rfl
    have right (i : Y) : t i ∈ B i :=
      (ab _ _).mp (ht i ▸ (hf (inr i)).symm)
    refine ⟨c, s, ?_, ?_, hc⟩
    · intro x
      have h := hf (inl x)
      have hn := ne x
      unfold c at hn ⊢
      cases hfx : f (inl x) with
      | inl y => rw [hfx] at h; exact (aa _ _).mp h
      | inr i =>
        rw [hfx] at h hn
        exact cl i x ((ab _ _).mp h) _ (right i) hn
    · intro i
      change u i ∈ B i ∧ r (f (inl (u i))) ∈ B i
      rw [hu i]
      exact ⟨(ab _ _).mp (hu i ▸ hf (inl (u i))), right i⟩
  · rintro ⟨c,s,hc,hs,ht⟩
    let g : X → X ⊕ Y := fun x =>
      if h : ∃ i, s i = x then inr h.choose else inl (c x)
    have hg (i : Y) : g (s i) = inr i := by
      have h : ∃ j, s j = s i := ⟨i,rfl⟩
      exact (dif_pos h).trans (congrArg inr (s.injective h.choose_spec))
    let f : X ⊕ Y → X ⊕ Y := Sum.elim g (fun i => inl (c (s i)))
    refine ⟨f, ?_, ?_⟩
    · rintro (x | i)
      · change G.Adj _ (e (g x))
        by_cases h : ∃ i, s i = x
        · obtain ⟨i,rfl⟩ := h
          rw [hg]
          exact (ab _ _).mpr (hs i).1
        · rw [show g x = inl (c x) from dif_neg h]
          exact (aa _ _).mpr (hc x)
      · exact ((ab _ _).mpr (hs i).2).symm
    · intro P hp a b ha
      have start : ∃ x, P (inl x) := by
        cases a with
        | inl x => exact ⟨x,ha⟩
        | inr i => exact ⟨_,hp _ ha⟩
      obtain ⟨x,hx⟩ := start
      have all (y : X) : P (inl y) := by
        apply ht (fun z => P (inl z)) _ x y hx
        intro z hz
        have step : P (g z) := hp _ hz
        by_cases h : ∃ i, s i = z
        · obtain ⟨i,rfl⟩ := h
          rw [hg] at step
          exact hp _ step
        · rwa [show g z = inl (c z) from dif_neg h] at step
      cases b with
      | inl y => exact all y
      | inr i =>
        have hi : P (g (s i)) := hp _ (all (s i))
        rwa [hg] at hi

-- Realize any proposed pair on the common labelled vertex type.
lemma build_graph {X Y : Type} (A : SimpleGraph X) (B : Y → Set X) (e : X ⊕ Y ≃ Fin 18) :
    ∃ G : SimpleGraph (Fin 18),
      (∀ x y, G.Adj (e (inl x)) (e (inl y)) ↔ A.Adj x y) ∧
      (∀ x i, G.Adj (e (inl x)) (e (inr i)) ↔ x ∈ B i) ∧
      (∀ i j, ¬G.Adj (e (inr i)) (e (inr j))) := by
  let R : X ⊕ Y → X ⊕ Y → Prop :=
    Sum.elim (fun x => Sum.elim (A.Adj x) (fun i => x ∈ B i))
      (fun i => Sum.elim (fun x => x ∈ B i) (fun _ => False))
  let K : SimpleGraph (X ⊕ Y) :=
    { Adj := R
      symm := by constructor; rintro (x | i) (y | j) h; exact Adj.symm h; exact h; exact h; exact h
      loopless := by constructor; rintro (x | i); exact A.loopless.irrefl x; exact id }
  refine ⟨K.comap e.symm, ?_, ?_, ?_⟩
  · intro x y
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    rfl
  · intro x i
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    rfl
  · intro i j
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    exact id

-- The degree test is intrinsic. Restrict any isomorphism to the two parts,
-- and extend a pair of compatible bijections by their disjoint sum.
lemma compare_graphs {X Y : Type} [Finite X] [Finite Y] {A C : SimpleGraph X} {B D : Y → Set X}
    {G H : SimpleGraph (Fin 18)} {e d : X ⊕ Y ≃ Fin 18}
    (aa : ∀ x y, G.Adj (e (inl x)) (e (inl y)) ↔ A.Adj x y)
    (ab : ∀ x i, G.Adj (e (inl x)) (e (inr i)) ↔ x ∈ B i)
    (bb : ∀ i j, ¬G.Adj (e (inr i)) (e (inr j)))
    (ga : ∀ x, Nat.card (G.neighborSet (e (inl x))) ≠ 3)
    (gb : ∀ i, Nat.card (G.neighborSet (e (inr i))) = 3)
    (cc : ∀ x y, H.Adj (d (inl x)) (d (inl y)) ↔ C.Adj x y)
    (cd : ∀ x i, H.Adj (d (inl x)) (d (inr i)) ↔ x ∈ D i)
    (dd : ∀ i j, ¬H.Adj (d (inr i)) (d (inr j)))
    (ha : ∀ x, Nat.card (H.neighborSet (d (inl x))) ≠ 3)
    (hb : ∀ i, Nat.card (H.neighborSet (d (inr i))) = 3) :
    Nonempty (G ≃g H) ↔ ∃ (f : A ≃g C) (p : Equiv.Perm Y), ∀ i x, x ∈ B i ↔ f x ∈ D (p i) := by
  constructor
  · rintro ⟨g⟩
    have left (x : X) : ∃ y, g (e (inl x)) = d (inl y) := by
      obtain ⟨y | j,h⟩ := d.surjective (g (e (inl x)))
      · exact ⟨y,h.symm⟩
      · exact (ga x ((Nat.card_congr (g.mapNeighborSet _)).trans (h ▸ hb j))).elim
    have right (i : Y) : ∃ j, g (e (inr i)) = d (inr j) := by
      obtain ⟨y | j,h⟩ := d.surjective (g (e (inr i)))
      · apply (ha y _).elim
        rw [h, ← Nat.card_congr (g.mapNeighborSet _)]
        exact gb i
      · exact ⟨j,h.symm⟩
    choose l hl using left
    choose r hr using right
    have li : Function.Injective l := by
      intro x y h
      apply inl.inj (β := Y)
      apply e.injective
      apply g.injective
      rw [hl, hl, h]
    have ri : Function.Injective r := by
      intro i j h
      apply inr.inj (α := X)
      apply e.injective
      apply g.injective
      rw [hr, hr, h]
    let f : A ≃g C := {
      toEquiv := Equiv.ofBijective l ⟨li,Finite.surjective_of_injective li⟩
      map_rel_iff' := by
        intro x y
        change C.Adj (l x) (l y) ↔ A.Adj x y
        rw [← cc, ← hl, ← hl, g.map_rel_iff, aa] }
    refine ⟨f, Equiv.ofBijective r ⟨ri,Finite.surjective_of_injective ri⟩, ?_⟩
    intro i x
    change x ∈ B i ↔ l x ∈ D (r i)
    rw [← cd, ← hl, ← hr, g.map_rel_iff, ab]
  · rintro ⟨f,p,h⟩
    let g := e.symm.trans ((Equiv.sumCongr f.toEquiv p).trans d)
    have gl (x : X) : g (e (inl x)) = d (inl (f x)) := by
      simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have gr (i : Y) : g (e (inr i)) = d (inr (p i)) := by
      simp only [g, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    refine ⟨⟨g, ?_⟩⟩
    intro a b
    obtain ⟨x | i,rfl⟩ := e.surjective a <;> obtain ⟨y | j,rfl⟩ := e.surjective b
    · rw [gl, gl, aa, cc, f.map_rel_iff]
    · rw [gl, gr, ab, cd, h]
    · rw [adj_comm, adj_comm (G := G), gr, gl, ab, cd, h]
    · rw [gr, gr]
      exact iff_of_false (dd _ _) (bb _ _)

-- Account for the change in each surviving vertex's degree.
lemma neighbor_count {X Y : Type} [Finite X] [Finite Y] {A : SimpleGraph X} {B : Y → Set X}
    {G : SimpleGraph (Fin 18)} {e : X ⊕ Y ≃ Fin 18}
    (aa : ∀ x y, G.Adj (e (inl x)) (e (inl y)) ↔ A.Adj x y)
    (ab : ∀ x i, G.Adj (e (inl x)) (e (inr i)) ↔ x ∈ B i) (x : X) :
    Nat.card (G.neighborSet (e (inl x))) =
      Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} := by
  let R := fun z => G.Adj (e (inl x)) (e z)
  let f : {z // R z} ≃ G.neighborSet (e (inl x)) :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  let g : {z // R z} ≃ (A.neighborSet x) ⊕ {i // x ∈ B i} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight (aa x))
      (Equiv.subtypeEquivRight (ab x)))
  rw [Nat.card_congr (f.symm.trans g), Nat.card_sum]

lemma class_size {m : ℕ} {e : Fin m ⊕ Fin (18-m) ≃ Fin 18} {G : SimpleGraph (Fin 18)}
    (ha : ∀ x, Nat.card (G.neighborSet (e (inl x))) ≠ 3)
    (hb : ∀ i, Nat.card (G.neighborSet (e (inr i))) = 3) :
    Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} = m := by
  let f : Fin m → {v // Nat.card (G.neighborSet v) ≠ 3} := fun x => ⟨_, ha x⟩
  have h : Function.Bijective f := by
    constructor
    · exact fun _ _ heq => inl.inj (e.injective (congrArg Subtype.val heq))
    · rintro ⟨v,hv⟩
      obtain ⟨x|i,rfl⟩ := e.surjective v
      · exact ⟨x,rfl⟩
      · exact (hv (hb i)).elim
  rw [← Nat.card_congr (Equiv.ofBijective f h), Nat.card_fin]

lemma size_eq {G H : SimpleGraph (Fin 18)} (f : G ≃g H) :
    Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} =
    Nat.card {v // Nat.card (H.neighborSet v) ≠ 3} := by
  apply Nat.card_congr (Equiv.subtypeEquiv f.toEquiv _)
  intro v
  change Nat.card (G.neighborSet v) ≠ 3 ↔ Nat.card (H.neighborSet (f v)) ≠ 3
  rw [Nat.card_congr (f.mapNeighborSet v)]

lemma split_vertices (G : SimpleGraph (Fin 18)) {m : ℕ}
    (hm : Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} = m) :
    (Nat.card {v // Nat.card (G.neighborSet v) = 3} = 18-m) ∧
    (m ≤ 18) ∧
    ∃ e : Fin m ⊕ Fin (18-m) ≃ Fin 18,
      (∀ x, Nat.card (G.neighborSet (e (inl x))) ≠ 3) ∧
      (∀ i, Nat.card (G.neighborSet (e (inr i))) = 3) := by
  classical
  let P := fun v => Nat.card (G.neighborSet v) = 3
  let F := (Equiv.sumComm _ _).trans (Equiv.sumCompl P)
  have hc := Nat.card_congr F
  rw [Nat.card_sum, Nat.card_fin] at hc
  change Nat.card {v // ¬P v} = m at hm
  rw [hm] at hc
  have hy : Nat.card {v // P v} = 18-m := by omega
  let l := (Finite.equivFin {v // ¬P v}).trans (finCongr hm)
  let r := (Finite.equivFin {v // P v}).trans (finCongr hy)
  exact ⟨hy, by omega, (Equiv.sumCongr l.symm r.symm).trans F,
    fun x => (l.symm x).property, fun i => (r.symm i).property⟩

-- Select one witness per distinct value of a finite invariant.
lemma choose_classes {α β : Type} [Finite β] (P : α → Prop) (o : α → β) :
    ∃ L : Finset α,
      L.card = Nat.card {u : β // ∃ a, P a ∧ u = o a} ∧
      (∀ a ∈ L, P a) ∧
      (∀ a ∈ L, ∀ b ∈ L, o a = o b → a = b) ∧
      (∀ a, P a → ∃ b ∈ L, o a = o b) := by
  classical
  let U := {u : β // ∃ a, P a ∧ u = o a}
  let _ := Fintype.ofFinite U
  let l : U → α := fun u => u.property.choose
  have hl (u : U) : P (l u) ∧ u.val = o (l u) := u.property.choose_spec
  have inj : Function.Injective l := by
    intro u v h
    exact Subtype.ext ((hl u).2.trans ((congrArg o h).trans (hl v).2.symm))
  refine ⟨Finset.univ.image l, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α := U)).symm
  · intro a ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hl u).1
  · intro a ha b hb he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg l (Subtype.ext ((hl u).2.trans (he.trans (hl v).2.symm)))
  · intro a ha
    let u : U := ⟨o a,a,ha,rfl⟩
    exact ⟨l u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,(hl u).2⟩

-- Equality of orbits is exactly isomorphism carrying the marked faces.
lemma orbit_equal {X Y : Type} {A C : SimpleGraph X} {B D : Y → Set X} :
    {Z : SimpleGraph X × (Y → Set X) | ∃ (f : A ≃g Z.1) (p : Equiv.Perm Y),
        ∀ i x, x ∈ B i ↔ f x ∈ Z.2 (p i)} =
    {Z : SimpleGraph X × (Y → Set X) | ∃ (f : C ≃g Z.1) (p : Equiv.Perm Y),
        ∀ i x, x ∈ D i ↔ f x ∈ Z.2 (p i)} ↔
    ∃ (f : A ≃g C) (p : Equiv.Perm Y), ∀ i x, x ∈ B i ↔ f x ∈ D (p i) := by
  constructor
  · intro h
    change (C,D) ∈ {Z : SimpleGraph X × (Y → Set X) | ∃ (f : A ≃g Z.1) (p : Equiv.Perm Y),
         ∀ i x, x ∈ B i ↔ f x ∈ Z.2 (p i)}
    rw [h]
    exact ⟨SimpleGraph.Iso.refl,Equiv.refl _,fun _ _ => Iff.rfl⟩
  · rintro ⟨f,p,h⟩
    ext z
    constructor
    · rintro ⟨g,q,hg⟩
      refine ⟨f.symm.trans g, p.symm.trans q, fun i x => ?_⟩
      have hu := (h (p.symm i) (f.symm x)).symm.trans (hg _ _)
      rw [Equiv.apply_symm_apply, RelIso.apply_symm_apply] at hu
      exact hu
    · rintro ⟨g,q,hg⟩
      exact ⟨f.trans g, p.trans q,fun i x => (h i x).trans (hg _ _)⟩

lemma on_triangle {m : ℕ} {A : SimpleGraph (Fin m)} {B : Fin (18-m) → Set (Fin m)}
    (h : A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y}) :
    ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → A.Adj x y := by
  obtain ⟨_,_,_,r,hr,hb⟩ := h
  intro i
  obtain ⟨a,b,hab,hi⟩ := hb i
  obtain ⟨hac,hbc,_⟩ := hr a b hab
  rw [hi]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) hne <;> first
    | exact (hne rfl).elim
    | exact hab
    | exact hab.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm

-- For fixed m construct the representatives of the original graphs.
-- orbit_equal and compare_graphs transfer both uniqueness and coverage.
lemma selection (h₂ : H2) (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 15) :
    ∃ R : Finset (SimpleGraph (Fin 18)),
      R.card = (fun m : ℕ =>
    let S := SimpleGraph (Fin m) × (Fin (18-m) → Set (Fin m))
    let Q := fun (A : SimpleGraph (Fin m)) (B : Fin (18-m) → Set (Fin m)) =>
      ((∀ x, Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} ≠ 3) ∧
      (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y})) ∧
      ¬ ∃ (c : Fin m → Fin m) (s : Fin (18-m) ↪ Fin m),
        (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
        ∀ P : Fin m → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y
    let orbit := fun a : S => {Z : S | ∃ (f : a.1 ≃g Z.1) (p : Equiv.Perm (Fin (18-m))),
        ∀ i x, x ∈ a.2 i ↔ f x ∈ Z.2 (p i)}
    Nat.card {u : Set S // ∃ a : S, Q a.1 a.2 ∧ u = orbit a}) m ∧
      (∀ G ∈ R, Eligible G ∧ Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} = m) ∧
      (∀ G ∈ R, ∀ H ∈ R, Nonempty (G ≃g H) → G = H) ∧
      ∀ G : SimpleGraph (Fin 18), Eligible G →
        Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} = m → ∃ H ∈ R, Nonempty (G ≃g H) := by
  classical
  let S := SimpleGraph (Fin m) × (Fin (18-m) → Set (Fin m))
  let Q := fun (A : SimpleGraph (Fin m)) (B : Fin (18-m) → Set (Fin m)) =>
      ((∀ x, Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} ≠ 3) ∧
      (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y})) ∧
      ¬ ∃ (c : Fin m → Fin m) (s : Fin (18-m) ↪ Fin m),
        (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
        ∀ P : Fin m → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y
  let orbit := fun a : S => {Z : S | ∃ (f : a.1 ≃g Z.1) (p : Equiv.Perm (Fin (18-m))),
        ∀ i x, x ∈ a.2 i ↔ f x ∈ Z.2 (p i)}
  obtain ⟨L,hcard,hl,huniq,hcover⟩ := choose_classes (fun a : S => Q a.1 a.2) orbit
  let e : Fin m ⊕ Fin (18-m) ≃ Fin 18 :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have large (x : Fin m) : ∃ y : Fin m, x ≠ y := by
    by_cases hx : x.val = 0
    · exact ⟨⟨1,by omega⟩,fun he => by have := congrArg Fin.val he; simp [hx] at this⟩
    · exact ⟨⟨0,by omega⟩,fun he => hx (congrArg Fin.val he)⟩
  choose g hg using fun a : S => build_graph a.1 a.2 e
  have good (a : S) (ha : a ∈ L) :
      Eligible (g a) ∧ (∀ x, Nat.card ((g a).neighborSet (e (inl x))) ≠ 3) ∧
        (∀ i, Nat.card ((g a).neighborSet (e (inr i))) = 3) := by
    obtain ⟨⟨hn,hv⟩,hbad⟩ := hl a ha
    obtain ⟨aa,ab,bb⟩ := hg a
    obtain ⟨⟨pl,edges⟩,hb⟩ := (h₂ m hhi _ _ _ e aa ab).mpr ⟨hlo,bb,hv⟩
    refine ⟨⟨pl,edges,fun h => hbad ((compressed _ e _ _ aa ab bb (on_triangle hv) large).mp h)⟩,
      fun x => ?_,hb⟩
    rw [neighbor_count aa ab]
    exact hn x
  have unique (a : S) (ha : a ∈ L) (b : S) (hb : b ∈ L) (hi : Nonempty (g a ≃g g b)) :
      a = b := by
    obtain ⟨aa,ab,bb⟩ := hg a
    obtain ⟨cc,cd,dd⟩ := hg b
    obtain ⟨_,ga,gb⟩ := good a ha
    obtain ⟨_,hc,hd⟩ := good b hb
    exact huniq a ha b hb (orbit_equal.mpr ((compare_graphs aa ab bb ga gb cc cd dd hc hd).mp hi))
  refine ⟨L.image g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hcard
    intro a ha b hb he
    exact unique a ha b hb (he ▸ (show Nonempty (g a ≃g g a) from ⟨SimpleGraph.Iso.refl⟩))
  · intro G hG
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨hg₁,hg₂,hg₃⟩ := good a ha
    exact ⟨hg₁,class_size hg₂ hg₃⟩
  · intro G hG H hH hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hH
    exact congrArg g (unique a ha b hb hi)
  · intro G hG hm
    obtain ⟨_,_,d,ha,hb⟩ := split_vertices G hm
    let A := G.comap (fun x => d (inl x))
    let B : Fin (18-m) → Set (Fin m) := fun i => {x | G.Adj (d (inl x)) (d (inr i))}
    have aa : ∀ x y, G.Adj (d (inl x)) (d (inl y)) ↔ A.Adj x y := fun _ _ => Iff.rfl
    have ab : ∀ x i, G.Adj (d (inl x)) (d (inr i)) ↔ x ∈ B i := fun _ _ => Iff.rfl
    obtain ⟨_,bb,hv⟩ := (h₂ m hhi G A B d aa ab).mp ⟨⟨hG.1,hG.2.1⟩,hb⟩
    have hq : Q A B := by
      refine ⟨⟨fun x => ?_,hv⟩, fun h => hG.2.2
        ((compressed _ d A B aa ab bb (on_triangle hv) large).mpr h)⟩
      rw [← neighbor_count aa ab]
      exact ha x
    obtain ⟨b,hb',he⟩ := hcover (A,B) hq
    obtain ⟨cc,cd,dd⟩ := hg b
    obtain ⟨_,hc,hd⟩ := good b hb'
    exact ⟨g b,Finset.mem_image.mpr ⟨b,hb',rfl⟩,
      (compare_graphs aa ab bb ha hb cc cd dd hc hd).mpr (orbit_equal.mp he)⟩

-- Locate every eligible graph in the permitted range of core sizes.
lemma bounds (h₁ : H1) (h₂ : H2) {G : SimpleGraph (Fin 18)} (hG : Eligible G) :
    Nat.card {v // Nat.card (G.neighborSet v) ≠ 3} ∈ Finset.Icc 8 15 := by
  let m := Nat.card {v // Nat.card (G.neighborSet v) ≠ 3}
  obtain ⟨hc,hm,e,_,hb⟩ := split_vertices G (m := m) rfl
  have hi : m ≤ 15 := by
    by_contra h
    exact hG.2.2 (h₁ G hG.1 hG.2.1 (by omega))
  let A := G.comap (fun x => e (inl x))
  let B : Fin (18-m) → Set (Fin m) := fun i => {x | G.Adj (e (inl x)) (e (inr i))}
  obtain ⟨lo,_⟩ := (h₂ m hi G A B e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp
      ⟨⟨hG.1,hG.2.1⟩,hb⟩
  exact Finset.mem_Icc.mpr ⟨lo,hi⟩

-- Different sizes cannot collide, even up to isomorphism.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a007030.main := by
  intro h₁ h₂ h₃ h₄
  classical
  let count := fun m : ℕ =>
    let S := SimpleGraph (Fin m) × (Fin (18-m) → Set (Fin m))
    let Q := fun (A : SimpleGraph (Fin m)) (B : Fin (18-m) → Set (Fin m)) =>
      ((∀ x, Nat.card (A.neighborSet x) + Nat.card {i // x ∈ B i} ≠ 3) ∧
      (A.Connected ∧ Nat.card A.edgeSet = 3*m-6 ∧ Function.Injective B ∧
      ∃ r : Fin m → Fin m → Fin m,
        (∀ x y, A.Adj x y → A.Adj x (r x y) ∧ A.Adj y (r x y) ∧ r y (r x y) = x ∧
          ∀ z, A.Adj x z → ∃ j : Fin m, (r x)^[j.val] y = z) ∧
        ∀ i, ∃ x y, A.Adj x y ∧ B i = {x,y,r x y})) ∧
      ¬ ∃ (c : Fin m → Fin m) (s : Fin (18-m) ↪ Fin m),
        (∀ x, A.Adj x (c x)) ∧ (∀ i, s i ∈ B i ∧ c (s i) ∈ B i) ∧
        ∀ P : Fin m → Prop, (∀ x, P x → P (c x)) → ∀ x y, P x → P y
    let orbit := fun a : S => {Z : S | ∃ (f : a.1 ≃g Z.1) (p : Equiv.Perm (Fin (18-m))),
        ∀ i x, x ∈ a.2 i ↔ f x ∈ Z.2 (p i)}
    Nat.card {u : Set S // ∃ a : S, Q a.1 a.2 ∧ u = orbit a}
  let J := Finset.Icc (8 : ℕ) 15
  have t : ∑ m ∈ J, count m = 1879665 := by
    have jeq : J = (Finset.Icc 8 11) ∪ (Finset.Icc 12 15) := by
      ext m
      simp only [J,Finset.mem_union,Finset.mem_Icc]
      omega
    have dj : Disjoint (Finset.Icc (8 : ℕ) 11) (Finset.Icc 12 15) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_Icc]
      omega
    change ∑ m ∈ Finset.Icc 8 11, count m = 1254188 at h₃
    change ∑ m ∈ Finset.Icc 12 15, count m = 625477 at h₄
    rw [jeq, Finset.sum_union dj,h₃,h₄]
  have exist (m : ℕ) (h : m ∈ J) := selection h₂ m
    (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2
  choose! R hr using exist
  have sep : (↑J : Set ℕ).PairwiseDisjoint R := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro G hGi hGj
    exact hij (((hr i hi).2.1 G hGi).2.symm.trans ((hr j hj).2.1 G hGj).2)
  refine ⟨J.biUnion R, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion sep, ← t]
    exact Finset.sum_congr rfl (fun i hi => (hr i hi).1)
  · intro G hG
    obtain ⟨i,hi,hg⟩ := Finset.mem_biUnion.mp hG
    exact ((hr i hi).2.1 G hg).1
  · intro G H hG hH his
    obtain ⟨i,hi,hg⟩ := Finset.mem_biUnion.mp hG
    obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨f⟩ := his
    have eq : i = j := ((hr i hi).2.1 G hg).2.symm.trans
      ((size_eq f).trans ((hr j hj).2.1 H hh).2)
    subst j
    exact (hr i hi).2.2.1 G hg H hh ⟨f⟩
  · intro G hG
    have h := bounds h₁ h₂ hG
    obtain ⟨K,hK,e⟩ := (hr _ h).2.2.2 G hG rfl
    exact ⟨K,Finset.mem_biUnion.mpr ⟨_,h,hK⟩,e⟩

end OMA.R_oeis_a007030_R1
