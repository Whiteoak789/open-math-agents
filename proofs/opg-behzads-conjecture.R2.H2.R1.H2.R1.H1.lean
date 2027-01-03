import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-behzads-conjecture.R2.H2.R1.H2.R1.H1`

`cyclic` is the Behzad–Chartrand–Cooper cyclic total colouring of a graph with at most `D + 1`
vertices: modulo the odd number `m = 2 * (card / 2) + 1`, vertex `i` gets `2i` and edge `ij`
gets `i + j`. Each connected component is coloured by it when small, and by the hypothesis
(transported to `Fin n`) when large; the component colourings are then glued.
-/

section
open OMA.S_opg_behzads_conjecture SimpleGraph

private lemma cyclic {W : Type} [Fintype W] {D : ℕ} (G : SimpleGraph W)
    (hn : Fintype.card W ≤ D + 1) :
    ∃ (cv : W → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)), IsTotalColoring G cv ce := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (Fintype.card W / 2) + 1 := ⟨_, rfl⟩
  have hnm : Fintype.card W ≤ m := by omega
  let i := Fintype.equivFin W
  let c : Sym2 W → Fin (D + 2) := Sym2.lift ⟨fun x y =>
    ⟨((i x).1 + (i y).1) % m, (Nat.mod_lt _ (by omega)).trans_le (by omega)⟩,
    fun x y => by simp only [add_comm]⟩
  have key : ∀ u v w, c s(u, v) = c s(u, w) → v = w := fun u v w h => i.injective <| Fin.ext <|
    (Nat.ModEq.add_left_cancel' _ (congrArg Fin.val h)).eq_of_lt_of_lt
      ((i v).2.trans_le hnm) ((i w).2.trans_le hnm)
  refine ⟨fun v => c s(v, v), fun e => c e.1, fun u v h e => ?_, fun e f hef ⟨v, hv, hv'⟩ h => ?_,
    fun e v hv h => ?_⟩
  · refine h.ne (i.injective <| Fin.ext <|
      (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.2 ⟨_, hm⟩) ?_).eq_of_lt_of_lt
        ((i u).2.trans_le hnm) ((i v).2.trans_le hnm))
    simp only [two_mul]
    exact congrArg Fin.val e
  · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hv
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv'
    simp only [hu, hw] at h
    exact hef (Subtype.ext (by rw [hu, hw, key _ _ _ h]))
  · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hv
    have hadj : G.Adj v u := by simpa [hu] using e.2
    simp only [hu] at h
    exact hadj.ne (key _ _ _ h).symm

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro hconn V _ G _ hΔ
  classical
  have H : ∀ C : G.ConnectedComponent, ∃ (cv : C → Fin (G.maxDegree + 2)) (ce : _),
      IsTotalColoring C.toSimpleGraph cv ce := by
    intro C
    by_cases h : Fintype.card C ≤ G.maxDegree + 1
    · exact cyclic _ h
    have i := C.toSimpleGraph.overFinIso rfl
    obtain ⟨cv, ce, h1, h2, h3⟩ := hconn _ _ _ (i.connected_iff.1 C.connected_toSimpleGraph) hΔ
      (i.maxDegree_eq.symm.le.trans (Copy.maxDegree_mono
        ⟨C.toSimpleGraph_hom, Subtype.val_injective⟩)) (by omega)
    exact ⟨cv ∘ i, ce ∘ i.mapEdgeSet, fun u v h => h1 _ _ (i.map_adj_iff.2 h),
      fun e f hne ⟨v, hv, hv'⟩ => h2 _ _ (i.mapEdgeSet.injective.ne hne)
        ⟨i v, Sym2.mem_map.2 ⟨v, hv, rfl⟩, Sym2.mem_map.2 ⟨v, hv', rfl⟩⟩,
      fun e v hv => h3 _ _ (Sym2.mem_map.2 ⟨v, hv, rfl⟩)⟩
  choose cv ce h using H
  have hcv : ∀ C v (hv : v ∈ C.supp), cv (G.connectedComponentMk v) ⟨v, rfl⟩ = cv C ⟨v, hv⟩ := by
    rintro _ v rfl
    rfl
  have hp : ∀ e : G.edgeSet, ∃ (C : G.ConnectedComponent) (a : C.toSimpleGraph.edgeSet),
      a.1.map Subtype.val = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨_, ⟨s(⟨u, rfl⟩, ⟨v, (ConnectedComponent.sound he.reachable).symm⟩), he⟩, rfl⟩
  choose C a ha using hp
  have key : ∀ (C D : G.ConnectedComponent) (a : C.toSimpleGraph.edgeSet)
      (b : D.toSimpleGraph.edgeSet) (v : V), a.1.map Subtype.val ≠ b.1.map Subtype.val →
      v ∈ a.1.map Subtype.val → v ∈ b.1.map Subtype.val → ce C a ≠ ce D b := by
    intro C D a b v hne hva hvb
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hva
    obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.1 hvb
    obtain rfl : C = D := x.2.symm.trans (hxy ▸ y.2)
    obtain rfl := Subtype.ext hxy
    exact (h _).2.1 _ _ (fun e => hne (e ▸ rfl)) ⟨_, hx, hy⟩
  refine ⟨fun v => cv (G.connectedComponentMk v) ⟨v, rfl⟩, fun e => ce _ (a e), fun u v hadj => ?_,
    fun e f hef ⟨v, hv, hv'⟩ => key _ _ _ _ v ?_ ?_ ?_, fun e v hv => ?_⟩
  · dsimp only
    rw [hcv _ v (ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm)]
    exact (h _).1 ⟨u, rfl⟩ ⟨v, _⟩ hadj
  · rwa [ha, ha, Subtype.coe_ne_coe]
  · rwa [ha]
  · rwa [ha]
  · rw [← ha e] at hv
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hv
    dsimp only
    rw [hcv _ _ x.2]
    exact (h _).2.2 _ x hx

end
