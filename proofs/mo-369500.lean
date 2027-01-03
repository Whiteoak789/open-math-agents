import OMAStatements.S_mo_369500
open OMA.S_mo_369500 (Elementary)

theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  intro p _ G _ _ P
  let _ : Fintype (Elementary p G) := Fintype.ofFinite _
  rw [← Nat.card_prod, ← Nat.card_sigma]
  symm
  let sw : (Σ A : Elementary p G, {Q : Sylow p G // A.1 ≤ (Q : Subgroup G)}) ≃
      (Σ Q : Sylow p G, {A : Elementary p G // A.1 ≤ (Q : Subgroup G)}) :=
    ⟨fun ⟨A, Q, h⟩ => ⟨Q, A, h⟩, fun ⟨Q, A, h⟩ => ⟨A, Q, h⟩, fun _ => rfl, fun _ => rfl⟩
  refine Nat.card_congr (sw.trans (Equiv.sigmaEquivProdOfEquiv fun Q => ?_))
  let H : Subgroup G := Q
  let e1 : Elementary p H ≃ {A : Elementary p G // A.1 ≤ H} :=
    ⟨fun A => ⟨⟨A.1.map H.subtype, A.2.map fun f => (A.1.equivMapOfInjective H.subtype H.subtype_injective).symm.trans f⟩, Subgroup.map_subtype_le A.1⟩,
     fun A => ⟨A.1.1.subgroupOf H, A.1.2.map fun f => (Subgroup.subgroupOfEquivOfLe A.2).trans f⟩,
     fun A => Subtype.ext ((Subgroup.MapSubtype.orderIso H).left_inv A.1),
     fun A => Subtype.ext (Subtype.ext (Subgroup.map_subgroupOf_eq_of_le A.2))⟩
  let e := Q.equiv P
  exact e1.symm.trans (e.mapSubgroup.toEquiv.subtypeEquiv fun A =>
    ⟨fun ⟨f⟩ => ⟨(e.subgroupMap A).symm.trans f⟩, fun ⟨f⟩ => ⟨(e.subgroupMap A).trans f⟩⟩)
