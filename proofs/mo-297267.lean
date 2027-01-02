import OMAStatements.S_mo_297267

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_297267.main := by
  open Set Polynomial Function Topology OMA.S_mo_297267 in
  intro p hp
  let a₀ : realSegment := ⟨0, by norm_num [realSegment]⟩
  have hsep : p.Separable := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z => by
    by_contra! h
    exact hp z ⟨0, a₀.2, h.1.symm⟩ h.2
  have : ContractibleSpace realSegment := (convex_Icc _ _).contractibleSpace ⟨0, a₀.2⟩
  have : LocallyPathConnectedSpace realSegment := (convex_Icc _ _).locallyPathConnectedSpace
  have : CompactSpace realSegment := isCompact_iff_compactSpace.mp isCompact_Icc
  have lift (s : realSegment) (z : ℂ) (h : p.eval z = s) :=
    p.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
      ⟨fun t : realSegment => (t : ℂ), by fun_prop⟩ h fun t ⟨k, hk, e⟩ => hp k ⟨t, t.2, e.symm⟩ hk
  choose γ hγ using fun i : p.rootSet ℂ => (lift a₀ i (mem_rootSet.1 i.2).2).exists
  have hev i s : p.eval (γ i s) = s := congrFun (hγ i).2 s
  have uniq (s) (F G : C(realSegment, ℂ)) (hF : ∀ t, p.eval (F t) = t) (hG : ∀ t, p.eval (G t) = t)
      (h : G s = F s) : F = G := (lift s _ (hF s)).unique ⟨rfl, funext hF⟩ ⟨h, funext hG⟩
  let Φ (x : p.rootSet ℂ × realSegment) : preimageSegment p :=
    ⟨γ x.1 x.2, x.2, x.2.2, (hev _ _).symm⟩
  have hΦ : Bijective Φ := by
    refine ⟨fun ⟨i, s⟩ ⟨j, t⟩ h => ?_, fun ⟨z, s, hs, h⟩ => ?_⟩
    · have h' : γ i s = γ j t := congrArg Subtype.val h
      obtain rfl : s = t := Subtype.ext (Complex.ofReal_injective (by rw [← hev i, ← hev j, h']))
      obtain rfl : i = j := Subtype.ext (by
        rw [← (hγ i).1, ← (hγ j).1, uniq s _ _ (hev i) (hev j) h'.symm])
      rfl
    · obtain ⟨F, hF, hFp⟩ := (lift ⟨s, hs⟩ z h.symm).exists
      have hFe t : p.eval (F t) = t := congrFun hFp t
      have hr : F a₀ ∈ p.rootSet ℂ := mem_rootSet.2 ⟨hsep.ne_zero, hFe a₀⟩
      refine ⟨(⟨_, hr⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
      change γ ⟨_, hr⟩ ⟨s, hs⟩ = z
      rwa [← uniq a₀ F (γ _) hFe (hev _) (hγ _).1]
  let Ψ : p.rootSet ℂ × realSegment ≃ₜ preimageSegment p :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ)
      ((continuous_prod_of_discrete_left.2 fun i => (γ i).continuous).subtype_mk _)
  have hq : IsCoinducing fun x => (Ψ.symm x).1 :=
    (isQuotientMap_fst.comp Ψ.symm.isQuotientMap).isCoinducing
  have hfib i : (fun x => (Ψ.symm x).1) ⁻¹' {i} = range (Ψ ∘ Prod.mk i) :=
    Set.ext fun x => ⟨fun h => ⟨(Ψ.symm x).2, by
      rw [← show (Ψ.symm x).1 = i from h]; exact Ψ.apply_symm_apply x⟩, by rintro ⟨s, rfl⟩; simp⟩
  have hconn i : IsConnected ((fun x => (Ψ.symm x).1) ⁻¹' {i}) :=
    hfib i ▸ isConnected_range (Ψ.continuous.comp (Continuous.prodMk_right i))
  refine ⟨⟨(hq.connectedComponentsHomeomorph hconn).toEquiv.trans <|
    (Equiv.ofBijective _ ⟨fun a b h => by simpa using ConnectedComponents.coe_eq_coe.1 h,
      ConnectedComponents.surjective_coe⟩).symm.trans <|
    Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _))⟩,
    fun z => ⟨((Ψ.isEmbedding.comp (isEmbedding_prodMkRight (Ψ.symm z).1)).toHomeomorph.trans
      (Homeomorph.setCongr ?_)).symm⟩⟩
  rw [← hfib, ← hq.preimage_connectedComponent hconn z, connectedComponent_eq_singleton]
