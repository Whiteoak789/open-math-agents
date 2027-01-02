import OMAReductions.R_mo_363904_R1_H2_R1

-- Step mo-363904.R1.H2.R1.H1: hypothesis H1 of reduction mo-363904.R1.H2.R1
-- Credit: @PythonProgrammer77

namespace MO363904R1H2R1H1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-! ### Step 1: Ring-theoretic pushout on each affine chart -/

private noncomputable def zmodRingHom {r : ℕ} (hr : r.Prime) {S : Type} [CommRing S]
    (hrS : (r : S) = 0) : ZMod r →+* S := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hmod : ∀ n : ℕ, ((n % r : ℕ) : S) = (n : S) := by
    intro n
    have hdiv := Nat.div_add_mod n r
    have hcast : ((r * (n / r) + n % r : ℕ) : S) = (n : S) :=
      congrArg (Nat.cast : ℕ → S) hdiv
    push_cast at hcast
    rw [hrS, zero_mul, zero_add] at hcast
    exact hcast
  haveI : Fact (1 < r) := ⟨hr.one_lt⟩
  refine
    { toFun := fun x => (x.val : S)
      map_one' := by simp [ZMod.val_one]
      map_mul' := fun x y => by
        rw [ZMod.val_mul, hmod, Nat.cast_mul]
      map_zero' := by simp
      map_add' := fun x y => by
        rw [ZMod.val_add, hmod, Nat.cast_add] }

private lemma ring_chart_isPushout {r : ℕ} (hr : r.Prime)
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (hsurj : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {(r : R)}) :
    ∃ ψ : ZMod r →+* S,
      IsPushout (CommRingCat.ofHom (Int.castRingHom R))
        (CommRingCat.ofHom (Int.castRingHom (ZMod r)))
        (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) := by
  have hr_mem : (r : R) ∈ RingHom.ker φ := by
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hrS : (r : S) = 0 := by
    have h := RingHom.mem_ker.mp hr_mem
    rwa [map_natCast] at h
  let ψ : ZMod r →+* S := zmodRingHom hr hrS
  refine ⟨ψ, ?_⟩
  have hcomm :
      CommRingCat.ofHom (Int.castRingHom R) ≫ CommRingCat.ofHom φ =
        CommRingCat.ofHom (Int.castRingHom (ZMod r)) ≫ CommRingCat.ofHom ψ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext_int
  let desc : ∀ s : PushoutCocone (CommRingCat.ofHom (Int.castRingHom R))
      (CommRingCat.ofHom (Int.castRingHom (ZMod r))), CommRingCat.of S ⟶ s.pt := fun s =>
    have hker_le : RingHom.ker φ ≤ RingHom.ker s.inl.hom := by
      rw [hker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        map_natCast, ← map_natCast s.inr.hom r, ZMod.natCast_self, map_zero]
    let eQ : (R ⧸ RingHom.ker φ) ≃+* S := RingHom.quotientKerEquivOfSurjective hsurj
    let liftR : (R ⧸ RingHom.ker φ) →+* s.pt := Ideal.Quotient.lift (RingHom.ker φ) s.inl.hom
      (fun a ha => RingHom.mem_ker.mp (hker_le ha))
    CommRingCat.ofHom (liftR.comp eQ.symm.toRingHom)
  have hdesc_apply : ∀ s a, (desc s).hom (φ a) = s.inl.hom a := by
    intro s a
    have hmk : (RingHom.quotientKerEquivOfSurjective hsurj).symm (φ a) =
        Ideal.Quotient.mk (RingHom.ker φ) a := by
      apply (RingHom.quotientKerEquivOfSurjective hsurj).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    dsimp only [desc, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    erw [hmk]
    rfl
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm desc ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    ext a
    exact hdesc_apply s a
  · intro s
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have hcomp :
        (CommRingCat.ofHom (Int.castRingHom (ZMod r)) ≫ CommRingCat.ofHom ψ ≫ desc s) =
        (CommRingCat.ofHom (Int.castRingHom (ZMod r)) ≫ s.inr) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext_int
    have hk := congrArg (fun f : CommRingCat.of ℤ ⟶ s.pt => f.hom k) hcomp
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom] at hk ⊢
    exact hk
  · intro s m hm _
    apply CommRingCat.hom_ext
    ext y
    obtain ⟨a, rfl⟩ := hsurj y
    have h1 := congrArg (fun f : CommRingCat.of R ⟶ s.pt => f.hom a) hm
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom] at h1
    rw [h1, hdesc_apply s a]

/-! ### Step 2: Monomorphism of `Spec (ZMod r) ⟶ Spec ℤ` -/

private lemma mono_spec_zmod (r : ℕ) :
    Mono (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod r)))) := by
  have : Epi (CommRingCat.ofHom (Int.castRingHom (ZMod r))) :=
    ConcreteCategory.epi_of_surjective _ ZMod.intCast_surjective
  exact Scheme.Spec.map_mono (CommRingCat.ofHom (Int.castRingHom (ZMod r))).op

/-! ### Step 3: Main gluing proof -/

theorem solve : OMA.R_mo_363904_R1_H2_R1.H1 := by
  intro r hr A _ 𝒜 _ _ e B _ ℬ _ π hirr hchart
  let g : Proj 𝒜 ⟶ Spec (CommRingCat.of ℤ) :=
    Proj.toSpecZero 𝒜 ≫ Spec.map e.toCommRingCatIso.hom
  let q : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod r) :=
    CommRingCat.ofHom (Int.castRingHom (ZMod r))
  let f : Spec (CommRingCat.of (ZMod r)) ⟶ Spec (CommRingCat.of ℤ) := Spec.map q
  let m : Proj ℬ ⟶ Proj 𝒜 := Proj.map π hirr
  have : Mono f := mono_spec_zmod r
  let 𝒰A := (Proj.affineOpenCover 𝒜).openCover
  let 𝒰B := (Proj.mapAffineOpenCover π hirr).openCover
  have hchart_pb : ∀ s : (Proj.affineOpenCover 𝒜).I₀,
      ∃ h_s : Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (π s.2))) ⟶
        Spec (CommRingCat.of (ZMod r)),
        IsPullback (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map π (s.2 : A))))
          h_s (𝒰A.f s ≫ g) f := by
    intro s
    obtain ⟨hsurj, hker⟩ := hchart s.1.1 s.2.1 s.1.2 s.2.2
    obtain ⟨ψ, hpush⟩ := ring_chart_isPushout hr (HomogeneousLocalization.Away.map π (s.2 : A))
      hsurj hker
    refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
    have hbase : 𝒰A.f s ≫ g =
        Spec.map (CommRingCat.ofHom (Int.castRingHom (HomogeneousLocalization.Away 𝒜 (s.2 : A)))) := by
      refine (Proj.awayι_toSpecZero_assoc 𝒜 s.2.1 s.2.2 s.1.2 (Spec.map e.toCommRingCatIso.hom)).trans ?_
      refine (Spec.map_comp _ _).symm.trans ?_
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext_int
    exact hbase.symm ▸ isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  choose h_s h_pb using hchart_pb
  have h_s_comp (s : (Proj.affineOpenCover 𝒜).I₀) : h_s s ≫ f = 𝒰B.f s ≫ (m ≫ g) :=
    (h_pb s).w.symm.trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ g) (Proj.awayι_comp_map π hirr s.1.2 s.2.1 s.2.2).symm).trans
        (Category.assoc _ _ _)
  have hcompat : ∀ s t : 𝒰B.I₀,
      pullback.fst (𝒰B.f s) (𝒰B.f t) ≫ h_s s = pullback.snd (𝒰B.f s) (𝒰B.f t) ≫ h_s t := by
    intro (s : (Proj.affineOpenCover 𝒜).I₀) (t : (Proj.affineOpenCover 𝒜).I₀)
    exact (cancel_mono f).mp <|
      (Category.assoc _ _ _).trans <|
      (congrArg (pullback.fst (𝒰B.f s) (𝒰B.f t) ≫ ·) (h_s_comp s)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (m ≫ g)) (pullback.condition (f := 𝒰B.f s) (g := 𝒰B.f t))).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (pullback.snd (𝒰B.f s) (𝒰B.f t) ≫ ·) (h_s_comp t).symm).trans
        (Category.assoc _ _ _).symm
  let h : Proj ℬ ⟶ Spec (CommRingCat.of (ZMod r)) := 𝒰B.glueMorphisms h_s hcompat
  have h_chart (s : (Proj.affineOpenCover 𝒜).I₀) : 𝒰B.f s ≫ h = h_s s :=
    𝒰B.ι_glueMorphisms h_s hcompat s
  have hw : m ≫ g = h ≫ f := by
    refine 𝒰B.hom_ext _ _ fun (s : (Proj.affineOpenCover 𝒜).I₀) => ?_
    exact (h_s_comp s).symm.trans
      ((congrArg (· ≫ f) (h_chart s).symm).trans (Category.assoc _ _ _))
  let Φ : Proj ℬ ⟶ pullback g f := pullback.lift m h hw
  have hΦ_fst : Φ ≫ pullback.fst g f = m := pullback.lift_fst m h hw
  have hΦ_snd : Φ ≫ pullback.snd g f = h := pullback.lift_snd m h hw
  have hIsoΦ : IsIso Φ := by
    let 𝒰P : (pullback g f).OpenCover := 𝒰A.pullback₁ (pullback.fst g f)
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰P]
    intro (s : (Proj.affineOpenCover 𝒜).I₀)
    rw [MorphismProperty.isomorphisms.iff]
    -- Chart pullback square for m : Proj ℬ ⟶ Proj 𝒜
    have hm_pb : IsPullback
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map π (s.2 : A))))
        (𝒰B.f s) (𝒰A.f s) m := by
      refine @IsOpenImmersion.isPullback _ _ _ _
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map π (s.2 : A))))
        (𝒰B.f s) (𝒰A.f s) m (𝒰B.map_prop s) (𝒰A.map_prop s) ?_ ?_
      · exact Proj.awayι_comp_map π hirr s.1.2 s.2.1 s.2.2
      · have hA : @Scheme.Hom.opensRange _ _ (𝒰A.f s) (𝒰A.map_prop s) = Proj.basicOpen 𝒜 s.2.1 :=
          Proj.opensRange_awayι 𝒜 s.2.1 s.2.2 s.1.2
        have hB : @Scheme.Hom.opensRange _ _ (𝒰B.f s) (𝒰B.map_prop s) = Proj.basicOpen ℬ (π s.2.1) :=
          Proj.opensRange_awayι ℬ (π s.2.1) (π.2 s.2.2) s.1.2
        exact (congrArg (m ⁻¹ᵁ ·) hA).trans ((Proj.map_preimage_basicOpen π hirr s.2.1).trans hB.symm)
    -- Chart pullback square for pullback.fst g f : pullback g f ⟶ Proj 𝒜
    have hp_pb : IsPullback (pullback.snd (pullback.fst g f) (𝒰A.f s))
        (𝒰P.f s) (𝒰A.f s) (pullback.fst g f) :=
      (IsPullback.of_hasPullback (pullback.fst g f) (𝒰A.f s)).flip
    -- Outer square for P_s = pullback (pullback.fst g f) (𝒰A.f s) over Spec ℤ
    have hPs_pb : IsPullback (pullback.snd (pullback.fst g f) (𝒰A.f s))
        (𝒰P.f s ≫ pullback.snd g f) (𝒰A.f s ≫ g) f :=
      hp_pb.paste_vert (IsPullback.of_hasPullback g f)
    -- Unique isomorphism θ : Spec (Away ℬ (π s)) ≅ P_s
    let θ : Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (π s.2))) ≅ 𝒰P.X s :=
      IsPullback.isoIsPullback _ _ (h_pb s) hPs_pb
    have hθ_fst : θ.hom ≫ pullback.snd (pullback.fst g f) (𝒰A.f s) =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map π (s.2 : A))) :=
      IsPullback.isoIsPullback_hom_fst _ _ (h_pb s) hPs_pb
    have hθ_snd : θ.hom ≫ (𝒰P.f s ≫ pullback.snd g f) = h_s s :=
      IsPullback.isoIsPullback_hom_snd _ _ (h_pb s) hPs_pb
    have hsq : θ.hom ≫ 𝒰P.f s = 𝒰B.f s ≫ Φ := by
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (θ.hom ≫ ·) (pullback.condition (f := pullback.fst g f) (g := 𝒰A.f s))).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ 𝒰A.f s) hθ_fst).trans <|
          (Proj.awayι_comp_map π hirr s.1.2 s.2.1 s.2.2).symm.trans <|
          (congrArg (𝒰B.f s ≫ ·) hΦ_fst.symm).trans (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans <|
          hθ_snd.trans <|
          (h_chart s).symm.trans <|
          (congrArg (𝒰B.f s ≫ ·) hΦ_snd.symm).trans (Category.assoc _ _ _).symm
    have hΦ_chart_pb : IsPullback θ.hom (𝒰B.f s) (𝒰P.f s) Φ := by
      refine IsPullback.of_right ?_ hsq hp_pb
      rw [hθ_fst, hΦ_fst]
      exact hm_pb
    -- Therefore 𝒰P.pullbackHom Φ s (= pullback.snd Φ (𝒰P.f s)) equals ePull.inv ≫ θ.hom, hence is an iso
    let ePull : Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (π s.2))) ≅
        pullback Φ (𝒰P.f s) :=
      hΦ_chart_pb.flip.isoPullback
    have hfac : ePull.hom ≫ 𝒰P.pullbackHom Φ s = θ.hom := by
      change ePull.hom ≫ pullback.snd Φ (𝒰P.f s) = θ.hom
      exact IsPullback.isoPullback_hom_snd _
    have heq : 𝒰P.pullbackHom Φ s = (ePull.symm ≪≫ θ).hom := by
      change pullback.snd Φ (𝒰P.f s) = ePull.inv ≫ θ.hom
      rw [← hfac]
      change pullback.snd Φ (𝒰P.f s) = ePull.inv ≫ ePull.hom ≫ pullback.snd Φ (𝒰P.f s)
      rw [Iso.inv_hom_id_assoc]
    rw [heq]
    exact Iso.isIso_hom (ePull.symm ≪≫ θ)
  exact ⟨(asIso Φ).symm⟩

end MO363904R1H2R1H1

theorem OMA.solution : OMA.R_mo_363904_R1_H2_R1.H1 :=
  MO363904R1H2R1H1.solve
