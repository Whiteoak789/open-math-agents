import OMAStatements.S_mo_348596

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory DerivedCategory.TStructure

private noncomputable def cmpIso {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (X : DerivedCategory A) (i : ℤ) :
    (homologyFunctor B i).obj (F.mapDerivedCategory.obj X) ≅ F.obj ((homologyFunctor A i).obj X) :=
  let K := Q.objPreimage X; let e := Q.objObjPreimageIso X
  (homologyFunctor B i).mapIso (F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app K) ≪≫
    (homologyFunctorFactors B i).app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≪≫
    (K.sc i).mapHomologyIso F ≪≫ F.mapIso ((homologyFunctorFactors A i).symm.app K ≪≫ (homologyFunctor A i).mapIso e)

theorem OMA.solution : type_of% @OMA.S_mo_348596.main := by
  intro A B _ _ _ _ _ _ F _ _ _ _ G P
  refine ⟨fun hG => ?_, fun ⟨_, ⟨e⟩⟩ => Functor.Full.of_iso e⟩
  have detect (X : Bounded A) (h : IsZero (G.obj X)) : IsZero X := by
    have hz (i : ℤ) : IsZero ((homologyFunctor A i).obj X.obj) := by
      have hh : IsZero (F.obj ((homologyFunctor A i).obj X.obj)) :=
        ((homologyFunctor B i).map_isZero h).of_iso (cmpIso F X.obj i).symm
      exact (IsZero.iff_id_eq_zero _).2 (F.map_injective (hh.eq_of_src _ _))
    have : X.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ => hz i
    have : X.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ => hz i
    exact IsZero.of_full_of_faithful_of_isZero Bounded.ι X (t.isZero X.obj 0 1)
  have reflect {X Y : Bounded A} (f : X ⟶ Y) (hf : IsIso (G.map f)) : IsIso f := by
    obtain ⟨Z, _, _, H⟩ := distinguished_cocone_triangle f
    exact (Triangle.isZero₃_iff_isIso₁ _ H).1 (detect Z (Triangle.isZero₃_of_isIso₁ _ (G.map_distinguished _ H) hf))
  have hf : G.Faithful := ⟨fun {X Y} f g h => sub_eq_zero.1 <| by
    obtain ⟨Z, k, _, H⟩ := distinguished_cocone_triangle (f - g)
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (G.map_distinguished _ H) (𝟙 (G.obj Y))
      (by change G.map (f - g) ≫ 𝟙 _ = 0; rw [G.map_sub, h, sub_self, zero_comp])
    change 𝟙 (G.obj Y) = G.map k ≫ r at hr
    obtain ⟨s, hs⟩ := G.map_surjective (X := Z) (Y := Y) r
    have : IsIso (k ≫ s) := reflect _ (by rw [G.map_comp, hs, ← hr]; infer_instance)
    have hfg : (f - g) ≫ k = 0 := comp_distTriang_mor_zero₁₂ _ H
    rw [← cancel_mono (k ≫ s), ← Category.assoc, hfg, zero_comp, zero_comp]⟩
  have lands (X : Bounded A) : P (G.obj X) :=
    ⟨let ⟨⟨a, _⟩, ⟨b, _⟩⟩ := X.2
     ⟨⟨a, (DerivedCategory.isGE_iff _ _).2 fun i hi => (F.map_isZero (X.obj.isZero_of_isGE a i hi)).of_iso (cmpIso F X.obj i)⟩,
      ⟨b, (DerivedCategory.isLE_iff _ _).2 fun i hi => (F.map_isZero (X.obj.isZero_of_isLE b i hi)).of_iso (cmpIso F X.obj i)⟩⟩,
     fun i => ⟨_, ⟨(cmpIso F X.obj i).symm⟩⟩⟩
  have pure (Q : ObjectProperty (DerivedCategory B)) [Q.IsClosedUnderIsomorphisms] (X : DerivedCategory B) (i : ℤ) [X.IsGE i] [X.IsLE i]
      (h : Q ((singleFunctor B i).obj ((homologyFunctor B i).obj X))) : Q X := by
    obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE i
    exact Q.prop_of_iso ((singleFunctor B i).mapIso ((homologyFunctor B i).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso B i).app Y) ≪≫ e.symm) h
  have imem (Q : ObjectProperty (DerivedCategory B)) [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (a : ℤ) (n : ℕ)
      (X : DerivedCategory B) (ha : X.IsGE a) (hb : X.IsLE (a + n))
      (h : ∀ i : ℤ, a ≤ i → i ≤ a + n → Q ((singleFunctor B i).obj ((homologyFunctor B i).obj X))) : Q X := by
    induction n generalizing X with
    | zero => simp only [Nat.cast_zero, add_zero] at hb h; exact pure Q X a (h a le_rfl le_rfl)
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hb h
      let b : ℤ := a + n
      obtain ⟨L, R, hl, hr, f, g, _, H⟩ := t.exists_triangle X b (b + 1) rfl
      have hL : L.IsLE b := ⟨hl⟩; have hR : R.IsGE (b + 1) := ⟨hr⟩
      have low i (hi : i ≤ b) : IsIso ((homologyFunctor B i).map f) :=
        have : Mono ((homologyFunctor B i).map f) := (HomologySequence.mono_homologyMap_mor₁_iff _ H (i - 1) i (by omega)).2 ((R.isZero_of_isGE (b + 1) (i - 1) (by omega)).eq_of_src _ _)
        have : Epi ((homologyFunctor B i).map f) := (HomologySequence.epi_homologyMap_mor₁_iff _ H i).2 ((R.isZero_of_isGE (b + 1) i (by omega)).eq_of_tgt _ _)
        isIso_of_mono_of_epi _
      have high i (hi : b < i) : IsIso ((homologyFunctor B i).map g) :=
        have : Mono ((homologyFunctor B i).map g) := (HomologySequence.mono_homologyMap_mor₂_iff _ H i).2 ((L.isZero_of_isLE b i hi).eq_of_src _ _)
        have : Epi ((homologyFunctor B i).map g) := (HomologySequence.epi_homologyMap_mor₂_iff _ H i (i + 1) rfl).2 ((L.isZero_of_isLE b (i + 1) (by omega)).eq_of_tgt _ _)
        isIso_of_mono_of_epi _
      have hLa : L.IsGE a := (DerivedCategory.isGE_iff _ _).2 fun i hi =>
        have := low i (by omega); (X.isZero_of_isGE a i hi).of_iso (asIso ((homologyFunctor B i).map f))
      have hRb : R.IsLE (b + 1) := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
        have := high i (by omega); (X.isZero_of_isLE (b + 1) i hi).of_iso (asIso ((homologyFunctor B i).map g)).symm
      refine Q.ext_of_isTriangulatedClosed₂ _ H (ih L hLa hL fun i hai hib => by
        have := low i hib; exact Q.prop_of_iso ((singleFunctor B i).mapIso (asIso ((homologyFunctor B i).map f)).symm) (h i hai (by omega)))
        (pure Q R (b + 1) (by have := high (b + 1) (by omega); exact Q.prop_of_iso ((singleFunctor B (b + 1)).mapIso (asIso ((homologyFunctor B (b + 1)).map g))) (h (b + 1) (by omega) le_rfl)))
  have hs : (P.lift G lands).EssSurj := ⟨fun Y => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Y.2.1
    obtain ⟨X, ⟨e⟩⟩ : G.essImage Y.obj := imem G.essImage a (b - a).toNat Y.obj ha (t.isLE_of_le Y.obj b _ (by omega)) fun i _ _ => by
      obtain ⟨Z, ⟨e⟩⟩ := Y.2.2 i
      exact ⟨⟨(singleFunctor A i).obj Z, ⟨⟨i, inferInstance⟩, ⟨i, inferInstance⟩⟩⟩, ⟨(F.mapDerivedCategorySingleFunctor i).app Z ≪≫ (singleFunctor B i).mapIso e⟩⟩
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  have : (P.lift G lands).IsEquivalence := {}
  exact ⟨(P.lift G lands).asEquivalence, ⟨P.liftCompιIso G lands⟩⟩
