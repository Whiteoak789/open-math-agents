import OMAStatements.S_mo_495082

namespace OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {I D W : MorphismProperty C}

private theorem inflation_from_zero (E : IsQuillenExact I D) (X : C) :
    I (0 : (0 : C) ⟶ X) := by
  let := E.deflations_multiplicative
  let := E.inflations_respect_iso
  obtain ⟨K, k, hk, h, ⟨hkern⟩, _⟩ := E.deflation_has_pair (D.id_mem X)
  have hK : IsZero K := KernelFork.IsLimit.isZero_of_mono hkern
  exact (isZero_zero C).eq_of_src (hK.isoZero.inv ≫ k) 0 ▸ (I.cancel_left_of_respectsIso _ _).2 hk

variable [HasBinaryBiproducts C]

private theorem inflation_biprod_graph (E : IsQuillenExact I D)
    {A B X : C} {i : A ⟶ B} (hi : I i) (f : A ⟶ X) :
    I (biprod.lift i f) := by
  let := E.inflations_cobase_change
  let := E.inflations_multiplicative
  let := E.inflations_respect_iso
  have h : biprod.lift i f = (biprod.inl ≫ (Biprod.unipotentUpper f).hom) ≫ biprod.map i (𝟙 X) := by
    apply biprod.hom_ext <;> simp [Biprod.unipotentUpper]
  have hb : IsPushout i (biprod.inl : A ⟶ A ⊞ X) biprod.inl (biprod.map i (𝟙 X)) :=
    IsPushout.of_left (by simp [IsPushout.of_has_biproduct B X]) (by simp)
      (IsPushout.of_has_biproduct A X)
  rw [h]
  exact I.comp_mem _ _ ((I.cancel_right_of_respectsIso _ _).2
    (I.of_isPushout (IsPushout.of_has_biproduct A X) (inflation_from_zero E X)))
    (I.of_isPushout hb.flip hi)

/-- From a pushout of i and j, the pushout of i and the pair (i ≫ b, j) is B' ⊞ P. -/
private theorem graph_pushout {A B X P B' : C} {i : A ⟶ B} {j : A ⟶ X} {k : B ⟶ P} {l : X ⟶ P}
    (s : IsPushout i j k l) (b : B ⟶ B') :
    IsPushout i (biprod.lift (i ≫ b) j) (biprod.lift b k) (biprod.map (𝟙 B') l) := by
  refine IsPushout.mk' (by apply biprod.hom_ext <;> simp [s.w]) ?_ ?_
  · intro T x y h₁ h₂
    have h : biprod.inl ≫ x = biprod.inl ≫ y := by simpa using biprod.inl ≫= h₂
    refine biprod.hom_ext' _ _ h (s.hom_ext ?_ ?_)
    · simpa [biprod.lift_eq, h] using h₁
    · simpa using biprod.inr ≫= h₂
  · intro T y z hz
    have w : i ≫ (y - b ≫ biprod.inl ≫ z) = j ≫ biprod.inr ≫ z := by
      simp [Preadditive.comp_sub, hz, biprod.lift_eq]
    exact ⟨biprod.desc (biprod.inl ≫ z) (s.desc _ _ w), by simp [biprod.lift_desc],
      by apply biprod.hom_ext' <;> simp⟩

/-- With a fixed source, the induced map of pushouts is a retract of a cobase change of b along an
inflation. -/
private theorem weak_fixed (E : IsQuillenExact I D) (H : IsSchlichtingWeakEquivalence I D W)
    {A B X P B' P' : C} {i : A ⟶ B} {i' : A ⟶ B'} {j : A ⟶ X} {k : B ⟶ P} {l : X ⟶ P}
    {k' : B' ⟶ P'} {l' : X ⟶ P'} {b : B ⟶ B'} {p : P ⟶ P'}
    (s : IsPushout i j k l) (t : IsPushout i' j k' l') (hi' : I i') (hib : i ≫ b = i')
    (hkp : k ≫ p = b ≫ k') (hlp : l ≫ p = l') (hb : W b) : W p := by
  let := E.inflations_cobase_change
  let := H.retracts
  subst hib
  have s₁ := graph_pushout s b
  have s₂ := graph_pushout t (𝟙 B')
  rw [Category.comp_id] at s₂
  have sq : IsPushout b (biprod.lift b k) (biprod.lift (𝟙 B') k') (biprod.map (𝟙 B') p) :=
    IsPushout.of_left (h₂₁ := biprod.map (𝟙 B') l)
      (by convert s₂; apply biprod.hom_ext' <;> simp [reassoc_of% hlp])
      (by apply biprod.hom_ext <;> simp [hkp]) s₁
  exact W.of_retract ⟨Arrow.homMk' biprod.inr biprod.inr (by simp),
      Arrow.homMk' biprod.snd biprod.snd (by simp), by apply Arrow.hom_ext <;> simp⟩
    ((H.pushouts (I.of_isPushout s₁ (inflation_biprod_graph E hi' j))).of_isPushout sq.flip hb)

/-- Gluing: first cobase change along c, then along a, and finally compare with a fixed source. -/
private theorem schlichting_gluing (E : IsQuillenExact I D)
    (H : IsSchlichtingWeakEquivalence I D W) : Gluing I W := by
  intro A B X P A' B' X' P' i j k l i' j' k' l' a b c p s t hi hi' hib hjc hkp hlp ha hb hc
  let := E.inflations_cobase_change
  let := H.two_out_of_three
  obtain ⟨M, v, m, sM⟩ := E.pushout_exists a hi
  obtain ⟨N, n, l₁, sN⟩ := E.pushout_exists j' (I.of_isPushout sM.flip hi)
  have so : IsPushout i (j ≫ c) (v ≫ n) l₁ := hjc ▸ sM.paste_vert sN
  let w := sM.desc b i' hib
  have hw : W w := W.of_precomp v w ((H.pushouts hi).of_isPushout sM ha) (by simpa [w] using hb)
  let q := sN.desc (w ≫ k') l' (by simp [w, t.w])
  have h := W.comp_mem _ _ ((H.pushouts (I.of_isPushout s.flip hi)).of_isPushout (so.of_top' s) hc)
    (weak_fixed E H sN t hi' (sM.inr_desc ..) (sN.inl_desc ..)
      (sN.inr_desc _ _ (by simp [w, t.w]) : l₁ ≫ q = l') hw)
  convert h
  apply s.hom_ext
  · simp [w, hkp]
  · simp [hlp]

end OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits OMA.S_mo_495082

theorem OMA.solution : type_of% @OMA.S_mo_495082.main := by
  intro C _ _ _ _ I D W E H
  let := E.inflations_multiplicative
  let := E.inflations_respect_iso
  let := H.identities
  let := H.respects_iso
  let := H.two_out_of_three
  have hW : W.IsMultiplicative := by constructor
  exact ⟨E.inflations_multiplicative, I.isomorphisms_le_of_containsIdentities,
    inflation_from_zero E, E.pushout_exists, E.inflations_cobase_change,
    hW, W.isomorphisms_le_of_containsIdentities, schlichting_gluing E H⟩
