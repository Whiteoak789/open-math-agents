import OMAStatements.S_mo_434865

-- Problem: mo-434865
-- Credit: @apullin

open CategoryTheory CategoryTheory.Sheaf Opposite CategoryTheory.Functor
universe u

namespace CanonicalDescent
variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [J.Subcanonical]

-- Restricting the presheaf represented by F recovers its original sections.
def restrictIso (F : Sheaf J (Type u)) :
    J.yoneda.op ⋙ yoneda.obj F ≅ F.obj :=
  NatIso.ofComponents (fun X => (J.yonedaEquiv (X := X.unop) (F := F)).toIso) (by
    intro X Y f
    ext p
    exact (J.yonedaEquiv_naturality' p f).symm)

lemma restrict_ext {P : (Sheaf J (Type u))ᵒᵖ ⥤ Type u} {G : Sheaf J (Type u)}
    {a b : P ⟶ yoneda.obj G} (h : whiskerLeft J.yoneda.op a = whiskerLeft J.yoneda.op b) :
    a = b := by
  ext X x
  apply J.hom_ext_yoneda
  intro c p
  change (yoneda.obj G).map p.op (a.app X x) = (yoneda.obj G).map p.op (b.app X x)
  rw [← a.naturality_apply, ← b.naturality_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op c)) _

lemma restrict_full {F G : Sheaf J (Type u)}
    (a : J.yoneda.op ⋙ yoneda.obj F ⟶ J.yoneda.op ⋙ yoneda.obj G) :
    ∃ b : yoneda.obj F ⟶ yoneda.obj G, whiskerLeft J.yoneda.op b = a := by
  let f : F ⟶ G := ⟨(restrictIso J F).inv ≫ a ≫ (restrictIso J G).hom⟩
  refine ⟨yoneda.map f, ?_⟩
  ext X p
  change p ≫ f = a.app X p
  apply J.yonedaEquiv.injective
  rw [J.yonedaEquiv_comp]
  change J.yonedaEquiv (a.app X (J.yonedaEquiv.symm (J.yonedaEquiv p))) = _
  rw [Equiv.symm_apply_apply]

-- Local factorization makes the restricted sieve inclusion locally bijective.
lemma localW {F : Sheaf J (Type u)} (S : Sieve F)
    (h : ∀ (c : C) (p : J.yoneda.obj c ⟶ F),
      (S.pullback p).functorPullback J.yoneda ∈ J c) :
    J.W (whiskerLeft J.yoneda.op S.functorInclusion) := by
  haveI : Presheaf.IsLocallySurjective J (whiskerLeft J.yoneda.op S.functorInclusion) := by
    constructor
    intro X p
    refine J.superset_covering ?_ (h X p)
    intro Y f hf
    exact ⟨⟨J.yoneda.map f ≫ p, hf⟩, rfl⟩
  haveI : Presheaf.IsLocallyInjective J (whiskerLeft J.yoneda.op S.functorInclusion) :=
    Presheaf.isLocallyInjective_of_injective _ _ (fun _ _ _ e => Subtype.ext e)
  exact J.W_of_isLocallyBijective _

lemma canonical_of_local {F : Sheaf J (Type u)} (S : Sieve F)
    (h : ∀ (c : C) (p : J.yoneda.obj c ⟶ F),
      (S.pullback p).functorPullback J.yoneda ∈ J c) :
    S ∈ canonicalTopology (Sheaf J (Type u)) F := by
  apply mem_finestTopology_of_forall_isSheafFor
  rintro _ ⟨G, rfl⟩ Y f
  have hw := localW J (S.pullback f) (by
    intro c p
    rw [← Sieve.pullback_comp]
    exact h c _)
  -- Extend on C, where the restricted target is a J-sheaf, then lift back.
  have hb := hw _ ((Presheaf.isSheaf_of_iso_iff (restrictIso J G)).mpr G.property)
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
  intro a
  obtain ⟨b, hb'⟩ := hb.surjective (whiskerLeft J.yoneda.op a)
  obtain ⟨g, hg⟩ := restrict_full J b
  refine ⟨g, restrict_ext J ?_, ?_⟩
  · rw [whiskerLeft_comp, hg]
    exact hb'
  · intro g' e
    apply restrict_ext J
    rw [hg]
    apply hb.injective
    change whiskerLeft J.yoneda.op (S.pullback f).functorInclusion ≫ _ = _
    rw [← whiskerLeft_comp, e]
    exact hb'.symm

lemma covers (F : Sheaf J (Type u)) (S : Sieve F)
    (h : ∀ (c : C) (p : J.yoneda.obj c ⟶ F), S p) :
    S ∈ canonicalTopology (Sheaf J (Type u)) F := by
  apply canonical_of_local J
  intro c p
  refine J.superset_covering ?_ (J.top_mem c)
  intro d g _
  exact h d (J.yoneda.map g ≫ p)

lemma preserves : CoverPreserving J (canonicalTopology (Sheaf J (Type u))) J.yoneda where
  cover_preserve := by
    intro X S hS
    apply canonical_of_local J
    intro c p
    obtain ⟨g, rfl⟩ := J.yoneda.map_surjective p
    rw [Sieve.functorPullback_pullback, Sieve.functorPullback_functorPushforward_eq]
    exact J.pullback_stable g hS

lemma equivalence :
    (canonicalTopology (Sheaf J (Type u))).yoneda.IsEquivalence := by
  let K := canonicalTopology (Sheaf J (Type u))
  haveI : J.yoneda.IsCoverDense K :=
    ⟨fun F => covers J F _ (fun _ p => Presieve.in_coverByImage J.yoneda p)⟩
  haveI : J.yoneda.IsContinuous J K :=
    IsCoverDense.isContinuous J K J.yoneda (preserves J)
  refine ⟨inferInstance, inferInstance, ⟨?_⟩⟩
  intro P
  let F : Sheaf J (Type u) := ⟨_, J.yoneda.op_comp_isSheaf J K P⟩
  refine ⟨F, ⟨?_⟩⟩
  -- The two canonical sheaves agree on the cover-dense image of C.
  apply IsCoverDense.Types.sheafIso (G := J.yoneda)
  exact restrictIso J F

end CanonicalDescent

open CanonicalDescent

theorem OMA.solution : type_of% @OMA.S_mo_434865.main := by
  intro C _ J _
  refine ⟨equivalence J, fun _ _ h => (preserves J).cover_preserve h, ?_⟩
  intro F
  apply covers J F
  intro c p
  obtain ⟨x, rfl⟩ := J.yonedaEquiv.symm.surjective p
  exact Sieve.ofArrows_mk (fun p : Σ d : C, F.obj.obj (op d) => J.yoneda.obj p.1)
    (fun p => J.yonedaEquiv.symm p.2) ⟨c, x⟩

