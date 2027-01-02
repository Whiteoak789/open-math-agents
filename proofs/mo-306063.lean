import OMAStatements.S_mo_306063
/- References:
Pierre, Comment on Description of Shapiro lemma by cochain, 2018, https://mathoverflow.net/questions/306063
Amelia Livingston, Shapiro’s lemma for group cohomology, 2025, https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.html
Amelia Livingston, The standard and bar resolutions, 2022, https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/Resolution.html
-/

-- Problem: mo-306063 (statement written in this run, statements/mo-306063.lean)
-- Credit: @julianibarz

section

open CategoryTheory Rep Representation HomologicalComplex groupCohomology OMA.S_mo_306063

variable {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)

noncomputable def incT (n : ℕ) : Rep.free k S (Fin n → S) ⟶ res S.subtype (Rep.free k G (Fin n → G)) :=
  freeLift k S _ fun x => Finsupp.single (S.subtype ∘ x) (.single 1 1)

lemma incT_apply (n : ℕ) (x : Fin n → S) (s : S) (r : k) :
    (incT S n).hom (Finsupp.single x (.single s r)) = Finsupp.single (S.subtype ∘ x) (.single s.val r) := by
  simp [incT]

noncomputable abbrev resBar : ProjectiveResolution (Rep.trivial k S k) :=
  (resFunctor S.subtype).mapProjectiveResolution (barResolution k G)

noncomputable def inc : (barResolution k S).complex ⟶ (resBar S).complex where
  f n := incT S n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply free_ext
    intro x
    change ((barComplex k G).d (j + 1) j).hom ((incT S (j + 1)).hom _) =
      (incT S j).hom (((barComplex k S).d (j + 1) j).hom _)
    rw [barComplex.d_def, barComplex.d_def, incT_apply, Subgroup.coe_one, barComplex.d_single, barComplex.d_single,
      map_add, map_sum, incT_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [incT_apply, Subgroup.coe_one, Fin.comp_contractNth _ _ (map_mul S.subtype)]

lemma bar_aug {H : Type} [Group H] (x : Fin 0 → H) :
    ((barResolution k H).π.f 0).hom (Finsupp.single x (.single 1 1)) = (1 : k) := by
  change (standardComplex.ε k H).hom ((diagonalSuccIsoFree k H 0).inv.hom (Finsupp.single x (.single 1 1))) = _
  simp only [diagonalSuccIsoFree, Iso.trans_inv, Rep.hom_comp, IntertwiningMap.comp_apply]
  erw [leftRegularTensorTrivialIsoFree_symm_apply_single_single]
  refine (congrArg (standardComplex.ε k H).hom ((congrArg (linearizeMap (Action.diagonalSuccIsoTensorTrivial H 0).inv)
    (LinearizeMonoidal.μ_apply_single_single (k := k) (X := Action.leftRegular H) (Y := Action.trivial H (Fin 0 → H))
      (1 : H) x 1 1)).trans (linearizeMap_single _ _ _))).trans ?_
  simp [standardComplex.ε]

lemma inc_π : inc S ≫ (resBar S).π = (barResolution k S).π := by
  apply to_single_hom_ext
  apply free_ext
  intro x
  change ((barResolution k G).π.f 0).hom ((incT S 0).hom (Finsupp.single x (.single 1 1))) = _
  rw [incT_apply, Subgroup.coe_one]
  exact (bar_aug (S.subtype ∘ x)).trans (bar_aug x).symm

noncomputable abbrev yMap {K L : ChainComplex (Rep k S) ℕ} (f : K ⟶ L) :
    L.linearYonedaObj k A ⟶ K.linearYonedaObj k A :=
  (unopFunctor _ _).map ((((linearYoneda k _).obj A).rightOp.mapHomologicalComplex _).map f).op

noncomputable abbrev toRes :=
  inhomogeneousCochainsIso (coind S.subtype A) ≪≫ (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm

lemma coind_factor : cochainsMap S.subtype (evalOne S A) =
    ((toRes S A).hom ≫ yMap S A (inc S)) ≫ (inhomogeneousCochainsIso A).inv := by
  ext i c x
  change (c (S.subtype ∘ x)).1 1 =
    ((freeLift k G (coind S.subtype A) c).hom ((incT S i).hom (Finsupp.single x (.single 1 1)))).1 1
  simp [incT]

noncomputable def coindEquiv :=
  let e := (ProjectiveResolution.homotopyEquiv (barResolution k S) (resBar S)).copy
    (ProjectiveResolution.liftHomotopy (𝟙 _) _ (inc S)
      ((ProjectiveResolution.homotopyEquiv_hom_π _ _).trans (by simp)) ((inc_π S).trans (by simp)))
  let h := ((linearYoneda k _).obj A).rightOp.mapHomotopyEquiv e
  (((HomotopyEquiv.ofIso (toRes S A)).trans ⟨yMap S A e.hom, yMap S A e.inv, h.homotopyInvHomId.unop,
    h.homotopyHomInvId.unop⟩).trans (.ofIso (inhomogeneousCochainsIso A).symm)).copy
    (g := cochainsMap S.subtype (evalOne S A)) (.ofEq (coind_factor S A).symm)

lemma proj_apply (g : G) (a : A) :
    (projSubgroup S A).hom (IndV.mk S.subtype A.ρ g a) =
      open scoped Classical in
      if hg : g ∈ S then A.ρ ⟨g, hg⟩⁻¹ a else 0 := by
  classical
  by_cases hg : g ∈ S <;> simp [projSubgroup, hg]

open scoped Classical in
noncomputable def indEquiv [Finite G] :=
  ((HomotopyEquiv.ofIso ((cochainsFunctor k G).mapIso (indCoindIso A))).trans (coindEquiv S A)).copy
    (g := cochainsMap S.subtype (projSubgroup S A)) (.ofEq (by
      refine (cochainsMap_comp _ _ _ _).symm.trans (congrArg (cochainsMap _) ?_)
      ext g a
      change (A.indToCoind (IndV.mk _ _ g a)).1 1 = (projSubgroup S A).hom (IndV.mk _ _ g a)
      rw [proj_apply]
      by_cases hg : g ∈ S <;> simp [indToCoind, indToCoindAux, QuotientGroup.rightRel_apply, hg] <;> rfl))

theorem OMA.solution : type_of% @OMA.S_mo_306063.main := by
  intro k G _ _ S A
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ⟨⟨coindEquiv S A, rfl⟩⟩,
    fun i => ⟨?_, ((coindEquiv S A).toHomologyIso i).isIso_hom⟩, ?_⟩
  · have h : homologyMap (yMap S A (inc S)) i ≫ ((barResolution k S).isoExt i A).inv =
        ((resBar S).isoExt i A).inv := by
      have hd := (barResolution k S).isoLeftDerivedObj_hom_naturality (𝟙 _) (resBar S) (inc S)
        (by rw [← comp_f, inc_π]; exact (Category.comp_id _).symm) ((linearYoneda k _).obj A).rightOp i
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at hd
      have ho := congrArg Quiver.Hom.unop (homologyOp_hom_naturality (yMap S A (inc S)) i)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ho.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (congrArg Quiver.Hom.unop hd).symm)))
    refine (Iso.eq_comp_inv (groupCohomologyIso A i (resBar S))).2 ?_
    change homologyMap _ i ≫ (homologyMap (inhomogeneousCochainsIso A).hom i ≫ _) ≫ _ = homologyMap (toRes S A).hom i
    erw [Category.assoc, ← homologyMap_comp_assoc, (Iso.eq_comp_inv _).1 (coind_factor S A), homologyMap_comp_assoc,
      reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
  intro
  exact ⟨proj_apply S A, fun _ _ _ => rfl, ⟨⟨indEquiv S A, rfl⟩⟩,
    fun i => ((indEquiv S A).toHomologyIso i).isIso_hom⟩

end
