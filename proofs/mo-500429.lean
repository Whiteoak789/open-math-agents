import OMAStatements.S_mo_500429
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_500429
open scoped DirectSum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := fun h => by
  classical
  let C (i : ℤ) : ModuleCat.{0} ℤ := if i = 1 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit
  have hs (i : ℤ) (hi : i ≠ 1) : Subsingleton (C i) := by dsimp [C]; rw [if_neg hi]; infer_instance
  obtain ⟨e⟩ := h ℤ C C 0 2
  let idx : {ij : ℤ × ℤ // ij.1 + ij.2 = 2} := ⟨(1, 1), by norm_num⟩
  let comp (ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 2}) := Ext (C ij.1.1) (C ij.1.2) 0
  let a : comp idx := Ext.mk₀ (𝟙 (C 1))
  have gz (x : GradedExt C C 0 2) : x = 0 := Ext.addEquiv₀.injective <| by
    rw [map_zero]; apply NatTrans.ext; funext i; rw [NatTrans.app_zero]
    apply ModuleCat.hom_ext; ext y
    by_cases hi : i.as = 1
    · exact (hs (i.as + 2) (by omega)).elim _ _
    · rw [show y = 0 from (hs i.as hi).elim _ _]; simp
  have hv : DirectSum.of comp idx a = 0 := by simpa using congrArg e (gz (e.symm (DirectSum.of comp idx a)))
  have ha : a = 0 := DirectSum.of_injective (β := comp) idx (hv.trans (map_zero _).symm)
  have h1 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := (Ext.mk₀_eq_zero_iff (𝟙 (C 1))).1 ha
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h1)
