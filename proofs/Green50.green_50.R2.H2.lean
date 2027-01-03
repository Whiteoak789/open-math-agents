import OMAReductions.R_Green50_green_50_R2

theorem OMA.solution : OMA.R_Green50_green_50_R2.H2 := by
  open scoped Pointwise in
  intro C A hA
  have hAu : A = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := hA
    rwa [Subsingleton.elim a x] at ha
  have h10u : (10 • A : Finset (𝔽₂ 0)) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := hA.nsmul (n := 10)
    rwa [Subsingleton.elim a x] at ha
  refine ⟨⊥, 0, ?_, ?_⟩
  · rw [h10u, Finset.coe_univ]
    exact Set.subset_univ _
  · rw [hAu]
    have hdens : ((Finset.univ : Finset (𝔽₂ 0)).dens : ℝ) = 1 := by
      simp [Finset.dens]
    rw [hdens, div_one, Real.logb_one, mul_zero, Nat.cast_zero, sub_zero]
    exact Nat.cast_nonneg _
