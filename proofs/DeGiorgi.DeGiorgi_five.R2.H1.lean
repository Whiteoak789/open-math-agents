import OMAReductions.R_DeGiorgi_DeGiorgi_five_R2

-- Step DeGiorgi.DeGiorgi_five.R2.H1: hypothesis H1 of reduction DeGiorgi.DeGiorgi_five.R2
-- Credit: @CainMinami

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_five_R2.H1 := by
  intro u a ⟨hu_sol, hu_deriv⟩
  refine ⟨⟨hu_sol.regular.comp (contDiff_id.add contDiff_const), ?_, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hu_sol.bounded
    exact ⟨C, fun x => hC (x + a)⟩
  · intro x
    have hΔ : Laplacian.laplacian (fun z => u (z + a)) x = Laplacian.laplacian u (x + a) := by
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        iteratedFDeriv_comp_add_right]
    rw [hΔ]
    exact hu_sol.solution (x + a)
  · intro x
    simpa [lineDeriv, add_right_comm] using hu_deriv (x + a)
