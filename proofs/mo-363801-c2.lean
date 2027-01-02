import OMAStatements.S_mo_363801_c2

open OMA.S_mo_363801_c2

theorem OMA.solution : type_of% @OMA.S_mo_363801_c2.main := by
  intro n k _ _ M T F V _ _ _ hT p hpM hne ⟨U, W, X, hUopen, hpU, hW, hX, hVWX, hMX⟩
  obtain ⟨_, hcomplV, hcomplF⟩ := hT p hpM
  obtain ⟨hpX0, -, hWrange⟩ := hMX p ⟨hpM, hpU⟩
  have hU_nhds : U ∈ nhds p := hUopen.mem_nhds hpU
  have hW_diff : DifferentiableAt ℝ W p :=
    (hW.differentiableOn (by simp) p hpU).differentiableAt hU_nhds
  have hX_diff : DifferentiableAt ℝ X p :=
    (hX.differentiableOn (by simp) p hpU).differentiableAt hU_nhds
  have h_deriv : HasFDerivAt (fun q => W q (X q))
      ((W p).comp (fderiv ℝ X p)) p := by
    have h1 := hW_diff.hasFDerivAt.clm_apply hX_diff.hasFDerivAt
    simpa [hpX0] using h1
  have h_eq_ev : (fun q => W q (X q)) =ᶠ[nhds p] V :=
    Filter.eventually_of_mem hU_nhds fun q hq => (hVWX q hq).1.symm
  have h_fderiv : fderiv ℝ V p = (W p).comp (fderiv ℝ X p) :=
    (h_deriv.congr_of_eventuallyEq h_eq_ev.symm).fderiv
  have h_range_le : (fderiv ℝ V p).range ≤ F p := by
    rw [h_fderiv, ← hWrange]
    rintro y ⟨v, rfl⟩
    exact ⟨fderiv ℝ X p v, rfl⟩
  have h_finrank : Module.finrank ℝ (fderiv ℝ V p).range =
      Module.finrank ℝ (F p) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcomplV
    have h2 := Submodule.finrank_add_eq_of_isCompl hcomplF
    omega
  exact hne (Submodule.eq_of_le_of_finrank_eq h_range_le h_finrank).symm
