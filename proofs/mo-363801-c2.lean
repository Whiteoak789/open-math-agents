import OMAStatements.S_mo_363801_c2

open OMA.S_mo_363801_c2
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_363801_c2.main := by
  intro n k hk hkn M T F V hRegular hV hVzero hCompl p hp hne
  rintro ⟨U, W, X, hU, hpU, hW, hX, hfactor, hXW⟩
  obtain ⟨hXzero, _, hWrange⟩ := hXW p ⟨hp, hpU⟩
  have hUp := hU.mem_nhds hpU
  have hWd := (hW.differentiableOn (by simp)).differentiableAt hUp
  have hXd := (hX.differentiableOn (by simp)).differentiableAt hUp
  have heq : V =ᶠ[𝓝 p] (fun q => W q (X q)) :=
    Filter.mem_of_superset hUp fun q hq => (hfactor q hq).1
  have hD := ((hWd.hasFDerivAt.clm_apply hXd.hasFDerivAt).congr_of_eventuallyEq heq).fderiv
  have hrange : (fderiv ℝ V p).range ≤ F p := by
    rw [← hWrange]
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    refine LinearMap.mem_range.mpr ⟨fderiv ℝ X p v, ?_⟩
    change W p (fderiv ℝ X p v) = fderiv ℝ V p v
    rw [hD]
    simp [hXzero]
  have hdimV := Submodule.finrank_add_eq_of_isCompl (hCompl p hp).2.1
  have hdimF := Submodule.finrank_add_eq_of_isCompl (hCompl p hp).2.2
  exact hne (Submodule.eq_of_le_of_finrank_le hrange (by omega)).symm
