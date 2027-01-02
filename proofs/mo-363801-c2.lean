import OMAStatements.S_mo_363801_c2

open scoped Topology
open OMA.S_mo_363801_c2

theorem OMA.solution : type_of% @OMA.S_mo_363801_c2.main := by
  intro n k _ _ M T F V _ _ _ hcomp p hp hne
  rintro ⟨U, W, X, hUo, hpU, hW, hX, hVX, hMU⟩
  obtain ⟨-, hT1, hT2⟩ := hcomp p hp
  obtain ⟨hXp, -, hWp⟩ := hMU p ⟨hp, hpU⟩
  have hWd : DifferentiableAt ℝ W p :=
    (hW.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ X p :=
    (hX.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by simp)
  have hVeq : V =ᶠ[𝓝 p] fun q => W q (X q) :=
    Filter.eventually_of_mem (hUo.mem_nhds hpU) fun q hq => (hVX q hq).1
  have hWX : HasFDerivAt (fun q => W q (X q)) ((W p).comp (fderiv ℝ X p)) p := by
    have h := hWd.hasFDerivAt.clm_apply hXd.hasFDerivAt
    simpa [hXp] using h
  have hfV : fderiv ℝ V p = (W p).comp (fderiv ℝ X p) :=
    (hWX.congr_of_eventuallyEq hVeq).fderiv
  have hle : (fderiv ℝ V p).range ≤ F p := by
    rw [hfV, ← hWp]
    rintro _ ⟨v, rfl⟩
    exact ⟨fderiv ℝ X p v, rfl⟩
  apply hne
  apply le_antisymm _ hle
  intro y hy
  have htop : y ∈ T p ⊔ (fderiv ℝ V p).range := by
    rw [hT1.sup_eq_top]
    trivial
  obtain ⟨t, ht, r, hr, rfl⟩ := Submodule.mem_sup.mp htop
  have htm : t ∈ T p ⊓ F p := ⟨ht, by simpa using (F p).sub_mem hy (hle hr)⟩
  rw [hT2.inf_eq_bot] at htm
  have ht0 : t = 0 := htm
  simpa [ht0] using hr
