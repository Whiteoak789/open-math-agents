import OMAStatements.S_mo_43471

-- Problem: mo-43471
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_43471.main := by
  intro C D _ _ F _ _ X Y f
  exact ⟨fun _ => isIso_of_reflects_iso f F, F.mono_of_mono_map, F.epi_of_epi_map⟩
