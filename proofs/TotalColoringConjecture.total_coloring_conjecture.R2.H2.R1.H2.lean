import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R2_H2_R1

open SimpleGraph

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H2_R1.H2 := by
  intro V _ _ G _ d hV hd _hreg
  haveI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
  have hpos : 0 < d + 2 := by
    obtain ⟨k, rfl⟩ := hd
    omega
  refine ⟨fun _ => ⟨0, hpos⟩, ?_, ?_, ?_⟩
  · intro u _ _
    exact isEmptyElim u
  · intro e _ _ _
    exact isEmptyElim e
  · intro v _ _
    exact isEmptyElim v
