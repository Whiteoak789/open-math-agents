import OMAReductions.R_Mathoverflow34145_rectangles_cover_unit_square_R3

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R3.H2 := by
  intro r hdim
  exact ⟨⟨r, fun n => (hdim n).1, fun n => (hdim n).2⟩, fun _ => rfl⟩
