import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R3

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R3.H2 := by
  intro f hlt m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt m n h
  · rw [Set.inter_comm]
    exact hlt n m h
