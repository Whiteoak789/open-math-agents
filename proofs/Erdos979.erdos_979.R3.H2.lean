import OMAReductions.R_Erdos979_erdos_979_R3

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R3.H2 := by
  intro x hx
  cases x with
  | top => rfl
  | coe n =>
    have h := hx (n + 1)
    norm_cast at h
    omega
