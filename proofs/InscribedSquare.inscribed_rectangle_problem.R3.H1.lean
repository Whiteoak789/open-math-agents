import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R3

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R3.H1 := by
  intro a b c d r hr hrect
  have hmid : b + d = c + a := by
    rw [add_comm c a]
    exact hrect.diagonal_midpoints_eq.symm
  have hlen : dist b d = dist c a := by
    rw [dist_comm c a]
    exact hrect.diagonal_lengths_eq.symm
  have hcd_eq : c - d = b - a := by
    have h := hrect.diagonal_midpoints_eq
    have h1 : a + c - a - d = b + d - a - d := congrArg (fun x => x - a - d) h
    abel_nf at h1 ⊢
    exact h1
  have hc_ne_d : c ≠ d := by
    intro hcd
    have : b - a = 0 := by rw [← hcd_eq, hcd, sub_self]
    exact hrect.a_ne_b (sub_eq_zero.mp this).symm
  have hdist_cd : dist c d = dist a b := by
    rw [dist_eq_norm, dist_eq_norm, hcd_eq, norm_sub_rev]
  refine
    { diagonal_midpoints_eq := hmid
      diagonal_lengths_eq := hlen
      a_ne_b := hrect.b_ne_c
      b_ne_c := hc_ne_d
      has_ratio := ?_ }
  rw [hdist_cd]
  have hab_pos : 0 < dist a b := dist_pos.mpr hrect.a_ne_b
  have hbc_pos : 0 < dist b c := dist_pos.mpr hrect.b_ne_c
  have hrat := hrect.has_ratio
  have hinv := congrArg Inv.inv hrat
  rw [inv_div, inv_inv] at hinv
  exact hinv
