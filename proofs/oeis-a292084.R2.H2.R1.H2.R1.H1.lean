import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1

-- The prime multiplier 5 gives the required witness. The bound is sharp at n = 2.
theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1.H1 := by
  intro n hn _ hprime
  refine ⟨5 * n - 3, ⟨hprime, 5, by decide, by omega⟩, ?_⟩
  have h : 10 * n ≤ 4 * n ^ 2 + 4 := by
    nlinarith [show 2 ≤ n by omega]
  omega
