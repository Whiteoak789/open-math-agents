import OMAReductions.R_oeis_a033933_R1_H2_R1

theorem OMA.solution :
    OMA.R_oeis_a033933_R1_H2_R1.H1 := by
  intro n m _ hn3 hleast
  subst hn3
  have hone : (Nat.factorial 3 - 1).Prime := by decide
  have hle : m ≤ 1 := hleast.2 hone
  omega
