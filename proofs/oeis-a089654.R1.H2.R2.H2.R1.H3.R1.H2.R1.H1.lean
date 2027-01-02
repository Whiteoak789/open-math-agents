import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H3_R1_H2_R1

-- Step oeis-a089654.R1.H2.R2.H2.R1.H3.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  intro hh4
  intro hh5
  exfalso
  try clear hh0
  try clear hh2
  try clear hh3
  try clear hh4
  try clear v0
  norm_num at hh5
  omega
