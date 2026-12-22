import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

-- Step Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- Finite initialization by evaluating the first sixteen terms.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1.H1 := by
  intro q q1 q2 recq k hk hk16
  have e3 : q 3 = 2 := by rw [recq 3 (by norm_num)]; norm_num [q1, q2]
  have e4 : q 4 = 3 := by rw [recq 4 (by norm_num)]; norm_num [q1, q2, e3]
  have e5 : q 5 = 3 := by rw [recq 5 (by norm_num)]; norm_num [q1, q2, e3, e4]
  have e6 : q 6 = 4 := by rw [recq 6 (by norm_num)]; norm_num [q1, q2, e3, e4, e5]
  have e7 : q 7 = 5 := by rw [recq 7 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6]
  have e8 : q 8 = 5 := by rw [recq 8 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7]
  have e9 : q 9 = 6 := by rw [recq 9 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8]
  have e10 : q 10 = 6 := by rw [recq 10 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9]
  have e11 : q 11 = 6 := by rw [recq 11 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10]
  have e12 : q 12 = 8 := by rw [recq 12 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  have e13 : q 13 = 8 := by rw [recq 13 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  have e14 : q 14 = 8 := by rw [recq 14 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have e15 : q 15 = 10 := by rw [recq 15 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  have e16 : q 16 = 9 := by rw [recq 16 (by norm_num)]; norm_num [q1, q2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  interval_cases k <;> simp_all
