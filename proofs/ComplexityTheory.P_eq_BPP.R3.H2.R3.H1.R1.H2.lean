import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R1.H2 := by
  intro n k a b ha hb hle
  have hbase : (2 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have hpow : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ k := by positivity
  have hu : (0 : ℤ) ≤ ((n : ℤ) + 2) ^ k * a := mul_nonneg hpow ha
  have heq : ((n : ℤ) + 2) ^ (k + 1) * a = ((n : ℤ) + 2) * (((n : ℤ) + 2) ^ k * a) := by
    rw [pow_succ]; ring
  rw [heq] at hle
  nlinarith
