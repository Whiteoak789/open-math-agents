import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have h0 : Nat.nth Nat.Prime 50 = 233 := by
    have hc : Nat.count Nat.Prime 233 = 50 := by decide +kernel
    have hp : Nat.Prime 233 := by decide +kernel
    simpa [hc] using Nat.nth_count (p := Nat.Prime) hp
  have h1 : Nat.nth Nat.Prime 51 = 239 := by
    have hc : Nat.count Nat.Prime 239 = 51 := by decide +kernel
    have hp : Nat.Prime 239 := by decide +kernel
    simpa [hc] using Nat.nth_count (p := Nat.Prime) hp
  rw [h0, h1]
  have hlog : (5 : ℝ) < Real.log 233 := by
    have hexp : Real.exp 5 < 233 := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      have hlt : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 := by gcongr
      have hnum : (2.7182818286 : ℝ) ^ 5 < 233 := by norm_num
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hsq : (25 : ℝ) < (Real.log 233) ^ 2 := by nlinarith
  norm_num
  linarith
