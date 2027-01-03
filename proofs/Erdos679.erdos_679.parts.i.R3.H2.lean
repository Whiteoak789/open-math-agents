import OMAReductions.R_Erdos679_erdos_679_parts_i_R3

theorem OMA.solution : OMA.R_Erdos679_erdos_679_parts_i_R3.H2 := by
  intro k hk
  have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hexp : Real.exp 1 < (k : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (lt_of_lt_of_le (by norm_num : (2.7182818286 : ℝ) < 3) h3)
  have hlog1 : 1 < Real.log (k : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogpos : 0 < Real.log (k : ℝ) := by linarith
  have hloglog : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog1
  exact div_pos hlogpos hloglog
