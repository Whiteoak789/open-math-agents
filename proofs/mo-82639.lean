import OMAStatements.S_mo_82639
open Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_82639.main := by
  constructor
  · have hd : HasDerivAt (fun x : ℝ => log (1 + x)) 1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have hx : Tendsto (fun k : ℕ => (-1 / 2 : ℝ) / k) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_ge_atTop 1).mono fun k hk => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact div_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (by omega))⟩
    have hlog : Tendsto (fun k : ℕ => (k : ℝ) * log (1 - 1 / (2 * k))) atTop (nhds (-1 / 2)) := by
      have hm := (tendsto_const_nhds (x := (-1 / 2 : ℝ))).mul (hd.tendsto_slope_zero.comp hx)
      rw [mul_one] at hm
      refine hm.congr' ((eventually_ge_atTop 1).mono fun k hk => ?_)
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [Function.comp_apply, zero_add, add_zero, log_one, sub_zero, smul_eq_mul]
      rw [show 1 + (-1 / 2 : ℝ) / k = 1 - 1 / (2 * k) by ring]; field_simp [hk0]
    refine ((continuous_exp.tendsto (-1 / 2)).comp hlog).congr' ((eventually_ge_atTop 1).mono fun k hk => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < 1 - (1 : ℝ) / (2 * k) := by
      have : (1 : ℝ) / (2 * k) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
      linarith
    simp only [Function.comp_apply]; rw [← rpow_natCast, rpow_def_of_pos hpos, mul_comm]
  · have h1 : exp 1 < 4 := exp_one_lt_d9.trans (by norm_num)
    have h2 : exp (1 / 2) < 2 := by
      have : exp (1 / 2) ^ 2 < 2 ^ 2 := by rw [sq, ← exp_add]; norm_num; exact h1
      nlinarith [exp_pos (1 / 2)]
    rw [show exp (-1 / 2) = (exp (1 / 2))⁻¹ by rw [← exp_neg]; norm_num, gt_iff_lt, lt_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith
