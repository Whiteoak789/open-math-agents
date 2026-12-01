import OMAReductions.R_oeis_a355187_R1

-- Credit: @Whiteoak789

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hpos : (0 : ℝ) < 10 ^ n := by positivity
  have h2 : ((k : ℝ) + 1) * |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * 10 ^ n| < 16 * 10 ^ n := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have e : (OMA.S_oeis_a355187.a n : ℝ) / 10 ^ n - 15 / 16 =
      (16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * 10 ^ n) / (16 * 10 ^ n) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 16 * 10 ^ n), div_lt_iff₀ (by positivity)]
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have : |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * 10 ^ n| < 1 / ((k:ℝ) + 1) * (16 * 10 ^ n) := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hk1]; linarith
  calc _ < 1 / ((k:ℝ) + 1) * (16 * 10 ^ n) := this
    _ ≤ ε * (16 * 10 ^ n) := by gcongr
