import OMAReductions.R_oeis_a159843_R1

-- Credit: @Whiteoak789

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨max N₀ 1, fun N hN' => ?_⟩
  have h1 := hN N (le_of_max_le_left hN')
  have hpos : (0 : ℝ) < N := by exact_mod_cast (le_of_max_le_right hN')
  set C := OMA.S_oeis_a159843.countSumTwoRatCubes N
  have h2 : ((k : ℝ) + 1) * |2 * (C : ℝ) - 1 * N| < 2 * N := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have e : (C : ℝ) / N - 1 / 2 = (2 * (C : ℝ) - 1 * N) / (2 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * N), div_lt_iff₀ (by positivity)]
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have : |2 * (C : ℝ) - 1 * N| < 1 / ((k:ℝ) + 1) * (2 * N) := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hk1]; linarith
  calc _ < 1 / ((k:ℝ) + 1) * (2 * N) := this
    _ ≤ ε * (2 * N) := by gcongr
