import OMAReductions.R_oeis_a088995_R1_H2_R1

/-! The scaled integer ends in zero. The integer immediately below it
ends in nine. The hypotheses exclude these boundary cases in turn. -/

theorem OMA.solution : OMA.R_oeis_a088995_R1_H2_R1.H2 := by
  intro x m a j hj hlo hhi
  let b : ℕ := 10 ^ j * m
  have hb : (b : ℝ) = 10 ^ j * (m : ℝ) := by simp [b]
  have h0 : b % 10 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (dvd_pow_self 10 hj.ne') _
  constructor
  · intro hm ha
    have hle : (b : ℝ) < (a : ℝ) + 1 :=
      hb.trans_le (mul_le_mul_of_nonneg_left hm (by positivity)) |>.trans_lt hhi
    have hn : b < a + 1 := by exact_mod_cast hle
    have hgap : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show b + 1 ≤ a by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hm), mul_sub, ← hb]
    linarith
  · intro hm ha
    have hle : (a : ℝ) < (b : ℝ) := by
      rw [hb]
      exact hlo.trans_lt (mul_lt_mul_of_pos_left hm (by positivity))
    have hn : a < b := by exact_mod_cast hle
    have hgap : (a : ℝ) + 2 ≤ (b : ℝ) := by
      exact_mod_cast (show a + 2 ≤ b by omega)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hm), mul_sub, ← hb]
    linarith
