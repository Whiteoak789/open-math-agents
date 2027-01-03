import OMAReductions.R_oeis_a088995_R1_H1_R1

open Filter Real

/-! The index bound costs a factor of two inside the power. One extra
power of the logarithm eventually absorbs the resulting constant. -/

theorem OMA.solution : OMA.R_oeis_a088995_R1_H1_R1.H3 := by
  intro c C
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hl.eventually (eventually_ge_atTop (20 * (C : ℝ) * 2 ^ c))] with n hn hlarge
  intro j hj
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hj
  have h0 : 0 ≤ log ((j : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h1 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hlog : log ((j : ℝ) + 2) ≤ 2 * log ((n : ℝ) + 1) := by
    have h : (j : ℝ) + 2 ≤ ((n : ℝ) + 1)^2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  calc
    20 * (C : ℝ) * log ((j : ℝ) + 2) ^ c
        ≤ 20 * (C : ℝ) * (2 * log ((n : ℝ) + 1)) ^ c := by gcongr
    _ = 20 * (C : ℝ) * 2^c * log ((n : ℝ) + 1)^c := by simp only [mul_pow, mul_assoc]
    _ ≤ log ((n : ℝ) + 1) * log ((n : ℝ) + 1)^c :=
      mul_le_mul_of_nonneg_right hlarge (pow_nonneg h1 _)
    _ = _ := (pow_succ' _ _).symm
