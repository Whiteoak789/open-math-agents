import OMAReductions.R_oeis_a104148_R1_H1_R1

/-! With d the interval width, the desired inequality is just
d² + d + 1 ≤ m³. We use d ≤ 4Km and compare each term with m². -/

private lemma log_square_le (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4*x := by
  have hx0 : 0 < x := by linarith
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  rw [Real.log_sqrt hx0.le] at hs
  have hu : Real.log x ≤ 2 * Real.sqrt x := by linarith
  calc
    Real.log x ^ 2 ≤ (2 * Real.sqrt x)^2 :=
      pow_le_pow_left₀ (Real.log_nonneg hx) hu _
    _ = 4*x := by rw [mul_pow, Real.sq_sqrt hx0.le]; ring

theorem OMA.solution : OMA.R_oeis_a104148_R1_H1_R1.H3 := by
  intro K hK m a hm hcut ha hwidth
  let d := m^3 - 1 - a
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hd : (d : ℝ) ≤ (4*K)*m := calc
    (d : ℝ) ≤ K * Real.log m ^ 2 := hwidth
    _ ≤ K * (4 * m) := mul_le_mul_of_nonneg_left (log_square_le m hm1) hK
    _ = _ := by ring
  have hm2 : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have hsum : (d : ℝ)^2 + d + 1 ≤ (m : ℝ)^3 := calc
    _ ≤ ((4*K)*m)^2 + (4*K)*(m:ℝ)^2 + (m:ℝ)^2 :=
      add_le_add (add_le_add (pow_le_pow_left₀ (by positivity) hd 2)
        (hd.trans (mul_le_mul_of_nonneg_left hm2 (by positivity)))) (hm1.trans hm2)
    _ = ((4*K)^2 + 4*K + 1) * (m:ℝ)^2 := by ring
    _ ≤ (m:ℝ) * (m:ℝ)^2 := mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by ring
  have hn : d^2 + d + 1 ≤ m^3 := by exact_mod_cast hsum
  change d^2 ≤ a
  omega
