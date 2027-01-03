import OMAReductions.R_oeis_a088995_R1_H1_R1

/-! Determinant separation for arbitrary real linear forms with common coefficients. -/

private theorem separated (x y : ℝ) (q b : ℕ) (p a : ℤ)
    (hq : 0 < q) (hlt : q < b) (hc : IsCoprime a (b : ℤ)) :
    |y| ≤ (b : ℝ) * |q * x - p * y| + (q : ℝ) * |b * x - a * y| := by
  have hne : a * (q : ℤ) ≠ b * p := by
    intro he
    have hd : (b : ℤ) ∣ q := hc.symm.dvd_of_dvd_mul_left ⟨p, he⟩
    have hnat : b ∣ q := by exact_mod_cast hd
    exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hq hnat)
  have hone : (1 : ℝ) ≤ |(a : ℝ) * q - (b : ℝ) * p| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  calc
    |y| ≤ |(a : ℝ) * q - (b : ℝ) * p| * |y| := le_mul_of_one_le_left (abs_nonneg _) hone
    _ = |(b : ℝ) * (q * x - p * y) - q * (b * x - a * y)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |(b : ℝ) * (q * x - p * y)| + |(q : ℝ) * (b * x - a * y)| := abs_sub _ _
    _ = _ := by rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]

theorem OMA.solution : OMA.R_oeis_a088995_R1_H1_R1.H1 := by
  intro q b p a hq hlt hc
  have h : 1 ≤ Real.log 10 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact (h.trans (le_abs_self _)).trans (separated _ _ q b p a hq hlt hc)
