import OMAStatements.S_oeis_a340163

open OMA.S_oeis_a340163 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340163.main := by
  intro n hn
  apply Nat.sInf_le
  intro m hm
  have hn0 : n ≠ 0 := by omega
  set P : ℝ := (2 : ℝ) ^ n
  have hP4 : 4 ≤ P := (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hn
  have hmP : P ≤ 8 * (m : ℝ) := by
    have hmR : (2 : ℝ) ^ ((n : ℤ) - 3) ≤ m := Nat.ceil_le.1 hm
    rw [zpow_sub₀ (by norm_num), zpow_natCast] at hmR
    norm_num at hmR; linarith
  have hhalf : (2 : ℝ) ^ (n - 1) = P / 2 := by
    cases n with | zero => omega | succ t => simp [P, pow_succ]
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / n)
  set y : ℝ := ((m : ℝ) + 1) ^ ((1 : ℝ) / n)
  have hxn : x ^ n = m := by dsimp [x]; rw [one_div]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg m) hn0
  have hyn : y ^ n = (m : ℝ) + 1 := by dsimp [y]; rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) hn0
  set R : ℝ := P * m + P / 2 - 1
  have hR0 : 0 ≤ R := by dsimp [R]; nlinarith
  have hkey : R ≤ (x + y) ^ n := by
    have h1 : (4 * (x * y)) ^ n ≤ ((x + y) ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (x - y)]) n
    rw [mul_pow, mul_pow, hxn, hyn, show (4 : ℝ) ^ n = P ^ 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul],
      show ((x + y) ^ 2) ^ n = ((x + y) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]] at h1
    have h4 : R ^ 2 ≤ P ^ 2 * (m * ((m : ℝ) + 1)) := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left hmP (by linarith : (0 : ℝ) ≤ P)]
    exact (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num : 2 ≠ 0)).1 (h4.trans h1)
  change ((2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1) ^ ((1 : ℝ) / n) ≤ x + y
  rw [hhalf]
  calc R ^ ((1 : ℝ) / n) ≤ ((x + y) ^ n) ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hR0 hkey (by positivity)
    _ = x + y := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hn0
