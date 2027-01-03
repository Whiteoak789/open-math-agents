import OMAStatements.S_oeis_a162972
open OMA.S_oeis_a162972 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a162972.main := by
  let d (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n expNeg
  let l (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n logOneSub
  let p (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n (expNeg * logOneSub)
  let q (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n (expNeg * geom)
  have ge : geom = 1 + X * geom := by ext n; cases n <;> simp [geom, coeff_succ_X_mul]
  have dexp : d⁄dX ℚ expNeg = -expNeg := by
    ext n; rw [coeff_derivative, map_neg]; simp only [expNeg, coeff_mk]; rw [Nat.factorial_succ]
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have dlog : d⁄dX ℚ logOneSub = -geom := by
    ext n; rw [coeff_derivative, map_neg]; simp only [logOneSub, geom, coeff_mk, if_neg (Nat.succ_ne_zero n)]; push_cast; field_simp
  have ra (j : ℕ) : a (j + 1) = ((j : ℚ) + 1) * a j + ((j : ℚ) + 1) * d j + p (j + 1) - l (j + 1) := by
    have h : coeff (j + 1) egf = coeff j egf + coeff j expNeg + coeff (j + 1) (expNeg * logOneSub) - coeff (j + 1) logOneSub := by
      unfold egf; conv_lhs => rw [ge, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
      simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul]; ring
    dsimp only [a, d, p, l]; rw [h, Nat.factorial_succ]; push_cast; ring
  have rp (j : ℕ) : p (j + 1) = -p j - q j := by
    have h := congrArg (coeff j) ((d⁄dX ℚ).leibniz expNeg logOneSub)
    rw [coeff_derivative, dlog, dexp] at h
    simp only [smul_eq_mul, map_add, mul_neg, map_neg, mul_comm logOneSub, neg_mul] at h
    dsimp only [p, q]; rw [Nat.factorial_succ]; push_cast; linear_combination (j.factorial : ℚ) * h
  have rq (j : ℕ) : q (j + 1) = ((j : ℚ) + 1) * q j + d (j + 1) := by
    dsimp only [q, d]; conv_lhs => rw [ge, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
    rw [Nat.factorial_succ]; push_cast; ring
  have rd (j : ℕ) : d (j + 1) = -d j := by
    simp only [d, expNeg, coeff_mk, Nat.factorial_succ]
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have rl (j : ℕ) : l (j + 2) = ((j : ℚ) + 1) * l (j + 1) := by
    simp only [l, logOneSub, coeff_mk, Nat.succ_ne_zero, if_false, Nat.factorial_succ (j + 1)]; push_cast; field_simp; ring
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, ra, rp, rq, rd, rl]; push_cast; ring
