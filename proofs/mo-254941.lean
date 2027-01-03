import OMAStatements.S_mo_254941
open OMA.S_mo_254941

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  have hk (m b : ℕ) : laguerre m b 1 = (laguerreNumerator m b : ℝ) / (m.factorial : ℝ) := by
    unfold laguerre laguerreNumerator
    rw [show (fun t : ℝ => Real.exp ((-1) * t) * t ^ (m + b)) = (fun t => Real.exp ((-1) * t)) * (fun t => t ^ (m + b)) from rfl,
      iteratedDeriv_mul (by fun_prop) (by fun_prop)]
    simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow, one_pow, mul_one]; push_cast
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by linear_combination ((m.choose j : ℝ) * (-1) ^ j * ((m + b).descFactorial (m - j) : ℝ) / (m.factorial : ℝ)) * he
  have hf (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by positivity
  refine ⟨by rw [hk, div_eq_zero_iff]; exact ⟨fun h => by exact_mod_cast h.resolve_right (hf n), fun h => .inl (by exact_mod_cast h)⟩, fun hN => ?_⟩
  rw [hk, hk, Nat.factorial_succ]
  have hN' : (laguerreNumerator n a : ℝ) ≠ 0 := by exact_mod_cast hN
  have := hf n; push_cast; field_simp
