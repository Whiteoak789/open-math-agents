import OMAStatements.S_arxiv_2610_10894

private lemma no_sq {K : Type*} [Field K] [CharZero K]
    (h3 : ∀ a c : K, c = 1 ∨ c = -1 → 3 * a ^ 2 ≠ c)
    (z : QuadraticAlgebra K (-1) 0) : z ^ 2 ≠ algebraMap K _ (-1 / 3) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [pow_two] at hre him
  rcases mul_eq_zero.1 (show z.re * z.im = 0 by linear_combination him / 2) with h0 | h0 <;>
    rw [h0] at hre
  · exact h3 z.im 1 (Or.inl rfl) (by field_simp at hre ⊢; linear_combination -hre)
  · exact h3 z.re (-1) (Or.inr rfl) (by field_simp at hre ⊢; linear_combination hre)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  refine ⟨no_sq fun a c hc h => ?_, no_sq fun a c hc h => ?_⟩
  · have h3 : ‖(3 : ℚ_[2])‖ = 1 := le_antisymm (by simpa using Padic.norm_int_le_one (p := 2) 3)
      (not_lt.1 fun hh => by have := (Padic.norm_intCast_lt_one_iff (p := 2) (k := 3)).1 (by simpa using hh); norm_num at this)
    have hn : ‖a‖ ≤ 1 := by
      have h1 : ‖(3 : ℚ_[2])‖ * ‖a‖ ^ 2 = 1 := by rw [← norm_pow, ← norm_mul, h]; rcases hc with rfl | rfl <;> simp
      rw [h3] at h1; nlinarith [norm_nonneg a]
    set x : ℤ_[2] := ⟨a, hn⟩
    rcases hc with rfl | rfl
    · have := congrArg (PadicInt.toZModPow (p := 2) 3) (Subtype.ext (by push_cast; exact h) : 3 * x ^ 2 = 1)
      simp only [map_mul, map_pow, map_ofNat, map_one] at this; generalize PadicInt.toZModPow 3 x = y at this; revert y; decide
    · have := congrArg (PadicInt.toZModPow (p := 2) 3) (Subtype.ext (by push_cast; exact h) : 3 * x ^ 2 = -1)
      simp only [map_mul, map_pow, map_ofNat, map_neg, map_one] at this; generalize PadicInt.toZModPow 3 x = y at this; revert y; decide
  · have hn : ‖(3 : ℚ_[3])‖ * ‖a‖ ^ 2 = 1 := by rw [← norm_pow, ← norm_mul, h]; rcases hc with rfl | rfl <;> simp
    have ha : a ≠ 0 := by rintro rfl; simp at hn
    have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using @Padic.norm_p 3 ⟨by norm_num⟩
    rw [h3, Padic.norm_eq_zpow_neg_valuation ha, ← zpow_natCast, ← zpow_mul] at hn
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num)
      (show (3 : ℝ) ^ (-a.valuation * (2 : ℤ)) = (3 : ℝ) ^ (1 : ℤ) by field_simp at hn; simpa using hn)
    omega
