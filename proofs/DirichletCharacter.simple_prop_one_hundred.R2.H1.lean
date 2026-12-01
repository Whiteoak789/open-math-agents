import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

-- Credit: @Whiteoak789


open Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  set A : ℝ → ℕ := fun T => ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T)
  set B : ℝ → ℕ := fun T => ZetaZeros.Ns (DirichletCharacter.LFunction χ) T (2 * T)
  refine ⟨fun T => if A T = 0 then 0 else max (1 - (B T : ℝ) / A T) 0, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := h (j + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    have hjT := hT₀ T hT
    simp only [Nat.add_sub_cancel] at hjT
    change j * A T ≤ (j + 1) * B T at hjT
    rw [Real.dist_eq, sub_zero]
    split_ifs with hA
    · simpa using hε
    · have hApos : (0 : ℝ) < A T := by exact_mod_cast Nat.pos_of_ne_zero hA
      have hjR : (j : ℝ) * A T ≤ (j + 1) * B T := by exact_mod_cast hjT
      rw [abs_of_nonneg (le_max_right _ _)]
      refine lt_of_le_of_lt (max_le ?_ ?_) hj
      · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hApos]
        have h1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
        have e : (1 - 1 / ((j:ℝ) + 1)) * A T = j * A T / (j + 1) := by field_simp; ring
        rw [e, div_le_iff₀ h1]
        linarith
      · positivity
  · intro T _
    change (1 - (if A T = 0 then 0 else max (1 - (B T : ℝ) / A T) 0)) * (A T : ℝ) ≤ B T
    split_ifs with hA
    · simp [hA]
    · have hApos : (0 : ℝ) < A T := by exact_mod_cast Nat.pos_of_ne_zero hA
      rcases le_total (1 - (B T : ℝ) / A T) 0 with h0 | h0
      · rw [max_eq_right h0, sub_zero, one_mul]
        have := (le_div_iff₀ hApos).mp (by linarith : (1:ℝ) ≤ B T / A T)
        linarith
      · rw [max_eq_left h0, sub_sub_cancel, div_mul_cancel₀ _ hApos.ne']
