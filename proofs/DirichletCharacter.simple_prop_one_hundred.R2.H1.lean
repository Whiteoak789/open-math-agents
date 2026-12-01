import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

-- Step DirichletCharacter.simple_prop_one_hundred.R2.H1: hypothesis H1 of reduction DirichletCharacter.simple_prop_one_hundred.R2
-- Credit: @Whiteoak789

open Filter Asymptotics Topology

theorem bridge_gen (N Ns : ℝ → ℕ) (a b : ℕ) (hb : 0 < b)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀, j * a * N T ≤ j * b * Ns T + b * N T) :
    ∃ o : ℝ → ℝ, o =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ T, ((a : ℝ) / b - o T) * N T ≤ Ns T := by
  set c : ℝ := (a : ℝ) / b with hc
  let o : ℝ → ℝ := fun T => if N T = 0 then 0 else max (c - (Ns T : ℝ) / N T) 0
  have o_nn : ∀ T, 0 ≤ o T := by
    intro T; simp only [o]; split_ifs
    · exact le_rfl
    · exact le_max_right _ _
  refine ⟨o, ?_, ?_⟩
  · have : Tendsto o atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun x hx => Eventually.of_forall fun T => lt_of_lt_of_le hx (o_nn T), ?_⟩
      intro x hx
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hx
      obtain ⟨T₀, hT₀⟩ := h (j + 1) (by omega)
      filter_upwards [eventually_ge_atTop T₀] with T hT
      have key := hT₀ T hT
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      simp only [o]
      split_ifs with hN
      · positivity
      · have hnR : (0 : ℝ) < N T := by exact_mod_cast Nat.pos_of_ne_zero hN
        have keyR : ((j:ℝ) + 1) * a * N T ≤ ((j:ℝ) + 1) * b * Ns T + b * N T := by
          exact_mod_cast key
        have : c - (Ns T : ℝ) / N T ≤ 1 / ((j:ℝ) + 1) := by
          rw [hc, div_sub_div _ _ hbR.ne' hnR.ne', div_le_div_iff₀ (by positivity) hj1]
          nlinarith
        exact lt_of_le_of_lt (max_le this (by positivity)) hj
    have h1 : (1 : ℝ → ℝ) = fun _ => (1 : ℝ) := rfl
    rw [h1, isLittleO_one_iff]
    exact this
  · intro T
    simp only [o]
    split_ifs with hN
    · simp [hN]
    · have hnR : (0 : ℝ) < N T := by exact_mod_cast Nat.pos_of_ne_zero hN
      have : c - max (c - (Ns T : ℝ) / N T) 0 ≤ (Ns T : ℝ) / N T := by
        linarith [le_max_left (c - (Ns T : ℝ) / N T) 0]
      calc (c - max (c - (Ns T : ℝ) / N T) 0) * N T ≤ ((Ns T : ℝ) / N T) * N T :=
            mul_le_mul_of_nonneg_right this hnR.le
        _ = Ns T := by field_simp

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  obtain ⟨o, ho, hle⟩ := bridge_gen (fun T => ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T))
    (fun T => ZetaZeros.Ns (DirichletCharacter.LFunction χ) T (2 * T)) 1 1 one_pos (by
      intro j hj
      obtain ⟨T₀, hT₀⟩ := h j hj
      refine ⟨T₀, fun T hT => ?_⟩
      have := hT₀ T hT
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at this
      simp only [mul_one, one_mul]
      nlinarith)
  refine ⟨o, ho, fun T _ => ?_⟩
  have := hle T
  simpa using this
