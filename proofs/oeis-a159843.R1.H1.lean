import OMAReductions.R_oeis_a159843_R1

-- Step oeis-a159843.R1.H1: hypothesis H1 of reduction oeis-a159843.R1
-- Credit: @Whiteoak789

open Filter Topology

theorem ratio_bridge (f g : ℕ → ℕ) (p q : ℕ) (hq : 0 < q)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((k : ℤ) + 1) * |(q : ℤ) * (f n : ℤ) - (p : ℤ) * (g n : ℤ)| < (q : ℤ) * (g n : ℤ)) :
    Tendsto (fun n => (f n : ℝ) / (g n : ℝ)) atTop (𝓝 ((p : ℝ) / q)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 : ((k : ℝ) + 1) * |(q : ℝ) * (f n : ℝ) - (p : ℝ) * (g n : ℝ)| < (q : ℝ) * (g n : ℝ) := by
    exact_mod_cast h1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hqg : (0 : ℝ) < (q : ℝ) * (g n : ℝ) :=
    lt_of_le_of_lt (mul_nonneg hk1.le (abs_nonneg _)) h2
  have hg : (0 : ℝ) < (g n : ℝ) := by
    by_contra hc; have hc' := le_of_not_gt hc; nlinarith
  rw [Real.dist_eq, div_sub_div _ _ hg.ne' hqR.ne', abs_div, abs_of_pos (mul_pos hg hqR)]
  have e : (f n : ℝ) * q - g n * p = (q : ℝ) * f n - p * g n := by ring
  rw [e, div_lt_iff₀ (mul_pos hg hqR)]
  have : |(q : ℝ) * (f n : ℝ) - (p : ℝ) * (g n : ℝ)| < 1 / ((k : ℝ) + 1) * ((q : ℝ) * g n) := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hk1]; linarith
  nlinarith

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro h
  have := ratio_bridge (fun N => OMA.S_oeis_a159843.countSumTwoRatCubes N) (fun N => N) 1 2
    (by norm_num) (by simpa using h)
  simpa using this
