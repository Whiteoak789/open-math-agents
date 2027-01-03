import OMAReductions.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1_H2_R1

-- Step subpolynomial-gaps-between-consecutive-sums-of-two-squares-p-0093.R1.H2.R1.H2
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Take k ≥ 1/ε and h = B + 1 + ⌈n^(1/k)⌉. Then n ≤ h^k, and
-- h ≤ B + 2 + n^(1/k) ≤ (B + 3) n^ε since n^(1/k) ≤ n^ε and 1 ≤ n^ε.

theorem OMA.solution :
    OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1_H2_R1.H2 := by
  intro ε hε
  refine ⟨max 5 ⌈1 / ε⌉₊, le_max_left _ _, ?_⟩
  set k := max 5 ⌈1 / ε⌉₊ with hk
  have hk5 : 5 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkε : (k : ℝ)⁻¹ ≤ ε := by
    have h1 : (1 / ε : ℝ) ≤ k :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [inv_le_comm₀ hkpos hε]
    simpa [one_div] using h1
  intro B
  refine ⟨(B : ℝ) + 3, by positivity, ?_⟩
  intro n hn
  set r : ℝ := (n : ℝ) ^ ((k : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  refine ⟨B + 1 + ⌈r⌉₊, by omega, by omega, ?_, ?_⟩
  · have h1 : r ^ k = (n : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
    have h2 : r ^ k ≤ ((B + 1 + ⌈r⌉₊ : ℕ) : ℝ) ^ k := by
      apply pow_le_pow_left₀ hr0
      push_cast
      have := Nat.le_ceil r
      linarith
    rw [h1] at h2
    exact_mod_cast h2
  · push_cast
    have hc : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
    have hrε : r ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 hkε
    have h1ε : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
    have hm : (0 : ℝ) ≤ ((B : ℝ) + 2) * ((n : ℝ) ^ ε - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
