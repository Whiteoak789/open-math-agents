import OMAReductions.R_mo_447007_R1

open Filter Topology

theorem OMA.solution : OMA.R_mo_447007_R1.H2 := by
  intro b hb m d _
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : (0 : ℝ) < b := by linarith
  -- Extend each word by zeros and take a coordinatewise convergent subsequence.
  let w (n i : ℕ) : Bool := if h : i < m n then d n ⟨i, h⟩ else false
  obtain ⟨u, s, hs, hu⟩ := CompactSpace.tendsto_subseq w
  let a (i : ℕ) := if u i then b - 1 else 0
  refine ⟨s, a, hs, fun i => ?_, ?_⟩
  · simp only [a]
    split <;> simp
  let f (n i : ℕ) : ℝ := (if w (s n) i then (b : ℝ) - 1 else 0) / (b : ℝ) ^ (i + 1)
  have heq (n : ℕ) : (∑' i : ℕ, f n i) = ∑ i : Fin (m (s n)),
      (if d (s n) i then (b : ℝ) - 1 else 0) / (b : ℝ) ^ (i.val + 1) := by
    rw [tsum_eq_sum (s := Finset.range (m (s n))), ← Fin.sum_univ_eq_sum_range]
    · apply Finset.sum_congr rfl
      intro i _
      simp [f, w, i.isLt]
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp [f, w, hi]
  simp_rw [← heq]
  -- Every summand is bounded by b^(-i), uniformly in the word.
  apply tendsto_tsum_of_dominated_convergence
      (summable_geometric_of_lt_one (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb₁))
  · intro i
    have hi := tendsto_pi_nhds.mp hu i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hi.eventually ((isOpen_discrete {u i}).eventually_mem (Set.mem_singleton (u i)))] with n hn
    change w (s n) i = u i at hn
    simp [f, hn, a, Nat.cast_sub (show 1 ≤ b by omega)]
  · filter_upwards with n i
    have hpow : 0 < (b : ℝ) ^ i := by positivity
    dsimp [f]
    split
    · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb₁.le) (by positivity)),
          inv_pow, ← one_div, pow_succ]
      apply (div_le_div_iff₀ (by positivity) hpow).mpr
      linarith only [hpow]
    · simp only [zero_div, abs_zero]
      positivity
