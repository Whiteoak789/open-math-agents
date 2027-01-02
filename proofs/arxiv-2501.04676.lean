import OMAStatements.S_arxiv_2501_04676

open Filter OMA.S_arxiv_2501_04676
open scoped Topology

private def tail (n : ℤ) : ℝ := max (n : ℝ) 0

private noncomputable def Φ (k n : ℤ) : ℝ →L[ℝ] ℝ := Real.exp (tail n - tail k) • 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_04676.main) := by
  intro h
  let μ : ℤ → ℝ := fun n => Real.exp n
  have hμ : IsGrowth μ :=
    ⟨fun _ => Real.exp_pos _, fun _ _ hab => Real.exp_le_exp.2 (Int.cast_le.2 hab), by simp [μ],
      Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop,
      Real.tendsto_exp_atBot.comp (tendsto_intCast_atBot_iff.2 tendsto_id)⟩
  have hΦ : IsEvolution Φ :=
    ⟨fun _ => by simp [Φ], fun _ _ _ => by simp only [Φ, mul_smul_comm, mul_one, smul_smul, ← Real.exp_add]; congr 2; ring⟩
  have hsign (n : ℤ) : (n : ℝ) + n * n.sign = 2 * tail n := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [tail, max_eq_right (by exact_mod_cast hn.le : (n : ℝ) ≤ 0), Int.sign_eq_neg_one_of_neg hn]
    · simp [tail]
    · simp [tail, max_eq_left (by exact_mod_cast hn.le : (0 : ℝ) ≤ n), Int.sign_eq_one_of_pos hn, two_mul]
  have hD : SlowDichotomy μ Φ (fun _ => 1) := by
    refine ⟨by simp, by simp, 1, -1, 1, 1, 0, le_rfl, by norm_num, by norm_num, by norm_num, le_rfl, ?_, fun _ _ _ => by simp [μ]; positivity⟩
    intro k n _
    simp only [Φ, μ, mul_one, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one,
      ← Real.exp_mul, ← Real.exp_sub, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := hsign n; have : 0 ≤ tail n := le_max_right _ _; have : (k : ℝ) ≤ tail k := le_max_left _ _; nlinarith)
  have huniq : ∀ P, SlowDichotomy μ Φ P → P = fun _ => 1 := fun P hP => by
    obtain ⟨_, hcomm, K, α, β, θ, ν, _, _, hβ, _, _, _, hback⟩ := hP
    have hlim : Tendsto (fun k : ℤ => K * Real.exp ((k : ℝ) * β)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hβ).2 (tendsto_intCast_atBot_iff.2 tendsto_id))).const_mul K
    have hbd : ∀ᶠ k : ℤ in atBot, ‖(1 : ℝ →L[ℝ] ℝ) - P 0‖ ≤ K * Real.exp ((k : ℝ) * β) := by
      filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
      simpa [Φ, tail, μ, max_eq_right (by exact_mod_cast hk : (k : ℝ) ≤ 0), ← Real.exp_mul] using hback k 0 hk
    have hp0 : P 0 = 1 := (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (ge_of_tendsto hlim hbd) (norm_nonneg _)))).symm
    funext n; refine ContinuousLinearMap.ext fun x => ?_
    have hc := congrArg (fun F : ℝ →L[ℝ] ℝ => F x) (hcomm n 0)
    rw [hp0] at hc
    simp only [Φ, mul_one, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul] at hc ⊢
    exact (smul_right_injective ℝ (Real.exp_pos _).ne' hc).symm
  have hU : UPP μ Φ := fun _ _ hp hq => (huniq _ hp).trans (huniq _ hq).symm
  have hS : USP Φ := (h ℝ μ Φ hμ hΦ ⟨_, hD⟩).1.2 hU
  have : (1 : ℝ) = 0 := hS 1 ⟨1, fun k => by
    simp only [Φ, tail, smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_one, mul_one, Int.cast_zero, max_self, zero_sub, Real.exp_le_one_iff, neg_nonpos]
    exact le_max_right _ _⟩
  norm_num at this
