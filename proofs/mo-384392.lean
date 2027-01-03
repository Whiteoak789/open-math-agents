import OMAStatements.S_mo_384392

open MeasureTheory Filter ProbabilityTheory InnerProductSpace in
open scoped Topology RealInnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384392.main) := by
  intro h
  let μ : Measure (ℕ → ULift Bool) := .infinitePi fun _ => (PMF.uniformOfFintype _).toMeasure
  let s (n : ℕ) (b : ULift Bool) : ℝ := if n = 0 ∨ b.down then 1 else -1
  have bd n a b : s n a * s n a = 1 ∧ ‖s n a‖ = 1 ∧ 1 + s n a * s n b ≤ 2 := by
    simp only [s]; split_ifs <;> norm_num
  have ms n : Measurable (s n) := .of_discrete
  have mem n : MemLp (fun x : ℕ → ULift Bool => s n (x n)) 2 μ :=
    .of_bound ((ms n).comp (measurable_pi_apply n)).aestronglyMeasurable 1
      (.of_forall fun _ => (bd _ _ default).2.1.le)
  let e n : Lp ℝ 2 μ := (mem n).toLp _
  have ae n : e n =ᵐ[μ] fun x => s n (x n) := (mem n).coeFn_toLp
  have ie n (f : Lp ℝ 2 μ) : ⟪e n, f⟫ = ∫ x, s n (x n) * f x ∂μ :=
    integral_congr_ae <| (ae n).mono fun x hx => by simp [hx, mul_comm]
  have int0 n (hn : n ≠ 0) : ∫ x, s n (x n) ∂μ = 0 := by
    simp only [μ]
    rw [← integral_map (measurable_pi_apply n).aemeasurable (ms n).aestronglyMeasurable,
      Measure.infinitePi_map_eval, PMF.integral_eq_sum, ← Equiv.ulift.symm.sum_comp]
    simp [s, hn]
  have on : Orthonormal ℝ e := orthonormal_iff_ite.2 fun i j => by
    refine (ie _ _).trans <| (integral_congr_ae (.mul .rfl (ae j))).trans ?_
    split_ifs with hij
    · simp [hij, (bd _ _ default).1, μ]
    · have H : iIndepFun (fun n (x : ℕ → _) => s n (x n)) μ := iIndepFun_infinitePi ms
      rw [(H.indepFun hij).integral_mul_eq_mul_integral (mem i).1 (mem j).1]
      by_cases hi : i = 0
      · rw [int0 j (by omega), mul_zero]
      · rw [int0 i hi, zero_mul]
  let T := rankOne ℝ (e 0) (e 0)
  let A n := T + rankOne ℝ (e (n+1)) (e (n+1))
  let B n := rankOne ℝ (e (n+1)) (e 0)
  have co f : Tendsto (fun n => ⟪e (n+1), f⟫) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 <| by
      simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using
        ((on.comp _ (add_left_injective 1)).inner_products_summable f).tendsto_atTop_zero.sqrt
  have bde : ∀ᵐ x ∂μ, ∀ n, ‖e n x‖ ≤ 1 :=
    ae_all_iff.2 fun n => (ae n).mono fun x hx => by rw [hx, (bd _ _ default).2.1]
  refine one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    ((h ℝ _ μ A B T 0 (fun f => ?_) (fun f g => ?_)
      ⟨3, by norm_num, fun n z => (1 + s (n+1) (z.1 (n+1)) * s (n+1) (z.2 (n+1))).toNNReal, fun n =>
        ⟨by fun_prop, (essSup_le_of_ae_le _ (.of_forall fun z =>
          ENNReal.ofReal_le_ofReal (bd _ _ _).2.2)).trans_lt (by norm_num), fun f => ?_⟩⟩
      (e 0) ⟨1, bde.mono fun _ h => h 0⟩
      ⟨1, bde.mono fun x h n => by simpa [B, on.1] using h (n+1)⟩).congr fun n => ?_))
  · simpa [A] using ((co f).zero_smul_isBoundedUnder_le
      (isBoundedUnder_of ⟨1, fun n => (on.1 (n+1)).le⟩)).const_add (T f)
  · simpa [B, inner_smul_right, real_inner_comm] using (co g).const_mul ⟪e 0, f⟫
  · have int k : Integrable (fun y => s k (y k) * f y) μ := (mem k).integrable_mul (Lp.memLp f)
    filter_upwards [(Lp.coeFn_add _ _).trans ((Lp.coeFn_smul ⟪e 0, f⟫ (e 0)).add
      (Lp.coeFn_smul ⟪e (n+1), f⟫ (e (n+1)))), ae 0, ae (n+1)] with x h1 h2 h3
    refine h1.trans ?_
    calc _ = ∫ y, s 0 (y 0) * f y + s (n+1) (x (n+1)) * (s (n+1) (y (n+1)) * f y) ∂μ := by
          rw [integral_add (int 0) ((int _).const_mul _), integral_const_mul, ← ie, ← ie]
          simp [h2, h3, s, mul_comm]
      _ = _ := integral_congr_ae <| .of_forall fun y => by
          simp [s]; split_ifs <;> norm_num <;> ring
  · rw [show A n (B n (e 0)) = e (n+1) by simp [A, T, B, orthonormal_iff_ite.1 on, on.1],
      zero_apply, map_zero]
    exact (integral_congr_ae (g := 1) <| (ae (n+1)).mono fun x hx => by
      simp [hx, (bd _ _ default).2.1]).trans (by simp [μ])
