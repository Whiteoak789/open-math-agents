import OMAStatements.S_mo_35648_c2

open Filter Finset
open scoped Topology
open OMA.S_mo_35648_c2

theorem OMA.solution : type_of% @OMA.S_mo_35648_c2.main := by
  intro β hβ
  have hb : 0 < β := by linarith
  let z : ℝ := 1 / (2 * β)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity)]
    linarith
  let S : ℝ := (1 - z) ^ (-(1 / 2 : ℝ))
  let q : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) / (i + 1)
  let P : ℕ → ℕ → ℝ := fun m j => ∏ i ∈ range j, reverseRatio m i
  let A : ℕ → ℕ → ℝ := fun m j => if j ≤ m then P m j * (β⁻¹)^j else 0
  let B : ℕ → ℝ := fun j => Ring.multichoose (1 / 2 : ℝ) j * z^j
  have hq (i : ℕ) : 0 ≤ q i ∧ q i ≤ 1 := by
    dsimp [q]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hratio (m i : ℕ) (hi : i < m) :
      0 ≤ reverseRatio m i ∧
      reverseRatio m i ≤ if i = 0 then 1 else 1 / 2 := by
    have hmi : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_iff.mpr hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hd : 0 < 2 * (m : ℝ) - 1 - i := by linarith
    have hn : 0 ≤ ((m : ℝ) - i) / (2 * m - 1 - i) :=
      div_nonneg (by linarith) hd.le
    have he : reverseRatio m i = ((m : ℝ) - i) / (2 * m - 1 - i) * q i := by
      unfold reverseRatio q
      ring
    rw [he]
    refine ⟨mul_nonneg hn (hq i).1, (mul_le_of_le_one_right hn (hq i).2).trans ?_⟩
    split_ifs with h
    · exact (div_le_iff₀ hd).2 (by linarith)
    · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact (div_le_iff₀ hd).2 (by linarith)
  have hP (m j : ℕ) (h : j ≤ m) : 0 ≤ P m j ∧ P m j ≤ 2 * (1 / 2 : ℝ)^j := by
    induction j with
    | zero => norm_num [P]
    | succ j ih =>
      have hp := ih (by omega)
      have hr := hratio m j (by omega)
      rw [show P m (j + 1) = P m j * reverseRatio m j by simp [P, prod_range_succ]]
      refine ⟨mul_nonneg hp.1 hr.1, ?_⟩
      by_cases hj : j = 0
      · subst j
        simpa [P] using hr.2
      · rw [if_neg hj] at hr
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul hp.2 hr.2 hr.1 (by positivity)
  have hlim (i : ℕ) : Tendsto (fun m : ℕ => reverseRatio m i) atTop (𝓝 (1 / 2 * q i)) := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul (i : ℝ))
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (h0.const_mul (1 + (i : ℝ)))
    have h3 := (h1.div h2 (by norm_num)).mul_const (q i)
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (i + 1)] with m hm
    have hmR : (i : ℝ) + 1 < m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
    have hd : 2 * (m : ℝ) - 1 - i ≠ 0 := by
      have := Nat.cast_nonneg (α := ℝ) i
      linarith
    have he : 2 - (1 + (i : ℝ)) * (m : ℝ)⁻¹ =
        (2 * (m : ℝ) - 1 - i) * (m : ℝ)⁻¹ := by field_simp; ring
    change (1 - (i : ℝ) * (m : ℝ)⁻¹) / (2 - (1 + (i : ℝ)) * (m : ℝ)⁻¹) * q i = _
    rw [he, reverseRatio]
    unfold q
    field_simp
    <;> ring
  have hchoose (j : ℕ) : Ring.multichoose (1 / 2 : ℝ) (j + 1) =
      Ring.multichoose (1 / 2 : ℝ) j * q j := by
    have hs (n : ℕ) : (n.factorial : ℝ) * Ring.multichoose (1 / 2 : ℝ) n =
        (ascPochhammer ℝ n).eval (1 / 2) := by
      simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
    have he := hs (j + 1)
    rw [ascPochhammer_succ_eval, ← hs j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at he
    dsimp [q]
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hf : (0 : ℝ) < j.factorial := by positivity
    rw [← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hj)).2
    apply mul_left_cancel₀ (ne_of_gt hf)
    linear_combination he
  have hp (j : ℕ) : Tendsto (fun m : ℕ => P m j * (β⁻¹)^j) atTop (𝓝 (B j)) := by
    induction j with
    | zero => simpa [P, B, Ring.multichoose_zero_right] using
        (tendsto_const_nhds (x := (1 : ℝ)) (l := (atTop : Filter ℕ)))
    | succ j ih =>
      have he : (1 / 2 : ℝ) * β⁻¹ = z := by dsimp [z]; ring
      have hh := ih.mul ((hlim j).mul_const β⁻¹)
      convert hh using 1
      · ext m
        simp only [P, prod_range_succ, pow_succ]
        ring
      · simp only [B, hchoose, pow_succ]
        rw [← he]
        ring
  have hpoint (j : ℕ) : Tendsto (fun m => A m j) atTop (𝓝 (B j)) := by
    apply (hp j).congr'
    filter_upwards [eventually_ge_atTop j] with m hm
    simp [A, hm]
  have hbound : ∀ᶠ m in atTop, ∀ j, ‖A m j‖ ≤ 2 * z^j :=
    Eventually.of_forall fun m j => by
      by_cases hj : j ≤ m
      · have h := hP m j hj
        have ha : 0 ≤ P m j * (β⁻¹)^j := mul_nonneg h.1 (by positivity)
        simpa only [A, if_pos hj, Real.norm_eq_abs, abs_of_nonneg ha] using
          (show P m j * (β⁻¹)^j ≤ 2 * z^j from by
            rw [show z = (1 / 2 : ℝ) * β⁻¹ by dsimp [z]; ring, mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h.2 (by positivity))
      · simp [A, hj, hz.le]
  have hball : z ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, Real.enorm_eq_ofReal_abs, abs_of_pos hz,
      ENNReal.ofReal_lt_one] using hz1
  have hsum : HasSum B S := by
    simpa [B, S, FormalMultilinearSeries.ofScalars_apply_eq, ← Ring.multichoose_eq,
      smul_eq_mul, mul_comm, one_div, Real.rpow_neg (sub_pos.mpr hz1).le] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hball
  have hT : Tendsto (fun m => ∑' j, A m j) atTop (𝓝 S) := by
    rw [← hsum.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hz.le hz1).mul_left 2) hpoint hbound
  have hS : 0 < S := Real.rpow_pos_of_pos (sub_pos.mpr hz1) _
  have h4 : 0 < 4 * β := by positivity
  have hn : ∀ᶠ m : ℕ in atTop, S / 2 * |4 * β|^m ≠ 0 :=
    Eventually.of_forall fun m => by rw [abs_of_pos h4]; positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).2
  have ht := hT.div_const S
  rw [div_self hS.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have ht' : (∑' j, A m j) = ∑ j ∈ range (m + 1), P m j * (β⁻¹)^j := by
    rw [tsum_eq_sum (s := range (m + 1)) (fun j hj => by
      simp only [mem_range] at hj
      simp [A, show ¬ j ≤ m by omega])]
    exact sum_congr rfl fun j hj => if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))
  change (∑' j, A m j) / S = gaussSeries m β / (S / 2 * |4 * β|^m)
  rw [ht', gaussSeries, if_neg hm.ne', abs_of_pos h4]
  field_simp [hS.ne', h4.ne']
  rw [mul_pow, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [pow_sub₀ β hb.ne' (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  simp only [one_div, inv_pow, P]
  ring
