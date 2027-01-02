import OMAStatements.S_mo_339193
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_339193.main := by
  intro Ω _ μ _ _ D E _ _ _ H _ _ G J v M u b I hD cov hc graph ker bound heq pair
  have anch j : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖G j x‖ := by
    by_contra! h
    have bad (n : ℕ) : ∃ z, ‖z‖ = 1 ∧ ‖G j z‖ < 1 / ((n : ℝ) + 1) := by
      obtain ⟨x, hx⟩ := h (n + 1) (by positivity)
      have hp : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
      exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'],
        by rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hp, mul_one_div,
          lt_div_iff₀ (by positivity), mul_comm]; exact hx⟩
    choose z hz hz' using bad
    have hg : Tendsto (fun n => G j (z n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ => norm_nonneg _) (fun i => (hz' i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨K, hK, incl⟩ := (hc j).image_closedBall_subset_compact 1
    obtain ⟨y, _, φ, hφ, lim⟩ := hK.tendsto_subseq (x := fun n => J j (z n)) fun n => incl ⟨z n, by simp [hz], rfl⟩
    have cau : CauchySeq (z ∘ φ) := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => by simp only [Function.comp_apply, dist_eq_norm, ← map_sub]; exact graph j _)
        (by simpa only [add_zero, Function.comp_def, dist_eq_norm, ← map_sub] using
          (cauchySeq_iff_tendsto_dist_atTop_0.1 (hg.comp hφ.tendsto_atTop).cauchySeq).add (cauchySeq_iff_tendsto_dist_atTop_0.1 lim.cauchySeq))
    obtain ⟨v0, hv⟩ := cauchySeq_tendsto_of_complete cau
    have hv0 := ker j v0 (tendsto_nhds_unique (((G j).continuous.tendsto v0).comp hv) (hg.comp hφ.tendsto_atTop))
    have eq : ‖v0‖ = 1 := tendsto_nhds_unique hv.norm (by simp [hz])
    simp [hv0] at eq
  choose C pos po using anch
  have bd j n : ‖v j n‖ ≤ C j * M := (po j _).trans (mul_le_mul_of_nonneg_left (bound j n) (pos j).le)
  refine ⟨fun j => ⟨C j, pos j, po j, fun n => ((J j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd j n) (norm_nonneg _))⟩, ?_⟩
  let S := {a : ℕ → ℕ // StrictMono a}
  have ext j (a : S) : ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ᵐ x ∂μ.restrict (D j), ∃ w, Tendsto (fun i => u (a.1 (c i)) x) atTop (𝓝 w) := by
    obtain ⟨K, hK, inc⟩ := (hc j).image_closedBall_subset_compact (C j * M)
    obtain ⟨y, _, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun n => J j (v j (a.1 n)))
      fun n => inc ⟨_, mem_closedBall.2 (by rw [dist_zero_right]; exact bd j (a.1 n)), rfl⟩
    obtain ⟨τ, hτ, conv⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    refine ⟨ψ ∘ τ, hψ.comp hτ, ?_⟩
    filter_upwards [conv, ae_all_iff.2 (heq j)] with x hx hxe
    exact ⟨y x + b x, (hx.add_const (b x)).congr' (Eventually.of_forall fun i => by simp [hxe])⟩
  choose sb mb conv using ext
  let F : ℕ → S := Nat.rec ⟨id, strictMono_id⟩ fun j a => ⟨a.1 ∘ sb j a, a.2.comp (mb j a)⟩
  let φ i := (F i).1 i
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i => (F i).2 ((Nat.lt_succ_self i).trans_le ((mb i (F i)).id_le _))
  have tail j n (h : j ≤ n) : ∀ i, ∃ k ≥ i, (F n).1 i = (F j).1 k := by
    induction n, h using Nat.le_induction with
    | base => exact fun i => ⟨i, le_rfl, rfl⟩
    | succ n _ ih => intro i; obtain ⟨k, hk, e⟩ := ih (sb n (F n) i); exact ⟨k, ((mb n (F n)).id_le i).trans hk, e⟩
  have loc j : ∀ᵐ x ∂μ, x ∈ D j → ∃ w, Tendsto (fun i => u (φ i) x) atTop (𝓝 w) := by
    apply (ae_restrict_iff' (hD j)).1
    filter_upwards [conv j (F j)] with x ⟨w, hw⟩
    refine ⟨w, fun A hA => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.eventually hA)
    exact eventually_atTop.2 ⟨max N (j + 1), fun n hn => by
      obtain ⟨k, hk, e⟩ := tail (j + 1) n (le_of_max_le_right hn) n
      change u ((F n).1 n) x ∈ A; rw [e]; exact hN _ ((le_of_max_le_left hn).trans hk)⟩
  have ha : ∀ᵐ x ∂μ, Tendsto (fun i => u (φ i) x) atTop (𝓝 (limUnder atTop fun i => u (φ i) x)) := by
    filter_upwards [ae_all_iff.2 loc] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show x ∈ ⋃ j, D j by rw [cov]; trivial)
    exact tendsto_nhds_limUnder (hx j hj)
  obtain ⟨γ, _, ψ, hψ, lim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 μ) 0 1 (x := I ∘ φ) fun n => by
    change (I (φ n)).toStrongDual ∈ closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ)) 1
    rw [mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    change ‖I (φ n) f‖ ≤ 1 * ‖f‖; rw [pair, one_mul, L1.norm_eq_integral_norm]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (L1.integrable_coeFn f).norm (Eventually.of_forall fun _ => norm_nonneg _))
  refine ⟨φ ∘ ψ, fun x => limUnder atTop fun i => u (φ i) x, γ, hφ.comp hψ,
    by filter_upwards [ha] with x hx using hx.comp hψ.tendsto_atTop, lim, fun f hf => ?_⟩
  have hl := ((WeakDual.eval_continuous f).tendsto γ).comp lim
  exact ⟨ge_of_tendsto' hl fun i => by simp only [Function.comp_apply, pair]; exact integral_nonneg_of_ae (ae_restrict_of_ae hf),
    le_of_tendsto' hl fun i => by simp only [Function.comp_apply, pair]; exact setIntegral_le_integral (L1.integrable_coeFn f) hf⟩
