import OMAStatements.S_mo_488279
import Mathlib

/-!
# Exponential integrability of the overlap function (Córdoba and Fefferman, Remark 1)

Proof of the claim of https://mathoverflow.net/questions/488279. Write `U = ⋃ R_k` and
`N = ∑ χ_{R_k}`, let `A` be the weak type constant and `K > 8 A` a natural number. The argument is
direct: no interpolation, no duality, no series expansion of the exponential.

* Dyadic decomposition (`dyadic`): if `ρ ≤ r ≤ w`, then for all `q` and `I`,
  `ρ ≤ q^I w + ∑_{i<I} q^i w [q^{i+1} r < ρ]`.
* Disjoint parts: the sets `E_j = disjointed R j` satisfy `μ(R_j) ≤ 2 μ(E_j)` by property P1.
* Weak type for indicators (`weak`): `t ∑ μ(E_j) ≤ A μ(F)`, the sum being over the `j` with
  `t μ(R_j) < μ(R_j ∩ F)`.
* Level sets: `G_I = U ∩ {N ≥ I K + 1}` satisfies `μ(G_I) ≤ 4^{-I} · 2 μ(U)`. Apply the
  decomposition with `q = 1/4`, `ρ = μ(R_j ∩ G_I)`, `r = μ(R_j)`, `w = 2 μ(E_j)` and sum over `j`.
* Conclusion: with `c = log 2 / K` one has `exp(c N) ≤ ∑_I 2^{I+1} χ_{G_I}` on `U`, and the
  integral of the right-hand side is at most `∑_I 2^{-I} · 4 μ(U) = 8 μ(U)`.
-/

open MeasureTheory Finset in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_488279.main := by
  classical
  intro B hmeas hcover ⟨A, hA⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * A)
  have hK0 : 0 < K := Nat.cast_pos.1 (pos_of_gt hK)
  have dyadic : ∀ {ρ r w : ℝ≥0∞}, ρ ≤ r → r ≤ w → ∀ q I,
      ρ ≤ q ^ I * w + ∑ i ∈ range I, if q ^ (i + 1) * r < ρ then q ^ i * w else 0 := by
    intro ρ r w h h' q I
    induction I with
    | zero => simpa using h.trans h'
    | succ I ih =>
      rw [sum_range_succ]
      split_ifs with hc
      · exact ih.trans ((add_comm _ _).le.trans le_add_self)
      · exact (not_lt.1 hc).trans (le_add_right (by gcongr))
  refine ⟨Real.log 2 / K, by positivity, 8, by norm_num, fun n R hRB hP => ?_⟩
  have hm j := hmeas _ (hRB j)
  have hc : IsCompact (⋃₀ B) := hcover ▸ isCompact_Icc.prod isCompact_Icc
  have hfin : ∀ s ⊆ ⋃ k, R k, volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top hc.measure_lt_top.ne
      (measure_mono (hs.trans (Set.iUnion_subset fun j => Set.subset_sUnion_of_mem (hRB j))))
  have hEs (J : Finset (Fin n)) :
      ∑ j ∈ J, volume (disjointed R j) = volume (⋃ j ∈ J, disjointed R j) :=
    (measure_biUnion_finset ((disjoint_disjointed R).set_pairwise _)
      fun j _ => disjointedRec (fun _ _ h => h.diff (hm _)) (hm j)).symm
  have hE j : volume (R j) ≤ 2 * volume (disjointed R j) := by
    have h := (measure_le_inter_add_sdiff volume (R j) (⋃ k, ⋃ (_ : k < j), R k)).trans
      (add_le_add (hP j) le_rfl)
    have e : R j \ ⋃ k, ⋃ (_ : k < j), R k = disjointed R j := by
      simp [disjointed_apply, sup_set_eq_biUnion]
    rw [e, one_div, ← ENNReal.div_eq_inv_mul] at h
    have := tsub_le_iff_left.2 h
    rwa [ENNReal.sub_half (hfin _ (Set.subset_iUnion R j)),
      ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top] at this
  have weak : ∀ F, MeasurableSet F → volume F ≠ ⊤ → ∀ t : ℝ≥0∞, t ≠ ⊤ →
      t * ∑ j with t * volume (R j) < volume (R j ∩ F), volume (disjointed R j)
        ≤ A * volume F := by
    intro F hF hFf t ht
    lift t to NNReal using ht
    have hn y : ‖F.indicator (fun _ => (1 : ℝ)) y‖ₑ = F.indicator 1 y := by
      simp [enorm_indicator_eq_indicator_enorm, Pi.one_def]
    rw [hEs]
    refine le_trans ?_ ((hA _ ((integrableOn_const (C := (1 : ℝ)) hFf).integrable_indicator hF) t).trans_eq
      (by simp_rw [hn, lintegral_indicator_one hF]))
    gcongr
    refine Set.iUnion₂_subset fun j hj x hx => show (t : ℝ≥0∞) < _ from lt_of_lt_of_le ?_
      (le_iSup₂_of_le (R j) (hRB j) (le_iSup_of_le (disjointed_subset R j hx) le_rfl))
    rw [setLAverage_eq]
    simp_rw [hn, lintegral_indicator_one hF, Measure.restrict_apply hF]
    rw [Set.inter_comm]
    exact (ENNReal.lt_div_iff_mul_lt (.inr ENNReal.coe_ne_top)
      (.inl (hfin _ (Set.subset_iUnion R j)))).2 (mem_filter.1 hj).2
  have hNm : Measurable fun x => ∑ k, (R k).indicator (1 : ℝ × ℝ → ℝ≥0∞) x :=
    Finset.measurable_sum _ fun k _ => measurable_one.indicator (hm k)
  let G I := (⋃ k, R k) ∩ {x | ((I * K + 1 : ℕ) : ℝ≥0∞) ≤ ∑ k, (R k).indicator 1 x}
  have hGm I : MeasurableSet (G I) :=
    (MeasurableSet.iUnion hm).inter (measurableSet_le measurable_const hNm)
  have hG I : volume (G I) ≤ 4⁻¹ ^ I * (2 * volume (⋃ k, R k)) := by
    have hGf := hfin (G I) Set.inter_subset_left
    refine (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (I * K)) hGf)).1 ?_
    have h := setLIntegral_mono (μ := volume) (s := G I) hNm fun x hx => hx.2
    rw [setLIntegral_const, lintegral_finsetSum _ fun j _ => measurable_one.indicator (hm j),
      Nat.cast_add_one, add_one_mul] at h
    refine h.trans ?_
    simp_rw [lintegral_indicator_one (hm _), Measure.restrict_apply (hm _)]
    refine (sum_le_sum fun j _ =>
      dyadic (measure_mono Set.inter_subset_left) (hE j) 4⁻¹ I).trans ?_
    rw [sum_add_distrib, sum_comm, ← mul_sum, ← mul_sum, add_comm, hEs]
    refine add_le_add ((sum_le_card_nsmul _ _ (K * volume (G I)) fun i _ => ?_).trans_eq
      (by simp [mul_assoc])) (by
        gcongr
        simp [disjointed_subset])
    rw [← sum_filter, ← mul_sum, ← mul_sum,
      show (4⁻¹ : ℝ≥0∞) ^ i = 4 * 4⁻¹ ^ (i + 1) by
        rw [pow_succ', ENNReal.mul_inv_cancel_left] <;> simp,
      mul_mul_mul_comm]
    refine (mul_le_mul' le_rfl (weak _ (hGm I) hGf _ (by simp))).trans ?_
    rw [← mul_assoc]
    gcongr
    norm_num
    exact_mod_cast hK.le
  refine (setLIntegral_mono (g := fun x => ∑' I, (G I).indicator (fun _ => 2 ^ (I + 1)) x)
    (Measurable.tsum fun I => measurable_const.indicator (hGm I)) fun x hx => ?_).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
  · have h0 : 0 < #{k | x ∈ R k} := card_pos.2 (by simpa [filter_nonempty_iff] using hx)
    have h1 : ∑ k, (R k).indicator (fun _ => (1 : ℝ)) x = #{k | x ∈ R k} := by
      simp [Set.indicator_apply]
    have h2 : ∑ k, (R k).indicator (1 : ℝ × ℝ → ℝ≥0∞) x = #{k | x ∈ R k} := by
      simp [Set.indicator_apply]
    set m := #{k | x ∈ R k}
    have h : m ≤ ((m - 1) / K + 1) * K := by
      have := Nat.lt_div_mul_add (a := m - 1) hK0
      rw [add_one_mul]
      omega
    refine le_trans ?_ (ENNReal.le_tsum ((m - 1) / K))
    rw [h1, Set.indicator_of_mem]
    · refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ (2 : ℝ) ^ ((m - 1) / K + 1))).trans_eq
        (by simp [ENNReal.ofReal_pow])
      rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, div_mul_comm]
      gcongr
      exact (div_le_iff₀ (by positivity)).2 (by exact_mod_cast h)
    · have := Nat.div_mul_le_self (m - 1) K
      exact ⟨hx, (Nat.cast_le.2 (by omega : (m - 1) / K * K + 1 ≤ m)).trans_eq h2.symm⟩
  · rw [lintegral_tsum fun I => (measurable_const.indicator (hGm I)).aemeasurable]
    simp_rw [lintegral_indicator_const (hGm _)]
    calc _ ≤ ∑' I, 2⁻¹ ^ I * (4 * volume (⋃ k, R k)) := ENNReal.tsum_le_tsum fun I => by
          rw [show (2⁻¹ : ℝ≥0∞) = 2 * 4⁻¹ by
            rw [← ENNReal.toReal_eq_toReal_iff'] <;> norm_num [ENNReal.mul_eq_top]]
          refine (mul_le_mul' le_rfl (hG I)).trans_eq ?_
          ring
      _ = _ := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ← mul_assoc]
          norm_num
