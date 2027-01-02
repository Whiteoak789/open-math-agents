import OMAStatements.S_arxiv_1911_03190_c2
import Mathlib

namespace OMAProof.S_arxiv_1911_03190_c2

open OMA.S_arxiv_1911_03190_c2

open Complex

lemma re_half (t : ℝ) : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp

lemma diffG {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have e : Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := by
    funext s; exact Gammaℝ_def s
  rw [e]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine DifferentiableAt.mul ?_ ?_
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
  · refine DifferentiableAt.comp s (differentiableAt_Gamma _ ?_) (by fun_prop)
    intro m h
    have h1 := congrArg Complex.re h
    have h2 : (s / 2).re = s.re / 2 := by simp
    rw [h2] at h1
    simp at h1
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith

noncomputable def Lg (t : ℝ) : ℂ := logDeriv Gammaℝ (1 / 2 + t * I)

lemma cont_line : Continuous fun t : ℝ => (1 / 2 + t * I : ℂ) := by fun_prop

lemma cont_Lg : Continuous Lg := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h1 : DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} :=
    fun s hs => (diffG hs).differentiableWithinAt
  have h2 : ContinuousOn (logDeriv Gammaℝ) {s : ℂ | 0 < s.re} := by
    have : logDeriv Gammaℝ = fun s => deriv Gammaℝ s / Gammaℝ s := by funext s; exact logDeriv_apply _ _
    rw [this]
    exact (h1.deriv hopen).continuousOn.div h1.continuousOn fun s hs => Gammaℝ_ne_zero_of_re_pos hs
  exact h2.comp_continuous cont_line (fun t => by simp)

noncomputable def hh (t : ℝ) : ℂ := Gammaℝ (1 / 2 + t * I)

lemma hh_ne (t : ℝ) : hh t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)

lemma deriv_hh (t : ℝ) : HasDerivAt hh (hh t * Lg t * I) t := by
  have h1 : HasDerivAt Gammaℝ (deriv Gammaℝ (1 / 2 + t * I)) (1 / 2 + t * I) :=
    (diffG (by simp)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 + t * I : ℂ)) I t := by
    have := ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (1 / 2 : ℂ)
    simpa using this
  have h3 := h1.comp t h2
  have e : hh t * Lg t * I = deriv Gammaℝ (1 / 2 + t * I) * I := by
    unfold Lg; rw [logDeriv_apply]
    change hh t * (_ / hh t) * I = _
    rw [mul_div_cancel₀ _ (hh_ne t)]
  rw [e]; exact h3

noncomputable def KK (t : ℝ) : ℂ := ∫ u in (0 : ℝ)..t, Lg u

lemma deriv_KK (t : ℝ) : HasDerivAt KK (Lg t) t :=
  (cont_Lg.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma theta_eq (t : ℝ) : theta t = (KK t).re := by
  have := reCLM.intervalIntegral_comp_comm (cont_Lg.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  simpa [theta, KK, Lg] using this

lemma cont_theta : Continuous theta := by
  have : theta = fun t => (KK t).re := funext theta_eq
  rw [this]
  exact continuous_re.comp (continuous_iff_continuousAt.2 fun t => (deriv_KK t).continuousAt)

lemma hh_eq (t : ℝ) : hh t = hh 0 * exp (KK t * I) := by
  have hd : ∀ t, HasDerivAt (fun t => hh t * exp (-(KK t * I))) 0 t := by
    intro t
    have h1 := (deriv_hh t).mul (((deriv_KK t).mul_const I).neg.cexp)
    exact h1.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have h0 : KK 0 = 0 := by simp [KK]
  simp only [h0, zero_mul, neg_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add]; simp

lemma hh_zero : ∃ r : ℝ, 0 < r ∧ hh 0 = r := by
  refine ⟨Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4), by positivity, ?_⟩
  have h1 : hh 0 = (Real.pi : ℂ) ^ (-(1 / 4 : ℂ)) * Gamma (1 / 4) := by
    unfold hh; rw [Gammaℝ_def]; norm_num
  rw [h1, ofReal_mul, ofReal_cpow Real.pi_pos.le, ← Gamma_ofReal]
  norm_num

lemma hh_polar (t : ℝ) : hh t = ‖hh t‖ * exp (theta t * I) := by
  obtain ⟨r, hr, h0⟩ := hh_zero
  have e : hh t = ((r * Real.exp (-(KK t).im) : ℝ) : ℂ) * exp (theta t * I) := by
    rw [hh_eq, h0, theta_eq, ofReal_mul, ofReal_exp, mul_assoc, ← exp_add]
    congr 2
    apply Complex.ext <;> simp
  have hn : ‖hh t‖ = r * Real.exp (-(KK t).im) := by
    rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]; exact e

lemma hh_conj (t : ℝ) : hh (-t) = (starRingEnd ℂ) (hh t) := by
  have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm
  unfold hh
  have e : ((1 / 2 + ((-t : ℝ) : ℂ) * I) : ℂ) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    simp [map_ofNat]
  have hc := cpow_conj (Real.pi : ℂ) (-(1 / 2 + t * I) / 2) harg
  rw [conj_ofReal] at hc
  rw [e, Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← hc]
  congr 2 <;> simp [map_ofNat]

lemma line_ne_one (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [re_half] at this; norm_num at this

lemma line_ne_zero (t : ℝ) : (1 / 2 + t * I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [re_half] at this; norm_num at this

lemma real_prod (t : ℝ) : (starRingEnd ℂ) (hh t * zetaLine t) = hh t * zetaLine t := by
  have h1 : ∀ t : ℝ, hh t * zetaLine t = completedRiemannZeta (1 / 2 + t * I) := by
    intro t
    unfold zetaLine
    rw [riemannZeta_def_of_ne_zero (line_ne_zero t)]
    exact mul_div_cancel₀ _ (hh_ne t)
  have h2 : zetaLine (-t) = (starRingEnd ℂ) (zetaLine t) := by
    unfold zetaLine; rw [← riemannZeta_conj]; congr 1; simp [map_ofNat]
  rw [map_mul, ← hh_conj, ← h2, h1, h1, ← completedRiemannZeta_one_sub]
  congr 1; push_cast; ring

lemma Z_eq (t : ℝ) : exp (theta t * I) * zetaLine t = hardyZ t := by
  have hn : (‖hh t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hh_ne t)
  have h1 := real_prod t
  rw [hh_polar t, mul_assoc, map_mul, conj_ofReal] at h1
  have h2 := mul_left_cancel₀ hn h1
  exact (conj_eq_iff_re.1 h2).symm

lemma gram_value {t : ℝ} {n : ℤ} (h : theta t = n * Real.pi) :
    zetaLine t = (((-1 : ℝ) ^ n * hardyZ t : ℝ) : ℂ) := by
  have h1 := Z_eq t
  have h2 : exp (theta t * I) = (-1 : ℂ) ^ n := by
    rw [h]; push_cast
    rw [mul_assoc, exp_int_mul, exp_pi_mul_I]
  rw [h2] at h1
  rw [ofReal_mul, ← h1]; push_cast
  rw [← mul_assoc, ← mul_zpow]; simp

lemma cont_Z : Continuous hardyZ := by
  unfold hardyZ
  refine continuous_re.comp (Continuous.mul ?_ ?_)
  · exact continuous_exp.comp ((continuous_ofReal.comp cont_theta).mul continuous_const)
  · refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + t * I : ℂ))
      (differentiableAt_riemannZeta (line_ne_one t)).continuousAt cont_line.continuousAt

lemma Z_zero {t : ℝ} : hardyZ t = 0 ↔ zetaLine t = 0 := by
  have h := Z_eq t
  constructor
  · intro h0; rw [h0, ofReal_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (exp_ne_zero _)
  · intro h0; rw [h0, mul_zero] at h; exact_mod_cast h.symm

lemma zero_between {a b : ℝ} {n : ℤ} (hab : a < b) (ha : theta a = n * Real.pi)
    (hb : theta b = (n + 1) * Real.pi) (h : 0 < (zetaLine a).re * (zetaLine b).re) :
    ∃ t ∈ Set.Ioo a b, zetaLine t = 0 := by
  have h1 := gram_value ha
  have h2 := gram_value (n := n + 1) (by push_cast; exact hb)
  rw [h1, h2, ofReal_re, ofReal_re, zpow_add₀ (by norm_num), zpow_one] at h
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_zpow]; simp
  have h3 : hardyZ a * hardyZ b < 0 := by
    have : (-1 : ℝ) ^ n * hardyZ a * ((-1 : ℝ) ^ n * -1 * hardyZ b) =
      -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (hardyZ a * hardyZ b)) := by ring
    rw [this, hsq] at h; linarith
  have hc : ContinuousOn hardyZ (Set.Icc a b) := cont_Z.continuousOn
  rcases mul_neg_iff.1 h3 with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' hab.le hc ⟨q, p⟩
    exact ⟨t, ht, Z_zero.1 h0⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hab.le hc ⟨p, q⟩
    exact ⟨t, ht, Z_zero.1 h0⟩

lemma zeros_finite (a b : ℝ) : {t : ℝ | t ∈ Set.Ico a b ∧ zetaLine t = 0}.Finite := by
  have hK : IsCompact ((fun t : ℝ => (1 / 2 + t * I : ℂ)) '' Set.Icc a b) :=
    isCompact_Icc.image cont_line
  have hf := hK.inter_riemannZetaZeros_finite
  refine Set.Finite.of_finite_image (f := fun t : ℝ => (1 / 2 + t * I : ℂ)) (hf.subset ?_) ?_
  · rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
    refine ⟨⟨t, Set.Ico_subset_Icc_self ht, rfl⟩, ?_⟩
    simp only [mem_riemannZetaZeros]
    exact h0
  · intro s _ t _ h
    have := congrArg Complex.im h
    simpa using this

lemma count_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    zeroCount a c = zeroCount a b + zeroCount b c := by
  unfold zeroCount
  rw [← Set.ncard_union_eq _ (zeros_finite a b) (zeros_finite b c)]
  · congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← Set.Ico_union_Ico_eq_Ico hab hbc]
    tauto
  · rw [Set.disjoint_left]
    rintro t ⟨h1, _⟩ ⟨h2, _⟩
    exact absurd h1.2 (not_lt.2 h2.1)

lemma count_sum (g : ℕ → ℝ) : ∀ M : ℕ, (∀ n < M, g n < g (n + 1)) →
    g 0 ≤ g M ∧ zeroCount (g 0) (g M) = ∑ n ∈ Finset.range M, zeroCount (g n) (g (n + 1)) := by
  intro M
  induction M with
  | zero => intro _; simp [zeroCount]
  | succ M ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun n hn => h n (by omega)
    have h3 := (h M (by omega)).le
    exact ⟨h1.trans h3, by rw [count_add h1 h3, h2, Finset.sum_range_succ]⟩

open Classical in
theorem final :
    (Continuous theta ∧ theta 0 = 0 ∧ ∀ t : ℝ, Complex.Gammaℝ (1 / 2 + t * Complex.I) =
      ‖Complex.Gammaℝ (1 / 2 + t * Complex.I)‖ * Complex.exp (theta t * Complex.I)) ∧
    (∀ t : ℝ, Complex.exp (theta t * Complex.I) * zetaLine t = hardyZ t) ∧
    (∀ (t : ℝ) (n : ℤ), theta t = n * Real.pi →
      zetaLine t = (((-1 : ℝ) ^ n * hardyZ t : ℝ) : ℂ)) ∧
    (∀ (a b : ℝ) (n : ℤ), a < b → theta a = n * Real.pi → theta b = (n + 1) * Real.pi →
      0 < (zetaLine a).re * (zetaLine b).re → ∃ t ∈ Set.Ioo a b, zetaLine t = 0) ∧
    (∀ (L : ℤ) (M : ℕ) (g : ℕ → ℝ), GramPoints L M g →
      2 * M ≤ ((Finset.range M).filter fun n => zeroCount (g n) (g (n + 1)) = 1).card +
        2 * ((Finset.range M).filter fun n =>
          (zetaLine (g n)).re * (zetaLine (g (n + 1))).re ≤ 0).card +
        zeroCount (g 0) (g M)) := by
  refine ⟨⟨cont_theta, by simp [theta], hh_polar⟩, Z_eq, fun t n h => gram_value h,
    fun a b n hab ha hb h => zero_between hab ha hb h, ?_⟩
  rintro L M g ⟨h1, h2⟩
  rw [(count_sum g M h1).2, Finset.card_filter, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have : 2 * M = ∑ _n ∈ Finset.range M, 2 := by simp [mul_comm]
  rw [this]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn := Finset.mem_range.1 hn
  by_cases hp : (zetaLine (g n)).re * (zetaLine (g (n + 1))).re ≤ 0
  · rw [if_pos hp]; omega
  · obtain ⟨t, ht, h0⟩ := zero_between (n := L + n) (h1 n hn)
      (by rw [h2 n hn.le]; push_cast; ring) (by rw [h2 (n + 1) hn]; push_cast; ring) (not_le.1 hp)
    have hpos : 0 < zeroCount (g n) (g (n + 1)) :=
      (Set.ncard_pos (zeros_finite _ _)).2 ⟨t, Set.Ioo_subset_Ico_self ht, h0⟩
    split_ifs <;> omega

end OMAProof.S_arxiv_1911_03190_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190_c2.main := @OMAProof.S_arxiv_1911_03190_c2.final
