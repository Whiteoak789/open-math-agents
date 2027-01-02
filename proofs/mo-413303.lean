import OMAStatements.S_mo_413303

namespace OMA.S_mo_413303

open Set MeasureTheory
open scoped ENNReal

private theorem rat_mul_sub (r : ℚ) (x : ℝ) :
    |(r.den : ℝ) * x - (r.num : ℝ)| = (r.den : ℝ) * |x - (r : ℝ)| := by
  rw [Rat.cast_def, ← Nat.abs_cast r.den, ← abs_mul, Nat.abs_cast]
  field_simp

private theorem singular (p B η : ℝ) (hp : 2 < p) (hB : 0 < B) (hη : 0 < η) :
    ¬ IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p)) (Ioo (-η) η) := by
  intro h
  have ht : 0 < min η (B ^ 4)⁻¹ := lt_min hη (by positivity)
  have hi : IntegrableOn (fun x : ℝ => x ^ (-p) * (B ^ 4) ^ (-p)) (Ioo 0 (min η (B ^ 4)⁻¹)) := by
    refine (h.mono_set (Ioo_subset_Ioo (by linarith) (min_le_left _ _))).congr_fun (fun x hx => ?_)
      measurableSet_Ioo
    have hx₁ : x * B ^ 4 ≤ 1 := (le_div_iff₀ (by positivity)).1
      (by simpa using hx.2.le.trans (min_le_right _ _))
    simp only [abs_of_pos hx.1, min_eq_right hx₁, Real.mul_rpow hx.1.le (pow_nonneg hB.le 4)]
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff ht).1
    ((integrable_mul_const_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1 hi)]

private def approx (B : ℝ) (r : ℚ) (x : ℝ) : Prop :=
  (r.den : ℝ) ≤ B ^ 2 ∧ |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * B ^ 2) ∧
    0 ≤ r.num ∧ r.num ≤ (r.den : ℤ)

private theorem approx_exists (B x : ℝ) (hB : 2 ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ r : ℚ, approx B r x := by
  have hb2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le x
    (Nat.floor_pos.2 (show 1 ≤ B ^ 2 by linarith))
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have ha : |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * B ^ 2) := by
    refine hr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [mul_comm]
    gcongr
    exact (Nat.lt_floor_add_one _).le
  have he : |(r.den : ℝ) * x - (r.num : ℝ)| < 1 := by
    rw [rat_mul_sub, ← lt_div_iff₀' hd]
    exact ha.trans_lt (one_div_lt_one_div_of_lt hd (lt_mul_of_one_lt_right hd (by linarith)))
  obtain ⟨h₁, h₂⟩ := abs_lt.1 he
  refine ⟨r, (Nat.le_floor_iff (by positivity)).1 hden, ha, Int.lt_add_one_iff.1 ?_,
    Int.lt_add_one_iff.1 ?_⟩
  · exact_mod_cast (show (0 : ℝ) < r.num + 1 by linarith [mul_nonneg hd.le hx.1])
  · exact_mod_cast (show (r.num : ℝ) < r.den + 1 by linarith [mul_le_of_le_one_right hd.le hx.2])

private theorem weyl_le {B x : ℝ} {r : ℚ} (hB : 2 ≤ B) (h : approx B r x) :
    weyl B r x ≤ 3 / height B r x := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hb4 : 0 < B ^ 4 := by positivity
  have hx : (r.den : ℝ) * |x - (r : ℝ)| ≤ (B ^ 2)⁻¹ :=
    (le_div_iff₀' hd).1 (h.2.1.trans_eq (by ring))
  have hi : (B ^ 2)⁻¹ ≤ (height B r x)⁻¹ :=
    inv_anti₀ (lt_max_of_lt_left hd) <| max_le h.1 <| by
      rw [rat_mul_sub]
      exact (mul_le_mul_of_nonneg_left hx hb4.le).trans_eq (by field_simp)
  have hi3 : (B ^ 3)⁻¹ ≤ (B ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hi4 : (r.den : ℝ) / B ^ 4 ≤ (B ^ 2)⁻¹ := (div_le_iff₀ hb4).2 (h.1.trans_eq (by field_simp))
  unfold weyl
  rw [div_eq_mul_inv 3]
  linarith [(max_le hx hi4).trans hi, hi3.trans hi]

private def band (B L : ℝ) : Set ℝ :=
  ⋃ r : ℚ, {x | approx B r x ∧ L ≤ height B r x ∧ height B r x ≤ 2 * L}

private theorem band_volume {B L : ℝ} (hB : 2 ≤ B) (hL : 0 ≤ L) :
    volume (band B L) ≤ ENNReal.ofReal (16 * L ^ 2 / B ^ 4) := by
  have hsub : band B L ⊆ ⋃ q ∈ Finset.Ioc 0 ⌊2 * L⌋₊, ⋃ a ∈ Finset.Icc (0 : ℤ) q,
      Metric.closedBall ((a : ℝ) / q) (2 * L / (q * B ^ 4)) := by
    intro x hx
    obtain ⟨r, hr, _, hu⟩ := mem_iUnion.mp hx
    simp only [mem_iUnion]
    refine ⟨r.den, Finset.mem_Ioc.2 ⟨r.pos, Nat.le_floor ((le_max_left _ _).trans hu)⟩,
      r.num, Finset.mem_Icc.2 hr.2.2, ?_⟩
    have := (le_max_right _ _).trans hu
    rw [rat_mul_sub] at this
    rw [Metric.mem_closedBall, Real.dist_eq, ← Rat.cast_def, le_div_iff₀]
    · linarith
    · have := r.pos
      positivity
  have hsq (q : ℕ) (hq : q ∈ Finset.Ioc 0 ⌊2 * L⌋₊) : volume (⋃ a ∈ Finset.Icc (0 : ℤ) q,
      Metric.closedBall ((a : ℝ) / q) (2 * L / (q * B ^ 4))) ≤ ENNReal.ofReal (8 * L / B ^ 4) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ioc.1 hq).1
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [Real.volume_closedBall, Finset.sum_const, Int.card_Icc, sub_zero,
      Int.toNat_natCast_add_one]
    rw [← ENNReal.ofReal_nsmul]
    apply ENNReal.ofReal_le_ofReal
    rw [nsmul_eq_mul, Nat.cast_add_one]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hL]
  refine (measure_mono hsub).trans <| (measure_biUnion_finset_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ _ hsq).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq (by ring)

private theorem minor_covered {B T : ℝ} (hB : 2 ≤ B) (hT : 0 < T) :
    minor B T ⊆ ⋃ k : ℕ, band B (T * 2 ^ k) := by
  intro x hx
  obtain ⟨r, hr⟩ := approx_exists B x hB hx.1
  have hheight : T < height B r x := by
    by_contra! h
    have hh := (le_max_right _ _).trans h
    rw [rat_mul_sub] at hh
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    exact hx.2 ⟨r, (le_max_left _ _).trans h, (le_div_iff₀' (by positivity)).2
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hd) (by positivity)).trans hh)⟩
  obtain ⟨k, hkl, hku⟩ := exists_nat_pow_near ((one_le_div hT).2 hheight.le) one_lt_two
  rw [le_div_iff₀' hT] at hkl
  rw [div_lt_iff₀' hT, pow_succ'] at hku
  exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨r, hr, hkl, by linarith⟩⟩

private theorem band_integral {p B A L : ℝ} {S : ℝ → ℂ}
    (hp : 2 < p) (hB : 2 ≤ B) (hL : 0 < L) (hA : 0 ≤ A)
    (hS : ∀ (r : ℚ) (x : ℝ), approx B r x → ‖S x‖ ≤ A * (weyl B r x) ^ p) :
    (∫⁻ x in band B L, ENNReal.ofReal ‖S x‖) ≤
      ENNReal.ofReal (16 * (3 : ℝ) ^ p * A * B ^ (-4 : ℝ) * L ^ (2 - p)) := by
  have hpoint : ∀ x ∈ band B L, ENNReal.ofReal ‖S x‖ ≤ ENNReal.ofReal (A * (3 / L) ^ p) := by
    intro x h
    obtain ⟨r, hr, hl, _⟩ := mem_iUnion.mp h
    exact ENNReal.ofReal_le_ofReal ((hS r x hr).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by unfold weyl height; positivity)
        ((weyl_le hB hr).trans (div_le_div_of_nonneg_left (by norm_num) hL hl)) (by linarith)) hA))
  refine (setLIntegral_mono measurable_const hpoint).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl (band_volume hB hL.le)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow (by norm_num) hL.le, Real.rpow_neg (by positivity : 0 ≤ B), Real.rpow_sub hL]
  norm_num
  ring

end OMA.S_mo_413303

open OMA.S_mo_413303 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_413303.main := by
  intro n hn p
  have hp : 2 < p := (lt_div_iff₀ (by norm_num)).2 (by norm_num [hn])
  refine ⟨fun B η hB hη => singular _ B η hp hB hη, fun B Δ hB hΔ hΔ₁ => ?_,
    fun B Δ ε K S hB _ hK hS => ?_⟩
  · have hT : 1 ≤ B ^ Δ := Real.one_le_rpow (by linarith) hΔ.le
    have hTB : B ^ Δ ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B) hΔ₁.le
    generalize B ^ Δ = T at hT hTB ⊢
    obtain ⟨r, hnum, hden⟩ : ∃ r : ℚ, r.num = 1 ∧ r.den = ⌊T⌋₊ + 1 :=
      ⟨⟨1, _, by omega, by simp⟩, rfl, rfl⟩
    have hqlo : T < r.den := by
      rw [hden]
      exact_mod_cast Nat.lt_floor_add_one T
    have hqB : (r.den : ℝ) < B ^ 2 := by
      have := Nat.floor_le (show 0 ≤ T by linarith)
      rw [hden]
      push_cast
      nlinarith
    have hrd : (0 : ℝ) < r.den := by linarith
    have hr : (r : ℝ) = 1 / r.den := by rw [Rat.cast_def, hnum, Int.cast_one]
    have hr2 : (r : ℝ) ≤ 1 / 2 := by
      have : 2 ≤ r.den := by
        have := Nat.floor_pos.2 hT
        omega
      rw [hr]
      exact one_div_le_one_div_of_le two_pos (by exact_mod_cast this)
    have hgap : 0 < 1 / (r.den * T) - T / B ^ 4 := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_lt_mul hqB (pow_le_pow_left₀ (by positivity) hTB 2) (by positivity) (sq_nonneg B)]
    obtain ⟨η, hη, hsub⟩ : ∃ η : ℝ, 0 < η ∧ Ioo (-η) η ⊆ minorOffsets B T r := by
      refine ⟨min (1 / (r.den * B ^ 2)) (1 / (r.den * T) - T / B ^ 4),
        lt_min (by positivity) hgap, fun z hz => ?_⟩
      have ⟨hzb, hzg⟩ := lt_min_iff.1 (abs_lt.2 hz)
      have hzr : |z| ≤ r := by
        rw [hr]
        exact hzb.le.trans (one_div_le_one_div_of_le hrd
          (le_mul_of_one_le_right hrd.le (one_le_pow₀ (by linarith))))
      refine ⟨hzb.le, ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩, ?_⟩
      rintro ⟨s, hs, hsx⟩
      have hrs : r ≠ s := fun h => hqlo.not_ge (h ▸ hs)
      have hsep : 1 / (r.den * T) ≤ |(r : ℝ) - s| := by
        rw [← Rat.cast_sub, Rat.cast_def, abs_div, Nat.abs_cast]
        refine div_le_div₀ (abs_nonneg _) ?_ (by exact_mod_cast (r - s).pos)
          ((mul_le_mul_of_nonneg_left hs hrd.le).trans' (by
            exact_mod_cast Nat.le_of_dvd (Nat.mul_pos r.pos s.pos) (Rat.sub_den_dvd r s)))
        exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.2 (sub_ne_zero.2 hrs))
      have := abs_sub_le (r : ℝ) (r + z) s
      rw [sub_add_cancel_left, abs_neg] at this
      linarith
    refine ⟨r, hnum, hden, hqlo, hqB.le, ⟨η, hη, hsub⟩, ?_⟩
    by_contra h
    exact singular _ B η hp (by positivity) hη (IntegrableOn.mono_set
      ((lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun z => Real.rpow_nonneg (le_min zero_le_one (by positivity)) _)).1 h) hsub)
  · have hB0 : 0 < B := by positivity
    have hT : 0 < B ^ Δ := by positivity
    have hρ : (2 : ℝ) ^ (2 - p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine (lintegral_mono_set (minor_covered hB hT)).trans <| (lintegral_iUnion_le _ _).trans <|
      (ENNReal.tsum_le_tsum fun k => band_integral hp hB (by positivity) (by positivity)
        fun r x hr => hS r x hr.1 hr.2.1).trans_eq ?_
    simp_rw [Real.mul_rpow hT.le (pow_nonneg zero_le_two _), ← Real.rpow_pow_comm zero_le_two,
      ← mul_assoc]
    refine (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hρ).mul_left _)).symm.trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ]
    congr 1
    rw [show (n : ℝ) - 4 - Δ * (p - 2) + ε = (n + ε) + -4 + Δ * (2 - p) by ring]
    simp only [Real.rpow_add hB0, Real.rpow_mul hB0.le]
    ring
