import OMAReductions.R_mo_411943_R1_H2_R1

/-!
# A uniform bound on shrinking circles under RH

Statement by @romechenko. Reductions by @green1052 and @GTXFerrari.
Proof of mo-411943.R1.H2.R1.H2 by @deetilya.

We first obtain a polynomial bound for zeta by subtracting the integral of
the fractional part. At large heights, center three concentric disks at
real part 2. RH gives a logarithm inside the disk tangent to the critical
line. Two Borel–Carathéodory bounds and Hadamard interpolation give a small
power bound just inside that disk. Interpolating zeta itself extends the
estimate past the line without requiring a logarithm there. At low heights
the polynomial bound suffices directly.
-/

open MeasureTheory Filter Set Topology Asymptotics Metric
open Complex.HadamardThreeLines

noncomputable section
namespace ZetaCircle

/- The fractional part contributes a Mellin transform holomorphic in the open
right half-plane. Subtract the pole before applying analytic continuation. -/

private def cutoff : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x => (x : ℂ) - (⌊x⌋₊ : ℂ))

private lemma cutoff_le (x : ℝ) : ‖cutoff x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have h₁ : 1 < x := hx
    rw [cutoff, indicator_of_mem hx, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
        (by linarith : 0 ≤ x)))]
    linarith [Nat.lt_floor_add_one x]
  · simp [cutoff, indicator_of_notMem hx]

private lemma cutoff_integrable : LocallyIntegrableOn cutoff (Ioi 0) := by
  have hm : Measurable cutoff := by
    apply Measurable.indicator _ measurableSet_Ioi
    exact Complex.continuous_ofReal.measurable.sub
      ((measurable_of_countable (fun n : ℕ => (n : ℂ))).comp measurable_id.nat_floor)
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K _ hK
  exact IntegrableOn.of_bound hK.measure_lt_top hm.aestronglyMeasurable 1
    (Eventually.of_forall cutoff_le)

private lemma cutoff_top : cutoff =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun x => by simpa using cutoff_le x

private lemma cutoff_bot (b : ℝ) : cutoff =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  apply IsBigO.of_bound 1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx
  have h : x ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
  simp only [cutoff, indicator_of_notMem h, norm_zero, one_mul]
  exact norm_nonneg _

private def correction (s : ℂ) := mellin cutoff (-s)

private lemma correction_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ correction s := by
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    cutoff_integrable cutoff_top (by simpa using hs) (cutoff_bot _)
    (by rw [Complex.neg_re]; linarith)
  exact hd.comp s (differentiableAt_id.neg)

private lemma correction_eq (s : ℂ) :
    correction s = ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - 1) * cutoff x := by
  unfold correction mellin
  simp only [smul_eq_mul]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  intro x hx
  rw [cutoff, indicator_of_notMem hx.2, mul_zero]

private lemma correction_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * cutoff x) (Ioi 1) := by
  have hi := mellinConvergent_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    cutoff_integrable cutoff_top (by simpa using hs) (cutoff_bot _)
    (by rw [Complex.neg_re]; linarith)
  simp only [MellinConvergent, smul_eq_mul] at hi
  exact hi.mono_set (Ioi_subset_Ioi (by norm_num))

private lemma correction_le {s : ℂ} (hs : 1/4 ≤ s.re) : ‖correction s‖ ≤ 4 := by
  rw [correction_eq]
  have hex : (-5/4 : ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ x : ℝ in Ioi 1, x ^ (-5/4 : ℝ) := by
      apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hex one_pos)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 1 < x := hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
      apply (mul_le_of_le_one_right (by positivity) (cutoff_le x)).trans
      apply Real.rpow_le_rpow_of_exponent_le hx'.le
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    _ = 4 := by rw [integral_Ioi_rpow_of_lt hex one_pos, Real.one_rpow]; norm_num

private lemma zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ x : ℝ in Ioi 1, (⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖)
      =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun n => by simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' _ zero_le_one hs hO]
  simp [Nat.card_Icc]

private lemma zeta_formula {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ((s - 1)⁻¹ - correction s) := by
  have he : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have hI : (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt he one_pos, Complex.ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div]
  rw [zeta_floor hs, ← hI, correction_eq,
    ← integral_sub (integrableOn_Ioi_cpow_of_lt he one_pos)
      (correction_integrable (by linarith : 0 < s.re))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 1 < x := hx
  have hx0 := Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0)
  have hpow : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
    calc
      _ = (x : ℂ) ^ ((-s - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  dsimp only
  rw [cutoff, indicator_of_mem hx, hpow, show -(s + 1) = -s - 1 by ring]
  ring

private lemma zeta_regular {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = 1 - s * correction s := by
  let U := {z : ℂ | 0 < z.re}
  have h₁ : AnalyticOnNhd ℂ riemannZeta₀ U :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd (Complex.isOpen_re_gt 0)
  have h₂ : AnalyticOnNhd ℂ (fun z => 1 - z * correction z) U := by
    apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt 0)
    intro z hz
    exact (differentiableAt_const (1 : ℂ) |>.sub
      (differentiableAt_id.mul (correction_diff hz))).differentiableWithinAt
  have h₂U : (2 : ℂ) ∈ U := by simp [U]
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    (convex_halfSpace_re_gt 0).isPreconnected h₂U ?_ hs
  filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
  have hz' : 1 < z.re := hz
  have hn : z ≠ 1 := by rintro rfl; simp at hz'
  rw [riemannZeta₀, if_neg hn, zeta_formula hz']
  have hne := sub_ne_zero.mpr hn
  field_simp
  ring

private lemma zeta_coarse {s : ℂ} (hs : 1/4 ≤ s.re) (hd : 1/4 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 8 * ‖s‖ := by
  have hp : 0 < ‖s - 1‖ := by linarith
  have hn : s - 1 ≠ 0 := norm_pos_iff.mp hp
  have hi : ‖(s - 1)⁻¹‖ ≤ 4 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
    linarith
  have he : riemannZeta s = s * ((s - 1)⁻¹ - correction s) := by
    rw [riemannZeta_eq_inv_sub_add (sub_ne_zero.mp hn), zeta_regular (by linarith)]
    field_simp
    ring
  rw [he, norm_mul, mul_comm (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith [correction_le hs])

/-- On the far right one can choose a bounded logarithm at each point using
the absolutely convergent series for the logarithm of the Euler product. -/
private lemma right_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 3/2 ≤ s.re →
      ∃ A : ℂ, Complex.exp A = riemannZeta s ∧ ‖A‖ ≤ K := by
  let g : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) / Real.log n
  have hg (n : ℕ) (_hn : n ≠ 0) : ‖g n‖ ≤ 1 := by
    have hn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hb : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
      ArithmeticFunction.vonMangoldt_le_log
    simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
      abs_of_nonneg (hn.trans hb)]
    exact div_le_one_of_le₀ hb (hn.trans hb)
  let s₀ := ((3/2 : ℝ) : ℂ)
  have hs₀ : s₀.re = 3/2 := Complex.ofReal_re _
  have hsum : Summable (LSeries.term g s₀) :=
    LSeriesSummable_of_bounded_of_one_lt_re hg (by rw [hs₀]; norm_num)
  let C := ∑' n, ‖LSeries.term g s₀ n‖
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 + C, by linarith, ?_⟩
  intro s hs
  refine ⟨LSeries g s, riemannZeta_eq_exp_LSeries (by linarith : 1 < s.re), ?_⟩
  have hs' : s₀.re ≤ s.re := hs₀.le.trans hs
  have h : ‖LSeries g s‖ ≤ C :=
    tsum_of_norm_bounded hsum.norm.hasSum (LSeries.norm_term_le_of_re_le_re g hs')
  linarith

private def weight (r m R : ℝ) : ℝ :=
  (Real.log m - Real.log r) / (Real.log R - Real.log r)

private lemma weight_mem {r m R : ℝ} (hr : 0 < r) (hm : r < m) (hR : m < R) :
    0 < weight r m R ∧ weight r m R < 1 := by
  have h₁ := Real.log_lt_log hr hm
  have h₂ := Real.log_lt_log (hr.trans hm) hR
  have h₃ := sub_pos.mpr (h₁.trans h₂)
  exact ⟨div_pos (sub_pos.mpr h₁) h₃, (div_lt_one h₃).mpr (by linarith)⟩

/-- Apply three lines to the exponential map contracted by the chosen displacement.
The conclusion includes every point of the middle disk, even its center. -/
private lemma interpolate {r m R P Q : ℝ} {F : ℂ → ℂ} (hr : 0 < r) (hm : r < m) (hR : m < R)
    (hd : DifferentiableOn ℂ F (closedBall 0 R))
    (hP : ∀ w : ℂ, ‖w‖ ≤ r → ‖F w‖ ≤ P) (hQ : ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ Q)
    (w : ℂ) (hw : ‖w‖ ≤ m) :
    ‖F w‖ ≤ P ^ (1 - weight r m R) * Q ^ weight r m R := by
  let φ : ℂ → ℂ := fun z => w / (m : ℂ) * Complex.exp z
  have hm₀ := hr.trans hm
  have hR₀ := hm₀.trans hR
  have hmap (z : ℂ) {x : ℝ} (hx : 0 < x) (hz : z.re ≤ Real.log x) : ‖φ z‖ ≤ x := by
    have he := Real.exp_le_exp.mpr hz
    rw [Real.exp_log hx] at he
    unfold φ
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hm₀, Complex.norm_exp]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (div_le_one_of_le₀ hw hm₀.le)).trans he
  have h₁ := Real.log_lt_log hr hm
  have h₂ := Real.log_lt_log hm₀ hR
  have hφ : MapsTo φ (verticalClosedStrip (Real.log r) (Real.log R)) (closedBall 0 R) :=
    fun z hz => mem_closedBall_zero_iff.mpr (hmap z hR₀ hz.2)
  have hc : DiffContOnCl ℂ (F ∘ φ) (verticalStrip (Real.log r) (Real.log R)) := by
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo (h₁.trans h₂).ne]
    exact hd.comp (by unfold φ; fun_prop) hφ
  have hb : BddAbove ((norm ∘ (F ∘ φ)) '' verticalClosedStrip (Real.log r) (Real.log R)) := by
    refine ⟨Q, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hQ _ (hmap z hR₀ hz.2)
  have hu : (Real.log m : ℂ) ∈ verticalClosedStrip (Real.log r) (Real.log R) :=
    ⟨h₁.le, h₂.le⟩
  have hi := norm_le_interp_of_mem_verticalClosedStrip' (a := P) (b := Q)
    (h₁.trans h₂) hu hc hb
    (fun z hz => hP _ (hmap z hr (le_of_eq (show z.re = Real.log r from hz))))
    (fun z hz => hQ _ (hmap z hR₀ (le_of_eq (show z.re = Real.log R from hz))))
  have he : φ (Real.log m) = w := by
    unfold φ
    rw [← Complex.ofReal_exp, Real.exp_log hm₀, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm₀.ne')]
  rw [Function.comp_apply, he, Complex.ofReal_re] at hi
  exact hi

/-- Normalize a holomorphic logarithm on a ball by prescribing its value at zero. -/
private lemma log_on_ball {b : ℝ} (hb : 0 < b) {Z : ℂ → ℂ} {A : ℂ}
    (hd : DifferentiableOn ℂ Z (ball 0 b)) (hn : ∀ w ∈ ball (0 : ℂ) b, Z w ≠ 0)
    (ha : Complex.exp A = Z 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 b) ∧ F 0 = A ∧
      ∀ w ∈ ball (0 : ℂ) b, Complex.exp (F w) = Z w := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) b := mem_ball_self hb
  have hsc : IsSimplyConnected (ball (0 : ℂ) b) := by
    let : ContractibleSpace (ball (0 : ℂ) b) := (convex_ball (0 : ℂ) b).contractibleSpace ⟨0, h0⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball (0 : ℂ) b))
  obtain ⟨V, hV, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hd.continuousOn (by rintro ⟨w, hw, e⟩; exact hn w hw e)
  have hVd : DifferentiableOn ℂ V (ball 0 b) := by
    intro w hw
    have hu := isOpen_ball.mem_nhds hw
    have hcomp : Complex.exp ∘ V =ᶠ[𝓝 w] Z := eventually_of_mem hu fun _ hx => he hx
    exact (HasDerivAt.of_comp_left (hV.continuousAt hu) (Complex.hasDerivAt_exp (V w))
      (hd.differentiableAt hu).hasDerivAt (Complex.exp_ne_zero _) hcomp).differentiableAt.differentiableWithinAt
  refine ⟨fun w => V w - V 0 + A, (hVd.sub_const _).add_const _, by simp, ?_⟩
  intro w hw
  have he₀ : Complex.exp (V 0) = Z 0 := he h0
  have hew : Complex.exp (V w) = Z w := he hw
  rw [Complex.exp_add, Complex.exp_sub, hew, he₀, ha, div_mul_cancel₀ _ (hn _ h0)]

private lemma small_log {F : ℂ → ℂ} {K : ℝ} (hK : 0 < K) (h₀ : ‖F 0‖ ≤ K)
    (hd : DifferentiableOn ℂ F (ball 0 (1/2)))
    (hb : ∀ w ∈ ball (0 : ℂ) (1/2), (F w).re ≤ K)
    (w : ℂ) (hw : ‖w‖ ≤ 1/4) : ‖F w‖ ≤ 5*K := by
  have hw' : w ∈ ball (0 : ℂ) (1/2) := mem_ball_zero_iff.mpr (by linarith)
  refine (Complex.borelCaratheodory hK hd (fun z hz => hb z hz) (by norm_num) hw').trans ?_
  rw [← add_div, div_le_iff₀ (show 0 < 1/2 - ‖w‖ by linarith)]
  have h := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 1/2 + ‖w‖ by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hw hK.le]

private lemma large_log {F : ℂ → ℂ} {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (h₀ : ‖F 0‖ ≤ L)
    (hd : DifferentiableOn ℂ F (ball 0 (3/2)))
    (hb : ∀ w ∈ ball (0 : ℂ) (3/2), (F w).re ≤ 2*L)
    (w : ℂ) (hw : ‖w‖ ≤ 3/2 - η/2) : ‖F w‖ ≤ (18/η)*L := by
  have hw' : w ∈ ball (0 : ℂ) (3/2) := mem_ball_zero_iff.mpr (by linarith)
  refine (Complex.borelCaratheodory (by positivity : 0 < 2*L) hd
    (fun z hz => hb z hz) (by norm_num) hw').trans ?_
  rw [← add_div, div_le_iff₀ (show 0 < 3/2 - ‖w‖ by linarith)]
  calc
    _ ≤ 9*L := by
      have h := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 3/2 + ‖w‖ by positivity)
      linarith [mul_le_mul_of_nonneg_left (show ‖w‖ ≤ 3/2 by linarith) hL.le]
    _ = 18/η*L*(η/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/- Constants and the lower bound on the height cutoff are independent of
the center of the disk. -/

private lemma outer_weight {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/8) :
    weight (3/2 - η) (3/2 + η) (7/4) ≤ 14*η := by
  let p := 3/2 - η
  let m := 3/2 + η
  let R : ℝ := 7/4
  have hp₁ : 1 ≤ p := by unfold p; linarith
  have hp₀ : 0 < p := by linarith
  have hm : 0 < m := by unfold m; positivity
  have hR : 0 < R := by unfold R; norm_num
  have ha : Real.log m - Real.log p ≤ 2*η := by
    rw [← Real.log_div hm.ne' hp₀.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hm hp₀)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp₀]
    have he : m = p + 2*η := by unfold p m; ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hp₁ hp.le]
  have hb : 1/7 ≤ Real.log R - Real.log p := by
    rw [← Real.log_div hR.ne' hp₀.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hR hp₀))
    rw [inv_div]
    unfold R p
    linarith
  change (Real.log m - Real.log p) / (Real.log R - Real.log p) ≤ _
  apply (div_le_iff₀ (by linarith : 0 < Real.log R - Real.log p)).mpr
  linarith [mul_le_mul_of_nonneg_left hb hp.le]

private lemma outer_power {η δ T : ℝ} (hp : 0 < η) (hu : η ≤ 1/8)
    (hd : 56*η ≤ δ) (ht : 1 ≤ T) :
    let a := weight (3/2 - η) (3/2 + η) (7/4)
    (T ^ (δ/2)) ^ (1-a) * (T ^ (2 : ℝ)) ^ a ≤ T ^ δ := by
  intro a
  have ha : 0 < a := (weight_mem (by linarith : 0 < 3/2 - η)
    (by linarith : 3/2 - η < 3/2 + η) (by linarith : 3/2 + η < 7/4)).1
  have hb : a ≤ 14*η := outer_weight hp hu
  have ht₀ : 0 < T := by linarith
  rw [← Real.rpow_mul ht₀.le, ← Real.rpow_mul ht₀.le, ← Real.rpow_add ht₀]
  apply Real.rpow_le_rpow_of_exponent_le ht
  linarith [mul_pos (show 0 < δ by linarith) ha]

private lemma inner_power {K η θ δ : ℝ} (hk : 1 ≤ K) (hp : 0 < η) (ht : θ < 1)
    (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      (5*K) ^ (1-θ) * ((18/η)*Real.log T) ^ θ ≤ (δ/2)*Real.log T := by
  let D := (5*K) ^ (1-θ) * (18/η) ^ θ
  have hg : 0 < 1-θ := by linarith
  have htend : Tendsto (fun T => (Real.log T) ^ (1-θ)) atTop atTop :=
    (tendsto_rpow_atTop hg).comp Real.tendsto_log_atTop
  filter_upwards [htend.eventually (eventually_ge_atTop (D/(δ/2))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop K)] with T h hL
  have hl : 0 < Real.log T := by linarith
  have hb : D ≤ (δ/2)*(Real.log T) ^ (1-θ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ/2)).mp h
  rw [Real.mul_rpow (by positivity : 0 ≤ 18/η) hl.le, ← mul_assoc]
  calc
    _ ≤ (δ/2)*(Real.log T) ^ (1-θ) * (Real.log T) ^ θ :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]

/- Move the center to real part 2. At height at least 4 the entire outer
disk stays away from the pole, and RH excludes zeros on the open tangent disk. -/

private lemma high_im {c w : ℂ} (hc : 4 ≤ c.im) (hw : ‖w‖ ≤ 7/4) :
    2 ≤ (c + w).im := by
  rw [Complex.add_im]
  linarith [(abs_le.mp (Complex.abs_im_le_norm w)).1]

private lemma high_diff {c : ℂ} (hc : 4 ≤ c.im) :
    DifferentiableOn ℂ (fun w => riemannZeta (c + w)) (closedBall 0 (7/4)) := by
  intro w hw
  have hn : c + w ≠ 1 := by
    have h := high_im hc (mem_closedBall_zero_iff.mp hw)
    intro he
    rw [he, Complex.one_im] at h
    linarith
  exact ((differentiableAt_riemannZeta hn).comp w
    (differentiableAt_const c |>.add differentiableAt_id)).differentiableWithinAt

private lemma high_nonzero (hRH : RiemannHypothesis) {c : ℂ} (hr : c.re = 2) (hi : 4 ≤ c.im)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) (3/2)) : riemannZeta (c + w) ≠ 0 := by
  have hn := mem_ball_zero_iff.mp hw
  have him := high_im hi (show ‖w‖ ≤ 7/4 by linarith)
  have hre : 1/2 < (c + w).re := by
    rw [Complex.add_re, hr]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  intro hz
  apply hre.ne'
  apply hRH (c + w) hz
  · rintro ⟨n, he⟩
    rw [he] at him
    norm_num at him
  · intro he
    rw [he, Complex.one_im] at him
    linarith

private lemma high_bound {T : ℝ} {c : ℂ} (hT : 16 ≤ T) (hr : c.re = 2) (hi : 4 ≤ c.im)
    (ht : c.im ≤ T) (w : ℂ) (hw : ‖w‖ ≤ 7/4) :
    ‖riemannZeta (c + w)‖ ≤ T ^ (2 : ℝ) := by
  have hre : 1/4 ≤ (c + w).re := by
    rw [Complex.add_re, hr]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have hd : 1/4 ≤ ‖c + w - 1‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    rw [Complex.sub_im, Complex.one_im]
    linarith [high_im hi hw]
  have hnorm := Complex.norm_le_abs_re_add_abs_im c
  rw [hr, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by linarith : 0 ≤ c.im)] at hnorm
  rw [Real.rpow_two]
  refine (zeta_coarse hre hd).trans ?_
  nlinarith [norm_add_le c w]

private lemma low_bound {a z : ℂ} (ha : a.re = 1/2) (hi : 0 < a.im) (ht : a.im < 4)
    (hz : ‖z - a‖ ≤ 1/8) : ‖riemannZeta z‖ ≤ 48 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re, ha] at h
  have hd : 1/4 ≤ ‖z - 1‖ := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (z - 1))).1
    rw [Complex.sub_re, Complex.one_re] at hh
    linarith
  have hn := Complex.norm_le_abs_re_add_abs_im a
  rw [ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), abs_of_pos hi] at hn
  refine (zeta_coarse (by linarith : 1/4 ≤ z.re) hd).trans ?_
  linarith [norm_le_norm_sub_add z a]

private def logWeight (η : ℝ) := weight (1/4) (3/2 - η) (3/2 - η/2)

/-- The first interpolation controls a logarithm up to radius 3/2 − η.
The second one controls the original function out to radius 3/2 + η.
Only the open disk of radius 3/2 needs to be free of zeros. -/
private lemma transfer {Z : ℂ → ℂ} {A : ℂ} {T δ η K : ℝ}
    (hk : 1 ≤ K) (hp : 0 < η) (hu : η ≤ 1/8) (hδ : 56*η ≤ δ)
    (ht : 1 ≤ T) (hl : K ≤ Real.log T)
    (hsave : (5*K) ^ (1-logWeight η) * ((18/η)*Real.log T) ^ logWeight η ≤
      (δ/2)*Real.log T)
    (hd : DifferentiableOn ℂ Z (closedBall 0 (7/4)))
    (hn : ∀ w ∈ ball (0 : ℂ) (3/2), Z w ≠ 0)
    (he : Complex.exp A = Z 0) (ha : ‖A‖ ≤ K)
    (hsmall : ∀ w ∈ ball (0 : ℂ) (1/2), ‖Z w‖ ≤ Real.exp K)
    (hlarge : ∀ w : ℂ, ‖w‖ ≤ 7/4 → ‖Z w‖ ≤ T ^ (2 : ℝ))
    (w : ℂ) (hw : ‖w‖ ≤ 3/2 + η) : ‖Z w‖ ≤ T ^ δ := by
  have ht₀ : 0 < T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hsub : ball (0 : ℂ) (3/2) ⊆ closedBall 0 (7/4) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨F, hf, hf₀, hZ⟩ := log_on_ball (by norm_num : (0 : ℝ) < 3/2)
    (hd.mono hsub) hn he
  have h₀ : ‖F 0‖ ≤ K := by rw [hf₀]; exact ha
  have hsub' : ball (0 : ℂ) (1/2) ⊆ ball 0 (3/2) := ball_subset_ball (by norm_num)
  have h₁ (v : ℂ) (hv : v ∈ ball (0 : ℂ) (1/2)) : (F v).re ≤ K := by
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp, hZ v (hsub' hv)]
    exact hsmall v hv
  have h₂ (v : ℂ) (hv : v ∈ ball (0 : ℂ) (3/2)) : (F v).re ≤ 2*Real.log T := by
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp, hZ v hv, mul_comm, ← Real.rpow_def_of_pos ht₀]
    exact hlarge v (mem_closedBall_zero_iff.mp (hsub hv))
  have hs := small_log (by linarith : 0 < K) h₀ (hf.mono hsub') h₁
  have hb := large_log hL hp (h₀.trans hl) hf h₂
  have hin (v : ℂ) (hv : ‖v‖ ≤ 3/2 - η) : ‖Z v‖ ≤ T ^ (δ/2) := by
    have hlog := interpolate (by norm_num : (0 : ℝ) < 1/4)
      (by linarith : 1/4 < 3/2 - η) (by linarith : 3/2 - η < 3/2 - η/2)
      (hf.mono (closedBall_subset_ball (by linarith))) hs hb v hv
    have hvr : v ∈ ball (0 : ℂ) (3/2) := mem_ball_zero_iff.mpr (by linarith)
    rw [← hZ v hvr, Complex.norm_exp, Real.rpow_def_of_pos ht₀, mul_comm (Real.log T)]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hlog.trans hsave))
  have hfinal := interpolate (by linarith : 0 < 3/2 - η)
    (by linarith : 3/2 - η < 3/2 + η) (by linarith : 3/2 + η < 7/4)
    hd hin hlarge w hw
  exact hfinal.trans (outer_power hp hu hδ ht)

private lemma shifted {T δ η K : ℝ} {a z : ℂ}
    (hRH : RiemannHypothesis) (hk : 1 ≤ K)
    (hright : ∀ s : ℂ, 3/2 ≤ s.re → ∃ A : ℂ, Complex.exp A = riemannZeta s ∧ ‖A‖ ≤ K)
    (hp : 0 < η) (hu : η ≤ 1/8) (hδ : 56*η ≤ δ) (ht : 16 ≤ T) (hl : K ≤ Real.log T)
    (hsave : (5*K) ^ (1-logWeight η) * ((18/η)*Real.log T) ^ logWeight η ≤
      (δ/2)*Real.log T)
    (ha : a.re = 1/2) (hi : 4 ≤ a.im) (hat : a.im ≤ T) (hz : ‖z - a‖ ≤ η) :
    ‖riemannZeta z‖ ≤ T ^ δ := by
  let c : ℂ := a + ((3/2 : ℝ) : ℂ)
  have hc : c.re = 2 := by
    simp only [c, Complex.add_re, Complex.ofReal_re, ha]
    norm_num
  have hci : c.im = a.im := by simp [c]
  have hi' : 4 ≤ c.im := by rw [hci]; exact hi
  obtain ⟨A, he, ha'⟩ := hright c (by linarith)
  have hsmall (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1/2)) :
      ‖riemannZeta (c + w)‖ ≤ Real.exp K := by
    have hre : 3/2 ≤ (c + w).re := by
      rw [Complex.add_re, hc]
      linarith [mem_ball_zero_iff.mp hw, (abs_le.mp (Complex.abs_re_le_norm w)).1]
    obtain ⟨B, hb, hB⟩ := hright _ hre
    rw [← hb, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hB)
  have hw : ‖z - c‖ ≤ 3/2 + η := by
    rw [show z - c = z - a - ((3/2 : ℝ) : ℂ) by unfold c; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    linarith
  have hb := transfer (Z := fun w => riemannZeta (c + w)) (A := A)
    hk hp hu hδ (by linarith) hl hsave (high_diff hi') (high_nonzero hRH hc hi')
    (by simpa using he) ha' hsmall (high_bound ht hc hi' (hci.le.trans hat)) (z-c) hw
  simpa only [show c + (z - c) = z by ring] using hb

/-- A single threshold works for all heights, including centers arbitrarily close
to the real axis and centers at the upper endpoint. -/
private lemma uniform_disk (hRH : RiemannHypothesis) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 0 < (T^δ)⁻¹ ∧ (T^δ)⁻¹ ≤ 1/4 ∧
      ∀ a : ℂ, a.re = 1/2 → 0 < a.im → a.im ≤ T →
      ∀ z : ℂ, ‖z - a‖ ≤ (T^δ)⁻¹ → ‖riemannZeta z‖ ≤ T^δ := by
  obtain ⟨K, hk, hright⟩ := right_bound
  let η := min (1/8) (δ/56)
  have hp : 0 < η := lt_min (by norm_num) (by positivity)
  have hu : η ≤ 1/8 := min_le_left _ _
  have hδ : 56*η ≤ δ := by linarith [show η ≤ δ/56 from min_le_right _ _]
  have hw : logWeight η < 1 := (weight_mem (by norm_num : (0 : ℝ) < 1/4)
    (by linarith : 1/4 < 3/2 - η) (by linarith : 3/2 - η < 3/2 - η/2)).2
  have htend := tendsto_rpow_atTop hd
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop K),
    htend.eventually (eventually_ge_atTop 48), htend.eventually (eventually_ge_atTop η⁻¹),
    inner_power hk hp hw hd] with T ht hl h₄₈ hη hsave
  have hpos : 0 < T ^ δ := by linarith
  have hr : (T^δ)⁻¹ ≤ η := by
    simpa only [inv_inv] using (inv_le_inv₀ hpos (inv_pos.mpr hp)).mpr hη
  refine ⟨inv_pos.mpr hpos, by linarith, ?_⟩
  intro a ha hi hat z hz
  rcases lt_or_ge a.im 4 with ht' | ht'
  · exact (low_bound ha hi ht' (hz.trans (hr.trans hu))).trans h₄₈
  · exact shifted hRH hk hright hp hu hδ ht hl hsave ha ht' hat (hz.trans hr)

end ZetaCircle
end

theorem OMA.solution : OMA.R_mo_411943_R1_H2_R1.H2 := by
  intro hRH δ hd
  filter_upwards [ZetaCircle.uniform_disk hRH δ hd] with T hT
  obtain ⟨hr, hs, h⟩ := hT
  intro a ha hi ht
  have hz := OMA.R_mo_411943_R1_H2_R1.zeta_disk ha hs
  apply Real.circleAverage_mono_on_of_le_circle
  · exact ContinuousOn.circleIntegrable hr.le
      (hz.continuousOn.norm.mono sphere_subset_closedBall)
  · rw [abs_of_pos hr]
    intro z hmem
    apply h a ha hi ht z
    rw [← dist_eq_norm_sub, mem_sphere.mp hmem]
