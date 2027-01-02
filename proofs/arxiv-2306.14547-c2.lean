import OMAStatements.S_arxiv_2306_14547_c2

/- At d = 2, q = r = 6 the proposed endpoint is β = 2 and s = 1/2.
Row k has k disjoint unit frequency balls at distance O(k) from the origin,
each with coefficient 1/k. On a common spacetime ball, the squared wave
of each normalized bump is bounded below by a constant times 1/k.
The density thus grows like the harmonic sum while the coefficient norm
is only its square root. -/

open MeasureTheory OMA.S_arxiv_2306_14547_c2
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section

private def ctr (p : ℕ × ℕ) : Space 2 :=
  WithLp.toLp 2 ![4 * ((p.1 : ℝ) + 1), 4 * ((p.2 : ℝ) + 1)]

private theorem ctr_far (p : ℕ × ℕ) : 2 ≤ ‖ctr p‖ := by
  refine le_trans ?_ (PiLp.norm_apply_le (ctr p) 0)
  rw [Real.norm_eq_abs]
  change 2 ≤ |4 * ((p.1 : ℝ) + 1)|
  refine le_trans ?_ (le_abs_self _)
  linarith [Nat.cast_nonneg (α := ℝ) p.1]

private theorem ctr_sep {p q : ℕ × ℕ} (h : p ≠ q) : 2 ≤ dist (ctr p) (ctr q) := by
  have sep (a b : ℕ) (hab : a ≠ b) :
      2 ≤ |4 * ((a : ℝ) + 1) - 4 * ((b : ℝ) + 1)| := by
    rcases lt_or_gt_of_ne hab with hl | hg
    · have hl' : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hl
      refine le_trans ?_ (neg_le_abs _)
      linarith
    · have hg' : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hg
      refine le_trans ?_ (le_abs_self _)
      linarith
  rw [dist_eq_norm]
  by_cases h₁ : p.1 = q.1
  · refine le_trans ?_ (PiLp.norm_apply_le (ctr p - ctr q) 1)
    rw [Real.norm_eq_abs]
    exact sep p.2 q.2 (fun h₂ => h (Prod.ext h₁ h₂))
  · refine le_trans ?_ (PiLp.norm_apply_le (ctr p - ctr q) 0)
    rw [Real.norm_eq_abs]
    exact sep p.1 q.1 h₁

private theorem ctr_upper (p : ℕ × ℕ) : ‖ctr p‖ + 1 ≤ 10 * ((p.1 : ℝ) + p.2 + 2) := by
  have h := EuclideanSpace.real_norm_sq_eq (ctr p)
  rw [Fin.sum_univ_two] at h
  change ‖ctr p‖ ^ 2 = (4 * ((p.1 : ℝ) + 1)) ^ 2 + (4 * ((p.2 : ℝ) + 1)) ^ 2 at h
  have ha := Nat.cast_nonneg (α := ℝ) p.1
  have hb := Nat.cast_nonneg (α := ℝ) p.2
  rw [← le_sub_iff_add_le]
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]

private def waveBump (a : Space 2) : ContDiffBump a :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def packet (a : Space 2) (x : Space 2) : ℝ := waveBump a x

private theorem packet_props (a : Space 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (packet a) ∧ HasCompactSupport (packet a) ∧
    (∀ x, 0 ≤ packet a x) ∧ (∀ x, packet a x ≤ 1) ∧
    (∀ x, 1 ≤ dist x a → packet a x = 0) ∧ (∀ x, dist x a ≤ 1/2 → packet a x = 1) := by
  exact ⟨(waveBump a).contDiff (n := (⊤ : ℕ∞)), (waveBump a).hasCompactSupport,
    (waveBump a).nonneg', fun _ => (waveBump a).le_one,
    fun _ h => (waveBump a).zero_of_le_dist h,
    fun _ h => (waveBump a).one_of_mem_closedBall (Metric.mem_closedBall.mpr h)⟩

private def mass (a : Space 2) : ℝ := ∫ x, ‖x‖ * packet a x * packet a x

private theorem mass_cont (a : Space 2) :
    Continuous (fun x => ‖x‖ * packet a x * packet a x) :=
  (continuous_norm.mul (packet_props a).1.continuous).mul (packet_props a).1.continuous

private theorem mass_comp (a : Space 2) :
    HasCompactSupport (fun x => ‖x‖ * packet a x * packet a x) :=
  (packet_props a).2.1.mul_left (f := fun x => ‖x‖ * packet a x)

private theorem mass_pos (a : Space 2) (ha : 2 ≤ ‖a‖) : 0 < mass a := by
  obtain ⟨_, _, h, _, _, hone⟩ := packet_props a
  unfold mass
  refine (mass_cont a).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (mass_comp a) (fun x => mul_nonneg (mul_nonneg (norm_nonneg x) (h x)) (h x)) (x := a) ?_
  rw [hone a (by rw [dist_self]; norm_num), mul_one, mul_one]
  exact ne_of_gt (by linarith)

private theorem mass_le (a : Space 2) : mass a ≤ (‖a‖ + 1) * (∫ x, packet a x) := by
  obtain ⟨hcont, hcomp, h, hle, hz, _⟩ := packet_props a
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono ((mass_cont a).integrable_of_hasCompactSupport (mass_comp a))
    ((hcont.continuous.integrable_of_hasCompactSupport hcomp).const_mul (‖a‖ + 1)) ?_
  intro x
  change ‖x‖ * packet a x * packet a x ≤ (‖a‖ + 1) * packet a x
  by_cases hx : 1 ≤ dist x a
  · simp [hz x hx]
  · apply mul_le_mul_of_nonneg_right _ (h x)
    exact (mul_le_of_le_one_right (norm_nonneg x) (hle x)).trans
      (norm_le_norm_add_const_of_dist_le (le_of_not_ge hx))

private theorem packet_int (a : Space 2) : (∫ x, packet a x) = ∫ x, packet 0 x := by
  have ht : ∀ x, packet a x = packet 0 (x - a) := by
    intro x
    simp only [packet, ContDiffBump.apply, sub_zero, waveBump]
  simp_rw [ht]
  exact integral_sub_right_eq_self (packet 0) a

private theorem packet_pos : 0 < ∫ x, packet 0 x :=
  (waveBump 0).integral_pos

private theorem local_lower_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {g : α → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ x ∈ s, b ≤ g x) : b * μ s ≤ ∫⁻ x, g x ∂μ := by
  rw [← lintegral_indicator_const hs b]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact h x hx
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

private theorem mix_lower : ∃ A : ℝ, 0 < A ∧
    ∀ (N : ℕ) (f : Fin N → Space 2 → ℂ) (c : Fin N → ℂ) (B : ℝ), 0 ≤ B →
      (∀ (t : ℝ) (x : Space 2), ‖t‖ < 1/4 → ‖x‖ < 1/4 →
        B ≤ ‖∑ j, c j * ((‖wave (f j) t x‖ ^ 2 : ℝ) : ℂ)‖) →
      ENNReal.ofReal (A * B) ≤ mixedNorm 6 6 f c := by
  let X := Metric.ball (0 : Space 2) (1/4)
  let T := Metric.ball (0 : ℝ) (1/4)
  have hX : 0 < volume X := Metric.measure_ball_pos volume _ (by norm_num)
  have hT : 0 < volume T := Metric.measure_ball_pos volume _ (by norm_num)
  have hfin : volume X * volume T ≠ ∞ :=
    ENNReal.mul_ne_top measure_ball_ne_top measure_ball_ne_top
  have hv := ENNReal.toReal_pos (mul_ne_zero hX.ne' hT.ne') hfin
  have hp : 0 ≤ (2 : ℝ) / 6 := by norm_num
  have hq : 0 ≤ (6 : ℝ) / 2 := by norm_num
  refine ⟨(volume X * volume T).toReal ^ ((2 : ℝ) / 6), Real.rpow_pos_of_pos hv _, ?_⟩
  intro N f c B hB h
  unfold mixedNorm
  simp only [show (6 : ℝ) / 6 = 1 by norm_num, ENNReal.rpow_one]
  calc
    _ = (ENNReal.ofReal (B ^ ((6 : ℝ) / 2)) * (volume X * volume T)) ^ ((2 : ℝ) / 6) := by
      rw [mul_comm _ B, ENNReal.ofReal_mul hB, ← ENNReal.ofReal_rpow_of_nonneg hv.le hp,
        ENNReal.ofReal_toReal hfin, ENNReal.mul_rpow_of_nonneg _ (volume X * volume T) hp,
        ← ENNReal.ofReal_rpow_of_nonneg hB hq, ← ENNReal.rpow_mul,
        show (6 : ℝ) / 2 * (2 / 6) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ _ := by
      apply ENNReal.rpow_le_rpow _ hp
      rw [← mul_assoc]
      apply local_lower_lintegral measurableSet_ball
      intro t ht
      apply local_lower_lintegral measurableSet_ball
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow hB (h t x (by simpa [T, Metric.mem_ball] using ht)
        (by simpa [X, Metric.mem_ball] using hx)) hq

-- Reindex the triangular array by Fin N and sum the squared coefficients by rows.
private theorem family (R : ℝ) :
    ∃ (N : ℕ) (p : Fin N → ℕ × ℕ) (w : Fin N → ℝ), Function.Injective p ∧
      (∀ i, 0 < w i) ∧ (∀ i, (‖ctr (p i)‖ + 1) * w i ≤ 20) ∧
      R < ∑ i, (w i) ^ 2 := by
  classical
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop R)).exists
  change R < ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) at hn
  let e := (Fintype.equivFin (Σ i : Fin n, Fin (i.val + 1))).symm
  let P : (Σ i : Fin n, Fin (i.val + 1)) → ℕ × ℕ := fun a => (a.1.val, a.2.val)
  let W : (Σ i : Fin n, Fin (i.val + 1)) → ℝ := fun a => 1 / ((a.1.val : ℝ) + 1)
  have hp : Function.Injective P := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    have hik : i = k := Fin.ext (congrArg Prod.fst h)
    subst k
    have hjl : j = l := Fin.ext (congrArg Prod.snd h)
    subst l
    rfl
  refine ⟨_, P ∘ e, W ∘ e, hp.comp e.injective, ?_, ?_, ?_⟩
  · intro a
    change 0 < 1 / (((e a).1.val : ℝ) + 1)
    positivity
  · intro a
    have hj : ((e a).2.val : ℝ) ≤ (e a).1.val := by
      exact_mod_cast Nat.le_of_lt_succ (e a).2.isLt
    change (‖ctr (P (e a))‖ + 1) * (1 / (((e a).1.val : ℝ) + 1)) ≤ 20
    rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    apply (ctr_upper (P (e a))).trans
    change 10 * (((e a).1.val : ℝ) + (e a).2.val + 2) ≤ 20 * (((e a).1.val : ℝ) + 1)
    linarith
  · refine lt_of_lt_of_eq hn ?_
    symm
    calc
      _ = ∑ a : (Σ i : Fin n, Fin (i.val + 1)), (W a) ^ 2 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl ?_
        intro i _
        change (∑ _j : Fin (i.val + 1), (1 / ((i.val : ℝ) + 1)) ^ 2) =
          1 / ((i.val : ℝ) + 1)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hpos : 0 < (i.val : ℝ) + 1 := by positivity
        field_simp

private def theta (t : ℝ) (x y : Space 2) : ℝ := ⟪x, y⟫ + t * ‖y‖

private theorem phase_bound (t : ℝ) (x a y : Space 2)
    (ht : ‖t‖ < 1/4) (hx : ‖x‖ < 1/4) (hy : dist y a < 1) :
    1/2 ≤ Real.cos (theta t x y - theta t x a) := by
  rw [dist_eq_norm] at hy
  rw [Real.norm_eq_abs] at ht
  have h : |theta t x y - theta t x a| ≤ 1 := by
    rw [show theta t x y - theta t x a = ⟪x, y-a⟫ + t * (‖y‖ - ‖a‖) by
      unfold theta; rw [inner_sub_right]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h₁ := (abs_real_inner_le_norm x (y-a)).trans
      (mul_le_mul hx.le hy.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4))
    have h₂ := mul_le_mul ht.le ((abs_norm_sub_norm_le y a).trans hy.le)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  nlinarith [(sq_le_one_iff_abs_le_one _).mpr h]

private def raw (a : Space 2) (t : ℝ) (x : Space 2) : ℂ :=
  ∫ y, Complex.exp ((theta t x y : ℂ) * Complex.I) * (packet a y : ℂ)

-- Rotate by the phase at the center before taking the real part of the integral.
private theorem raw_lower (a : Space 2) (t : ℝ) (x : Space 2)
    (ht : ‖t‖ < 1/4) (hx : ‖x‖ < 1/4) :
    (1/2) * (∫ y, packet 0 y) ≤ ‖raw a t x‖ := by
  let g := fun y => Complex.exp (((theta t x y - theta t x a : ℝ) : ℂ) * Complex.I) *
    (packet a y : ℂ)
  have hg : Integrable g := by
    have hc : Continuous g := by
      have hp := (packet_props a).1.continuous
      unfold g theta
      fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.intro (isCompact_closedBall a 1)
    intro y hy
    simp only [Metric.mem_closedBall, not_le] at hy
    simp [g, (packet_props a).2.2.2.2.1 y hy.le]
  have he : (∫ y, g y) = Complex.exp ((-theta t x a : ℝ) * Complex.I) * raw a t x := by
    unfold raw
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold g
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_neg]
    ring_nf
  calc
    _ = ∫ y, (1/2:ℝ) * packet a y := by rw [integral_const_mul, packet_int a]
    _ ≤ ∫ y, RCLike.re (g y) := by
      refine integral_mono (((packet_props a).1.continuous.integrable_of_hasCompactSupport
        (packet_props a).2.1).const_mul _) hg.re ?_
      intro y
      change 1/2 * packet a y ≤ (g y).re
      simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      by_cases hy : dist y a < 1
      · exact mul_le_mul_of_nonneg_right (phase_bound t x a y ht hx hy) ((packet_props a).2.2.1 y)
      · simp [(packet_props a).2.2.2.2.1 y (le_of_not_gt hy)]
    _ ≤ ‖raw a t x‖ := by
      rw [integral_re hg]
      apply (Complex.re_le_norm _).trans
      rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private def datum (a : Space 2) (x : Space 2) : ℂ :=
  ((2 * Real.pi / Real.sqrt (mass a) : ℝ) : ℂ) * (packet a x : ℂ)

private theorem datum_diag (a : Space 2) (ha : 2 ≤ ‖a‖) :
    (∫ x, (‖x‖ : ℂ) * (starRingEnd ℂ) (datum a x) * datum a x) =
      (2 * (Real.pi : ℂ)) ^ 2 := by
  let k := 2 * Real.pi / Real.sqrt (mass a)
  have hm := mass_pos a ha
  have h : k ^ 2 * mass a = (2 * Real.pi) ^ 2 := by
    unfold k
    rw [div_pow, Real.sq_sqrt hm.le, div_mul_cancel₀ _ hm.ne']
  have eq (x : Space 2) :
      (‖x‖ : ℂ) * (starRingEnd ℂ) (datum a x) * datum a x =
      ((k ^ 2 : ℝ) : ℂ) * ((‖x‖ * packet a x * packet a x : ℝ) : ℂ) := by
    simp only [datum, k, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_complex_ofReal]
  change ((k ^ 2 : ℝ) : ℂ) * (mass a : ℂ) = _
  rw [← Complex.ofReal_mul, h, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem datum_off {a b : Space 2} (hab : 2 ≤ dist a b) :
    (∫ x, (‖x‖ : ℂ) * (starRingEnd ℂ) (datum a x) * datum b x) = 0 := by
  have eq (x : Space 2) :
      (‖x‖ : ℂ) * (starRingEnd ℂ) (datum a x) * datum b x = 0 := by
    by_cases hx : 1 ≤ dist x a
    · simp [datum, (packet_props a).2.2.2.2.1 x hx]
    · have hy : 1 ≤ dist x b := by
        have ht := dist_triangle a x b
        rw [dist_comm a x] at ht
        linarith
      simp [datum, (packet_props b).2.2.2.2.1 x hy]
  simp_rw [eq]
  exact integral_zero _ _

private theorem ortho {N : ℕ} (p : Fin N → ℕ × ℕ) (hp : Function.Injective p) :
    IsOrthonormalData (1/2) (fun j => datum (ctr (p j))) := by
  constructor
  · intro j
    let a := ctr (p j)
    let g : ℝ → ℂ := fun z => ((2 * Real.pi / Real.sqrt (mass a) : ℝ) : ℂ) * (z : ℂ)
    have hg : g 0 = 0 := by simp [g]
    refine ⟨?_, (packet_props a).2.1.comp_left (g := g) hg, ?_⟩
    · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (packet_props a).1)
    · intro hz
      have hmem : (0 : Space 2) ∈ tsupport (waveBump a) :=
        tsupport_comp_subset hg (packet a) hz
      rw [(waveBump a).tsupport_eq, Metric.mem_closedBall, dist_zero_left] at hmem
      change ‖ctr (p j)‖ ≤ 1 at hmem
      linarith [ctr_far (p j)]
  · intro i j
    simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact datum_diag _ (ctr_far _)
    · rw [if_neg hij]
      exact datum_off (ctr_sep (hp.ne hij))

-- The Sobolev normalization introduces the weighted mass in the denominator.
private theorem wave_sq (a : Space 2) (ha : 2 ≤ ‖a‖) (t : ℝ) (x : Space 2) :
    ‖wave (datum a) t x‖ ^ 2 = ‖raw a t x‖ ^ 2 / ((2 * Real.pi)^2 * mass a) := by
  have hm := mass_pos a ha
  have hp := Real.pi_pos
  have h : wave (datum a) t x =
      (((2 * Real.pi / Real.sqrt (mass a) : ℝ) : ℂ) * raw a t x) /
      (((2 * Real.pi : ℝ) : ℂ) ^ 2) := by
    unfold wave raw datum theta
    rw [← integral_const_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [h, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hm.le]
  field_simp

private def gain : ℝ := (∫ y, packet 0 y) / (80 * (2 * Real.pi) ^ 2)

private theorem gain_pos : 0 < gain := by
  have hp := packet_pos
  unfold gain
  positivity

private theorem wave_lower (a : Space 2) (ha : 2 ≤ ‖a‖) (w : ℝ) (hw : 0 < w)
    (haw : (‖a‖ + 1) * w ≤ 20) (t : ℝ) (x : Space 2)
    (ht : ‖t‖ < 1/4) (hx : ‖x‖ < 1/4) :
    gain * w ≤ ‖wave (datum a) t x‖ ^ 2 := by
  have hm := mass_pos a ha
  have hp := packet_pos
  have hmass : mass a * w ≤ 20 * (∫ y, packet 0 y) := by
    have h := mass_le a
    rw [packet_int a] at h
    calc
      _ ≤ ((‖a‖ + 1) * (∫ y, packet 0 y)) * w := mul_le_mul_of_nonneg_right h hw.le
      _ = ((‖a‖ + 1) * w) * (∫ y, packet 0 y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right haw hp.le
  rw [wave_sq a ha, le_div_iff₀ (by positivity)]
  calc
    _ = ((∫ y, packet 0 y) / 80) * (mass a * w) := by
      unfold gain
      have := Real.pi_pos
      field_simp
    _ ≤ ((∫ y, packet 0 y) / 80) * (20 * (∫ y, packet 0 y)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (1/2 * (∫ y, packet 0 y)) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (raw_lower a t x ht hx) _

private theorem total_lower {N : ℕ} (p : Fin N → ℕ × ℕ) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ i, (‖ctr (p i)‖ + 1) * w i ≤ 20)
    (t : ℝ) (x : Space 2) (ht : ‖t‖ < 1/4) (hx : ‖x‖ < 1/4) :
    gain * (∑ i, w i ^ 2) ≤
      ‖∑ i, (w i : ℂ) * ((‖wave (datum (ctr (p i))) t x‖ ^ 2 : ℝ) : ℂ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  calc
    _ = w i * (gain * w i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (wave_lower _ (ctr_far _) _ (hw i) (hb i) t x ht hx) (hw i).le

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_14547_c2.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 2 (by norm_num) 6 6 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  rw [show (↑(2 : ℕ) : ℝ) / 2 - ↑(2 : ℕ) / 6 - 1 / 6 = 1/2 by norm_num] at hbound
  obtain ⟨A, hA, hmix⟩ := mix_lower
  have hG := gain_pos
  obtain ⟨N, p, w, hp, hw, hb, hS⟩ := family ((C / (A * gain)) ^ 2)
  let S := ∑ i, w i ^ 2
  have hs : 0 < S := lt_of_le_of_lt (sq_nonneg _) hS
  have hlow := hmix N (fun j => datum (ctr (p j))) (fun j => (w j : ℂ)) (gain * S)
    (mul_pos hG hs).le (total_lower p w hw hb)
  have hu := hbound N _ (ortho p hp) (fun j => (w j : ℂ))
  have hnorm (i : Fin N) : ‖(w i : ℂ)‖ ^ (2 : ℝ) = w i ^ 2 := by
    rw [Complex.norm_of_nonneg (hw i).le, Real.rpow_two]
  simp only [hnorm, ← Real.sqrt_eq_rpow] at hu
  have hh : A * (gain * S) ≤ C * Real.sqrt S :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hu)
  have hh' : C / (A * gain) < Real.sqrt S := (Real.lt_sqrt (by positivity)).mpr hS
  have hc := (div_lt_iff₀ (mul_pos hA hG)).mp hh'
  have hlt := mul_lt_mul_of_pos_right hc (Real.sqrt_pos.mpr hs)
  rw [show Real.sqrt S * (A * gain) * Real.sqrt S = A * (gain * S) by
    rw [show Real.sqrt S * (A * gain) * Real.sqrt S = A * (gain * (Real.sqrt S)^2) by ring,
      Real.sq_sqrt hs.le]] at hlt
  exact (not_lt_of_ge hh) hlt
