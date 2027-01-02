import OMAStatements.S_mo_84413

-- Problem: mo-84413
-- Credit: @apullin

open Filter Topology Set Complex
open OMA.S_mo_84413
noncomputable section

namespace WeightedStrip

variable {r : ℕ → ℝ} {G : ℂ → SeqSpace} {M A θ : ℝ} {z : ℂ}

lemma op : IsOpen interiorStrip := isOpen_Ioo.preimage Complex.continuous_re

lemma incl : interiorStrip ⊆ strip := preimage_mono Ioo_subset_Icc_self

@[simp] lemma slide_re (z : ℂ) (h : ℝ) : (slide z h).re = z.re := by
  simp [slide]

lemma ins (hz : z ∈ interiorStrip) (h : ℝ) : slide z h ∈ interiorStrip := by
  simpa [interiorStrip] using hz

lemma evD {x : SeqSpace} (hg : HasDerivAt G x z) (n : ℕ) :
    HasDerivAt (fun w => G w n) (x n) z :=
  (BoundedContinuousFunction.evalCLM ℂ n : SeqSpace →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z hg

lemma coord (hg : DifferentiableOn ℂ G interiorStrip) (n : ℕ) :
    DifferentiableOn ℂ (fun w => G w n) interiorStrip :=
  fun w hw => (evD (hg.differentiableAt (op.mem_nhds hw)).hasDerivAt n).differentiableAt.differentiableWithinAt

lemma normSlide (z : ℂ) (h : ℝ) : dist (slide z h) z = |h| := by
  simp [dist_eq_norm, slide]

lemma regDelta (hg : Regular G) (h : ℝ) : Regular (delta G h) := by
  have hs : MapsTo (fun w => slide w h) strip strip := by
    intro w hw
    simpa [strip] using hw
  refine ⟨(hg.cont.comp (by unfold slide; fun_prop) hs).sub hg.cont,
    (hg.diff.comp (by unfold slide; fun_prop) (fun w hw => ins hw h)).sub hg.diff, ?_⟩
  obtain ⟨C, hc, hb⟩ := hg.growth
  refine ⟨C * (2 + |h|), by positivity, fun w hw => ?_⟩
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hb _ (hs hw)) (hb w hw)).trans
  have hh : ‖slide w h‖ ≤ ‖w‖ + |h| := by
    simpa [slide] using norm_add_le w (I * (h : ℂ))
  rw [← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith [mul_nonneg (abs_nonneg h) (norm_nonneg w)]

lemma normTw (r : ℕ → ℝ) (w : ℂ) (n : ℕ) (a : ℂ) :
    ‖exp (r n * w) * a‖ = wt r w n * ‖a‖ := by
  simp [norm_mul, norm_exp, wt]

-- Twist by the weight before using the vertical-strip maximum principle.
lemma extendB (hr : ∀ n, 1 ≤ r n) (hg : Regular G) (hb : ValueBound r G M)
    (hz : z ∈ interiorStrip) (n : ℕ) : wt r z n * ‖G z n‖ ≤ M := by
  let f := fun w : ℂ => exp (r n * w) * G w n
  have hd : DiffContOnCl ℂ f interiorStrip := by
    refine ⟨DifferentiableOn.mul (by fun_prop) (coord hg.diff n), ?_⟩
    have hc : ContinuousOn (fun w => G w n) strip :=
      (BoundedContinuousFunction.evalCLM ℂ n : SeqSpace →L[ℂ] ℂ).continuous.comp_continuousOn hg.cont
    exact (ContinuousOn.mul (by fun_prop) hc).mono
      (closure_minimal incl (isClosed_Icc.preimage Complex.continuous_re))
  have he : ∀ w, edge w → ‖f w‖ ≤ M := fun w hw => (normTw _ _ _ _).trans_le (hb w hw n)
  rw [← normTw]
  refine PhragmenLindelof.vertical_strip (f := f) (z := z) hd ?_ (fun w hw => he w (.inl hw))
    (fun w hw => he w (.inr hw)) (le_of_lt hz.1) (le_of_lt hz.2)
  obtain ⟨C, hc, hC⟩ := hg.growth
  refine ⟨1, by simpa using Real.pi_gt_three.trans' (by norm_num : (1:ℝ) < 3),
    1, Asymptotics.isBigO_iff.mpr ⟨Real.exp (r n) * C, ?_⟩⟩
  filter_upwards [Filter.Eventually.filter_mono inf_le_right
    (show ∀ᶠ w in 𝓟 interiorStrip, w ∈ interiorStrip from eventually_principal.mpr fun _ hw => hw)] with w hw
  change ‖exp (r n * w) * G w n‖ ≤ _
  rw [normTw, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, one_mul, mul_assoc]
  have hw' : 0 < w.re ∧ w.re < 1 := hw
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith [hr n]) hw'.2.le)
  apply (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
  apply (hC w (incl hw)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  have h := norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hw'.1] at h
  linarith [Real.add_one_le_exp |w.im|, Real.add_one_le_exp (Real.exp |w.im|)]

lemma derivB (hr : ∀ n, 1 ≤ r n) (hg : Regular G) (hb : LipBound r G M)
    (hz : z ∈ interiorStrip) (n : ℕ) :
    wt r z n * ‖deriv G z n‖ ≤ M := by
  have hd := evD (hg.diff.differentiableAt (op.mem_nhds hz)).hasDerivAt n
  have ht : Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (show Continuous (fun t : ℝ => I * (t : ℂ)) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using (show t ≠ 0 from ht)
  apply le_of_tendsto ((hd.tendsto_slope_zero.comp ht).norm.const_mul (wt r z n))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp := abs_pos.mpr (show t ≠ 0 from ht')
  have h := extendB hr (regDelta hg t) (hb t) hz n
  change wt r z n * ‖(I * (t : ℂ))⁻¹ • (G (slide z t) n - G z n)‖ ≤ M
  rw [norm_smul, norm_inv, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    inv_mul_eq_div, ← mul_div_assoc]
  exact (div_le_iff₀ hp).mpr h

lemma derivDelta (hg : Regular G) (hz : z ∈ interiorStrip) (h : ℝ) :
    deriv (delta G h) z = delta (deriv G) h z := by
  have d : HasDerivAt (fun w => slide w h) 1 z := (hasDerivAt_id' z).add_const _
  have g := (hg.diff.differentiableAt (op.mem_nhds (ins hz h))).hasDerivAt
  have e := g.scomp z d
  rw [one_smul] at e
  exact (e.sub (hg.diff.differentiableAt (op.mem_nhds hz)).hasDerivAt).deriv

-- The shift π/r n reverses the phase; the twisted functions vary uniformly slowly.
lemma sharp (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hz : z ∈ interiorStrip) (hd : DifferentiableOn ℂ G interiorStrip)
    (hb : ∀ w ∈ interiorStrip, ∀ n, wt r w n * ‖G w n‖ ≤ M)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝 0, ∀ n,
        wt r z n * ‖delta G h z n‖ ≤ A + ε)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 2 * (wt r z n * ‖G z n‖) ≤ A + ε := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp op z hz
  let t := fun n => Real.pi / r n
  have ht0 : Tendsto t atTop (𝓝 0) := ht.const_div_atTop _
  have hsmall : Tendsto (fun n => (2 * M / R) * |t n|) atTop (𝓝 0) := by
    simpa using ht0.abs.const_mul (2 * M / R)
  filter_upwards [ht0.eventually (hs _ (half_pos he)),
    hsmall.eventually (gt_mem_nhds (half_pos he)),
    ht0.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < R by simpa using hR))] with n hn hn' hnR
  let f := fun w : ℂ => exp (r n * w) * G w n
  have df : DifferentiableOn ℂ f (Metric.ball z R) :=
    (DifferentiableOn.mul (by fun_prop) (coord hd n)).mono hsub
  have hm : MapsTo f (Metric.ball z R) (Metric.closedBall (f z) (2 * M)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, two_mul]
    apply (norm_sub_le _ _).trans
    simp only [f, normTw]
    exact add_le_add (hb _ (hsub hw) n) (hb _ hz n)
  have hnear := Complex.dist_le_div_mul_dist_of_mapsTo_ball df hm
    (show slide z (t n) ∈ Metric.ball z R by rwa [Metric.mem_ball, normSlide])
  rw [normSlide, dist_eq_norm] at hnear
  have hrn : (r n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [hr n])
  have hphase : exp (r n * slide z (t n)) = -exp (r n * z) := by
    rw [show (r n : ℂ) * slide z (t n) = r n * z + Real.pi * I by
      unfold slide t
      rw [ofReal_div]
      field_simp
      <;> ring, exp_add, exp_pi_mul_I, mul_neg_one]
  have hsum : ‖exp (r n * z) * (delta G (t n) z n) + (f (slide z (t n)) - f z)‖ ≤
      A + ε := by
    apply (norm_add_le _ _).trans
    rw [normTw]
    linarith [hn n]
  have hid : exp (r n * z) * (delta G (t n) z n) + (f (slide z (t n)) - f z) =
      -(2 * (exp (r n * z) * G z n)) := by
    simp only [f, hphase, delta, BoundedContinuousFunction.sub_apply]
    ring
  rwa [hid, norm_neg, norm_mul, norm_ofNat, normTw] at hsum

def pack (f : ℕ → ℂ) (M : ℝ) (h : ∀ n, ‖f n‖ ≤ M) : SeqSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup f (continuous_of_discreteTopology) M h

def unitSeq (k : ℕ) : SeqSpace :=
  pack (fun n => if k = n then 1 else 0) 1 (by intro n; split <;> simp)

-- Approximate by finite sums of coordinate vectors, uniformly on the whole strip.
lemma liftSeq (p : ℕ → ℂ → ℂ) (hd : ∀ n, Differentiable ℂ (p n))
    (hM : 0 ≤ M) (hb : ∀ z ∈ strip, ∀ n, ‖p n z‖ ≤ M)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ strip, ‖p n z‖ ≤ ε) :
    ∃ G : ℂ → SeqSpace, Regular G ∧ ∀ z ∈ strip, ∀ n, G z n = p n z := by
  classical
  let G := fun z => if hz : z ∈ strip then pack (fun n => p n z) M (hb z hz) else (0 : SeqSpace)
  have he : ∀ z ∈ strip, ∀ n, G z n = p n z := by
    intro z hz n
    simp only [G, dif_pos hz]
    rfl
  let F := fun (N : ℕ) (z : ℂ) => ∑ k ∈ Finset.range N, p k z • unitSeq k
  have df : ∀ N, Differentiable ℂ (F N) := by
    intro N
    unfold F
    fun_prop
  have hf : TendstoUniformlyOn F G atTop strip := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.1 (ht _ (half_pos hε))
    filter_upwards [eventually_ge_atTop K] with N hN z hz
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
      (half_lt_self hε)
    intro n
    have eu (k : ℕ) : unitSeq k n = if k = n then 1 else 0 := rfl
    simp only [BoundedContinuousFunction.sub_apply, he z hz, F,
      BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, eu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split
    · simpa using (half_pos hε).le
    · simpa using hK n (by omega) z hz
  refine ⟨G, ⟨hf.continuousOn (Eventually.of_forall fun N => (df N).continuous.continuousOn).frequently,
    (hf.mono incl).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N => (df N).differentiableOn) op, M, hM, ?_⟩, he⟩
  intro z hz
  apply le_trans _ (le_mul_of_one_le_right hM (le_add_of_nonneg_right (norm_nonneg z)))
  exact (BoundedContinuousFunction.norm_le hM).mpr fun n => by rw [he z hz]; exact hb z hz n

def jump (a h : ℝ) : ℂ := exp (I * ((-a * h : ℝ) : ℂ)) - 1

lemma jump2 (a h : ℝ) : ‖jump a h‖ ≤ 2 := by
  unfold jump
  exact (norm_sub_le _ _).trans (by rw [norm_exp_I_mul_ofReal, norm_one]; norm_num)

lemma jump1 {a : ℝ} (ha : 1 ≤ a) (h : ℝ) : ‖jump a h‖ ≤ a * |h| := by
  unfold jump
  rw [norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ a), abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

def prim (a : ℝ) (b z : ℂ) := exp (-(a * z)) * b / (-(a : ℂ))

lemma primN {a : ℝ} (ha : 1 ≤ a) (b z : ℂ) :
    Real.exp (a * z.re) * ‖prim a b z‖ = ‖b‖ / a := by
  have hp : 0 ≤ a := by linarith
  unfold prim
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
    norm_mul, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ← mul_div_assoc, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma primD {a : ℝ} (ha : 1 ≤ a) (b z : ℂ) :
    HasDerivAt (prim a b) (exp (-(a * z)) * b) z := by
  have hn : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hd := ((((hasDerivAt_id' z).const_mul (a : ℂ)).neg.cexp).mul_const b).div_const (-(a : ℂ))
  apply HasDerivAt.congr_deriv hd
  simp only [Pi.neg_apply, mul_one]
  field_simp
  <;> ring

lemma primSlide (a : ℝ) (b z : ℂ) (h : ℝ) :
    prim a b (slide z h) - prim a b z = prim a b z * jump a h := by
  unfold prim jump
  rw [show -((a : ℂ) * slide z h) = -(a * z) + I * ((-a * h : ℝ) : ℂ) by
    unfold slide
    push_cast
    ring, exp_add]
  ring

lemma edgeStrip (hz : edge z) : z ∈ strip := by
  rcases hz with h | h <;> simp [strip, h]

lemma onStrip (hz : z ∈ strip) (h : ℝ) : slide z h ∈ strip := by
  simpa [strip] using hz

-- Small shifts control the finite head; the diameter of the circle controls the tail.
lemma smallJumps {b : ℕ → ℂ} (hA : 0 ≤ A)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 2 * ‖b n‖ ≤ A + ε)
    (r : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ n, ‖b n‖ * ‖jump (r n) h‖ ≤ A + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail ε he)
  have hf : ∀ᶠ h : ℝ in 𝓝 0, ∀ n ∈ Iio N, ‖b n‖ * ‖jump (r n) h‖ ≤ A + ε := by
    refine (eventually_all_finite (finite_Iio N)).mpr fun n _ => ?_
    have hc : Continuous (fun h => ‖b n‖ * ‖jump (r n) h‖) := by unfold jump; fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (show ‖b n‖ * ‖jump (r n) 0‖ < A + ε by
      simpa [jump] using add_pos_of_nonneg_of_pos hA he))).mono fun _ h => le_of_lt h
  filter_upwards [hf] with h hh n
  rcases lt_or_ge n N with hn | hn
  · exact hh n hn
  · exact (mul_le_mul_of_nonneg_left (jump2 _ _) (norm_nonneg _)).trans
      (by rw [mul_comm]; exact hN n hn)

lemma buildPrim (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ M)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 2 * ‖b n‖ ≤ A + ε) :
    ∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G M ∧ ShiftBound r G A ∧
      ∀ z ∈ strip, ∀ n, G z n = prim (r n) (b n) z := by
  have hrp (n : ℕ) : 0 < r n := by linarith [hr n]
  have bound (z : ℂ) (hz : z ∈ strip) (n : ℕ) :
      ‖prim (r n) (b n) z‖ ≤ M / r n := by
    have h1 : 1 ≤ Real.exp (r n * z.re) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (hrp n).le hz.1)
    apply (le_mul_of_one_le_left (norm_nonneg _) h1).trans
    rw [primN (hr n)]
    exact div_le_div_of_nonneg_right (hb n) (hrp n).le
  obtain ⟨G, hg, he⟩ := liftSeq (fun n => prim (r n) (b n))
    (fun n z => (primD (hr n) _ z).differentiableAt) hM
    (fun z hz n => (bound z hz n).trans (div_le_self hM (hr n)))
    (fun ε hε => ((ht.const_div_atTop M).eventually (gt_mem_nhds hε)).mono
      fun n hn z hz => (bound z hz n).trans hn.le)
  have diff (h : ℝ) (z : ℂ) (hz : z ∈ strip) (n : ℕ) :
      delta G h z n = G z n * jump (r n) h := by
    simp only [delta, BoundedContinuousFunction.sub_apply, he z hz, he _ (onStrip hz h)]
    exact primSlide _ _ _ _
  have lip (k : ℝ) (z : ℂ) (hz : z ∈ strip) (n : ℕ) :
      wt r z n * ‖delta G k z n‖ ≤ ‖b n‖ * |k| := by
    rw [diff k z hz, he z hz, norm_mul, ← mul_assoc, wt, primN (hr n)]
    apply (mul_le_mul_of_nonneg_left (jump1 (hr n) k)
      (div_nonneg (norm_nonneg _) (hrp n).le)).trans
    rw [← mul_assoc, div_mul_cancel₀ _ (hrp n).ne']
  refine ⟨G, hg, fun k z hz n => (lip k z (edgeStrip hz) n).trans
    (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg k)), ?_, he⟩
  intro ε hε
  filter_upwards [smallJumps hA htail r ε hε] with h hh k z hz n
  have hz' := edgeStrip hz
  have hid : delta (delta G h) k z n = delta G k z n * jump (r n) h := by
    change delta G h (slide z k) n - delta G h z n = _
    rw [diff h _ (onStrip hz' k), diff h z hz', ← sub_mul]
    rfl
  rw [hid, norm_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (lip k z hz' n) (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hh n) (abs_nonneg k)

lemma characterization (hr : ∀ n, 1 ≤ r n) (ht : Tendsto r atTop atTop)
    (hz : z ∈ interiorStrip) (x : SeqSpace) (M A : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    (∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G M ∧ ShiftBound r G A ∧
        HasDerivAt G x z) ↔
    ((∀ n, wt r z n * ‖x n‖ ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 2 * (wt r z n * ‖x n‖) ≤ A + ε) := by
  constructor
  · rintro ⟨G, hg, hl, hs, hd⟩
    rw [← hd.deriv]
    refine ⟨derivB hr hg hl hz, sharp hr ht hz (hg.diff.deriv op)
      (fun _ hw => derivB hr hg hl hw) ?_⟩
    intro ε he
    filter_upwards [hs ε he] with h hh n
    rw [← derivDelta hg hz h]
    exact derivB hr (regDelta hg h) hh hz n
  · rintro ⟨hb, ht'⟩
    let b := fun n => exp (r n * z) * x n
    obtain ⟨G, hg, hl, hs, he⟩ := buildPrim hr ht hM hA b
      (fun n => (normTw r z n _).trans_le (hb n))
      (fun ε hε => (ht' ε hε).mono fun n hn => by simpa only [b, normTw] using hn)
    have hd := (hg.diff.differentiableAt (op.mem_nhds hz)).hasDerivAt
    refine ⟨G, hg, hl, hs, HasDerivAt.congr_deriv hd ?_⟩
    ext n : 1
    have eq : (fun w => G w n) =ᶠ[𝓝 z] prim (r n) (b n) := by
      filter_upwards [op.mem_nhds hz] with w hw
      exact he w (incl hw) n
    have hu := (evD hd n).unique ((primD (hr n) (b n) z).congr_of_eventuallyEq eq)
    simpa only [b, ← mul_assoc, exp_neg, inv_mul_cancel₀ (exp_ne_zero _), one_mul] using hu

end WeightedStrip

open WeightedStrip

theorem OMA.solution : type_of% @OMA.S_mo_84413.main := by
  intro r hr ht θ hθ
  have hz : (θ : ℂ) ∈ interiorStrip := by simpa [interiorStrip] using hθ
  refine ⟨characterization hr ht hz, ?_⟩
  let f := fun n => exp (-(r n * (θ : ℂ)))
  have hb : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    simp only [f, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith [hr n]) hθ.1.le))
  let x := pack f 1 hb
  have hx (n : ℕ) : wt r θ n * ‖x n‖ = 1 := by
    rw [← normTw]
    change ‖exp (r n * (θ : ℂ)) * exp (-(r n * (θ : ℂ)))‖ = 1
    rw [← exp_add, add_neg_cancel, exp_zero, norm_one]
  refine ⟨x, hx, (characterization hr ht hz x 1 2 (by norm_num) (by norm_num)).mpr
    ⟨fun n => (hx n).le, fun ε he => Eventually.of_forall fun n => by rw [hx]; linarith⟩, ?_⟩
  rintro ⟨F, ⟨hg, ⟨M, _, hM⟩, hs⟩, hF⟩
  have hf := sharp (G := F) (A := 0) hr ht hz hg.diff
    (fun _ hw => extendB hr hg hM hw) (by
      intro ε he
      filter_upwards [hs ε he] with h hh n
      rw [zero_add]
      exact extendB hr (regDelta hg h) hh hz n) 1 one_pos
  obtain ⟨n, hn⟩ := hf.exists
  rw [hF, hx] at hn
  norm_num at hn
