import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Smooth pullback of a flat function

The derivative of a flat function is flat: estimate it by a difference over
a short step, with the error controlled by a local Lipschitz constant. So all
derivatives vanish on the compact set, and the mean value inequality bounds
them by any power of the distance to it. By the composition bound of Faa di
Bruno, each derivative of the pullback is then quadratically small near the
set, hence differentiable there with derivative zero.
-/

section

open Set Filter Metric
open scoped Topology ContDiff
open OMA.S_arxiv_2611_16672_c2

variable {n : ℕ} {D : Set (Space n)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Space n → E}

private def FlatAtSet (D : Set (Space n)) (f : Space n → E) : Prop :=
  ∀ x ∈ D, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * dist y x ^ (m + 1)

private lemma FlatAtSet.deriv (h : FlatAtSet D f) (hf : ContDiff ℝ ∞ f) :
    FlatAtSet D (fderiv ℝ f) := by
  intro x hx m
  obtain ⟨K, s, hs, hK⟩ :=
    (hf.fderiv_right (m := 1) (by decide)).contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨A, hA, ha⟩ := h x hx (2 * m + 1)
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp (ha.and hs)
  refine ⟨A * (2 ^ (m + 1)) ^ 2 + A + K, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds x (lt_min one_pos (half_pos hr))] with y hy
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (mem_ball.mp hy)
  rcases eq_or_ne y x with rfl | e
  · obtain ⟨B, _, hc⟩ := h y hx 1
    rw [(Asymptotics.IsBigO.hasFDerivAt (𝕜 := ℝ) (n := 2) (.of_bound B (by
      simpa [dist_eq_norm] using hc)) one_lt_two).fderiv, norm_zero]
    positivity
  have hd := dist_pos.mpr e
  obtain ⟨t, ht⟩ : ∃ t, t = dist y x ^ (m + 1) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ pow_pos hd _
  have t1 : t ≤ dist y x := ht ▸ pow_le_of_le_one hd.le h1.le (Nat.succ_ne_zero m)
  rw [← ht]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have dz : ‖t • v‖ = t := by rw [norm_smul_of_nonneg t0.le, hv, mul_one]
  have dx : dist (y + t • v) x ≤ 2 * dist y x := by
    linarith [dist_triangle (y + t • v) y x, (dist_self_add_left (t • v) y).trans dz]
  have my : y ∈ ball x r := by rw [mem_ball]; linarith
  have mz : y + t • v ∈ ball x r := by rw [mem_ball]; linarith
  have err := (convex_segment y (y + t • v)).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f y) (C := K * t) (fun w _ => hf.differentiable (by simp) w) (fun w hw => ?_)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  swap
  · refine (hK.norm_sub_le (hb w ((convex_ball x r).segment_subset my mz hw)).2 (hb y my).2).trans
      (mul_le_mul_of_nonneg_left ?_ K.2)
    exact (norm_sub_le_of_mem_segment hw).trans_eq (by rw [add_sub_cancel_left, dz])
  rw [add_sub_cancel_left, dz, map_smul] at err
  have hz := (hb _ mz).1
  have hy' := (hb _ my).1
  rw [show 2 * m + 1 + 1 = (m + 1) * 2 by ring, pow_mul] at hz hy'
  rw [← ht] at hy'
  have hz' : dist (y + t • v) x ^ (m + 1) ≤ 2 ^ (m + 1) * t :=
    ht ▸ (pow_le_pow_left₀ dist_nonneg (ht ▸ dx) _).trans_eq (mul_pow _ _ _)
  replace hz := hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz' 2) hA)
  have T := norm_le_norm_add_norm_sub (f (y + t • v) - f y) (t • fderiv ℝ f y v)
  rw [norm_smul_of_nonneg t0.le] at T
  refine le_of_mul_le_mul_left ?_ t0
  linarith [norm_sub_le (f (y + t • v)) (f y)]

private lemma vanish (hf : ContDiff ℝ ∞ f) (h : FlatAtSet D f) (i : ℕ) :
    FlatAtSet D (iteratedFDeriv ℝ i f) := by
  induction i with
  | zero => simpa only [FlatAtSet, norm_iteratedFDeriv_zero] using h
  | succ i ih =>
    simpa only [FlatAtSet, norm_fderiv_iteratedFDeriv] using
      ih.deriv (hf.iteratedFDeriv_right (m := ∞) (mod_cast le_top))

private lemma near (hf : ContDiff ℝ ∞ f) (h : ∀ i, ∀ a ∈ D, iteratedFDeriv ℝ i f a = 0)
    (x : Space n) (m i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ D, a ∈ closedBall x 1 →
      ∀ z ∈ closedBall x 1, ‖iteratedFDeriv ℝ i f z‖ ≤ C * dist z a ^ m := by
  induction m generalizing i with
  | zero =>
    obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun _ _ _ z hz => ?_⟩
    rw [pow_zero, mul_one]
    exact (hC z hz).trans (le_max_left _ _)
  | succ m ih =>
    obtain ⟨C, hC, hc⟩ := ih (i + 1)
    refine ⟨C, hC, fun a ha hax z hz => ?_⟩
    have := (convex_segment a z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ i f) (C := C * dist z a ^ m)
      (fun w _ => hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top i) w)
      (fun w hw => ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · rwa [h i a ha, sub_zero, ← dist_eq_norm, mul_assoc, ← pow_succ] at this
    rw [norm_fderiv_iteratedFDeriv]
    refine (hc a ha hax w ((convex_closedBall x 1).segment_subset hax hz hw)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ _) hC)
    simpa only [dist_eq_norm] using norm_sub_le_of_mem_segment hw

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n D hd G hfix ⟨L, hl, hL⟩ smooth growth f hf flat
  have van (i a) (ha : a ∈ D) : iteratedFDeriv ℝ i f a = 0 := by
    obtain ⟨C, _, hc⟩ := vanish hf flat i a ha 0
    simpa using hc.self_of_nhds
  have bound (k : ℕ) (x) (hx : x ∈ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∉ D →
      ‖iteratedFDeriv ℝ k (f ∘ G) y‖ ≤ C * dist y x ^ 2 := by
    choose m C hc using growth
    let N := ∑ i ∈ Finset.range (k + 1), (m i + 1)
    let B := 1 + ∑ i ∈ Finset.range (k + 1), |C i|
    choose A hA hb using near hf van x (N * k + 2)
    let A' := ∑ i ∈ Finset.range (k + 1), A i
    have hA' : 0 ≤ A' := Finset.sum_nonneg fun j _ => hA j
    refine ⟨k.factorial * (A' * L ^ (N * k + 2)) * B ^ k, by positivity, ?_⟩
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / (L + 2) by positivity)] with y hy hyD
    have small := (lt_div_iff₀ (show (0 : ℝ) < L + 2 by positivity)).mp (mem_ball.mp hy)
    obtain ⟨a, ha, ea⟩ := hd.exists_infDist_eq_dist ⟨x, hx⟩ y
    have δ0 := (hd.isClosed.notMem_iff_infDist_pos ⟨x, hx⟩).mp hyD
    have δx : infDist y D ≤ dist y x := infDist_le_dist_of_mem hx
    have lip (w) (hw : w ∈ D) : dist (G y) w ≤ L * dist y w := by
      simpa only [hfix hw, id] using hL y w
    have Ld : 0 ≤ L * dist y x := mul_nonneg hl dist_nonneg
    have d0 : 0 ≤ dist y x := dist_nonneg
    have δ1 : infDist y D < 1 := by linarith
    have hs := hd.isClosed.isOpen_compl
    have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f) (f := G) (n := k) (x := y)
      (s := Dᶜ) (t := univ) (N := ∞) (C := A' * (L * infDist y D) ^ (N * k + 2))
      (D := B / infDist y D ^ N) hf.contDiffOn (fun z hz => (smooth z hz).contDiffWithinAt)
      (mod_cast le_top) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hyD
      (fun i hi => ?_) (fun i h1 hi => ?_)
    · rw [iteratedFDerivWithin_of_isOpen k hs hyD] at this
      have := δ0.ne'
      calc _ ≤ _ := by assumption
        _ = k.factorial * (A' * L ^ (N * k + 2)) * B ^ k * infDist y D ^ 2 := by
          rw [mul_pow L, pow_add (infDist y D), div_pow, ← pow_mul]
          field_simp
        _ ≤ _ := by gcongr
    · rw [iteratedFDerivWithin_univ]
      have ax : dist a x ≤ 1 := by linarith [dist_triangle a y x, dist_comm y a]
      have gx : dist (G y) x ≤ 1 := by linarith [lip x hx]
      exact (hb i a ha ax _ gx).trans (mul_le_mul
        (Finset.single_le_sum (fun j _ => hA j) (Finset.mem_range.mpr (by omega)))
        (pow_le_pow_left₀ dist_nonneg (ea ▸ lip a ha) _) (by positivity) hA')
    · rw [iteratedFDerivWithin_of_isOpen i hs hyD]
      have hi' : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hB : |C i| ≤ B := (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hi').trans
        (le_add_of_nonneg_left zero_le_one)
      have hN : m i + 1 ≤ N := Finset.single_le_sum (f := fun j => m j + 1) (by simp) hi'
      have p1 : infDist y D ^ N ≤ B :=
        (pow_le_one₀ infDist_nonneg δ1.le).trans (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_self_pow₀ ((one_le_div (pow_pos δ0 _)).mpr p1) (by omega))
      rw [le_div_iff₀ (pow_pos δ0 _)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one infDist_nonneg δ1.le hN)
        (norm_nonneg _)).trans ((hc i y hyD δ1).trans ((le_abs_self _).trans hB))
  have der (k : ℕ) (h : ∀ a ∈ D, iteratedFDeriv ℝ k (f ∘ G) a = 0) (x) (hx : x ∈ D) :
      HasFDerivAt (𝕜 := ℝ) (iteratedFDeriv ℝ k (f ∘ G)) 0 x := by
    obtain ⟨C, hC, hc⟩ := bound k x hx
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (.of_bound C (hc.mono fun y hy => ?_)) one_lt_two
    rw [norm_pow, norm_norm, ← dist_eq_norm]
    by_cases hyD : y ∈ D
    · rw [h y hyD, norm_zero]
      positivity
    exact hy hyD
  have zero (k : ℕ) : ∀ a ∈ D, iteratedFDeriv ℝ k (f ∘ G) a = 0 := by
    induction k with
    | zero =>
      intro a ha
      rw [← norm_eq_zero, norm_iteratedFDeriv_zero, Function.comp_apply, hfix ha, id,
        ← norm_iteratedFDeriv_zero (𝕜 := ℝ), van 0 a ha, norm_zero]
    | succ k ih =>
      intro a ha
      rw [← norm_eq_zero, ← norm_fderiv_iteratedFDeriv, (der k ih a ha).fderiv]
      exact ContinuousLinearMap.opNorm_zero
  refine contDiff_of_differentiable_iteratedFDeriv fun k _ y => ?_
  by_cases hy : y ∈ D
  · exact (der k (zero k) y hy).differentiableAt
  exact (hf.contDiffAt.comp y (smooth y hy)).differentiableAt_iteratedFDeriv
    (mod_cast ENat.natCast_lt_top k)

end
