import OMAStatements.S_arxiv_2503_11847_c2
import Mathlib

namespace P2503
open OMA.S_arxiv_2503_11847_c2 Filter Topology Set Real

lemma frontPoint_dist (z v : ℂ) (hv : v ≠ 0) : ‖frontPoint z v - z‖ = 1 := by
  unfold frontPoint
  rw [add_sub_cancel_left, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

lemma spiral_norm (t : ℝ) : ‖spiral t‖ = √(t / (2 * π)) := by
  unfold spiral
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma proper_step {A B B' : ℝ → ℂ} (h : IsRearTrack A B B') (hA : Tendsto (fun t => ‖A t‖) atTop atTop) :
    Tendsto (fun t => ‖B t‖) atTop atTop := by
  obtain ⟨φ, -, -, h3, h4⟩ := h.front
  have h5 : Tendsto (fun t => ‖A (φ t)‖ - 1) atTop atTop := tendsto_atTop_add_const_right _ _ (hA.comp h3)
  refine tendsto_atTop_mono' _ ?_ h5
  filter_upwards [eventually_ge_atTop (2 * π)] with t ht
  have e := frontPoint_dist (B t) (B' t) (h.deriv_ne t ht)
  rw [(h4 t ht).2]
  have := norm_sub_norm_le (frontPoint (B t) (B' t)) (B t)
  linarith

lemma not_collinear (G : ℝ → ℂ) (h1 : ∀ t ∈ Ici (2 * π), G t = ‖G t‖ * Complex.exp (t * Complex.I))
    (h2 : Tendsto (fun t => ‖G t‖) atTop atTop) : ¬ Collinear ℝ (G '' Ici (2 * π)) := by
  intro hc
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h2.eventually_gt_atTop 0)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hπ := Real.pi_gt_three
  set k : ℕ := N + 1
  have hk : (1 : ℝ) ≤ k := by simp [k]
  have hkR : R < k := by simp only [k]; push_cast; linarith
  have b0 : (k : ℝ) ≤ k * (2 * π) := by nlinarith
  have b1 : 2 * π ≤ k * (2 * π) := by nlinarith
  have per : Complex.exp (((k * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I k
    rw [← this]; congr 1; push_cast; ring
  have v : ∀ s : ℝ, 0 ≤ s → G (k * (2 * π) + s) = (‖G (k * (2 * π) + s)‖ : ℂ) * Complex.exp (s * Complex.I) := by
    intro s hs
    have := h1 (k * (2 * π) + s) (by simp only [mem_Ici]; linarith)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, per, one_mul] at this
    exact this
  have p : ∀ s : ℝ, 0 ≤ s → 0 < ‖G (k * (2 * π) + s)‖ := fun s hs => hR _ (by linarith)
  have m : ∀ s : ℝ, 0 ≤ s → G (k * (2 * π) + s) ∈ G '' Ici (2 * π) := fun s hs =>
    ⟨_, by simp only [mem_Ici]; linarith, rfl⟩
  have q0 := v 0 le_rfl
  have q1 := v (π / 2) (by positivity)
  have q2 := v π (by positivity)
  have p0 := p 0 le_rfl
  have p1 := p (π / 2) (by positivity)
  have p2 := p π (by positivity)
  have m0 := m 0 le_rfl
  have m1 := m (π / 2) (by positivity)
  have m2 := m π (by positivity)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at q0
  rw [show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I] at q1
  rw [Complex.exp_pi_mul_I] at q2
  generalize ‖G (k * (2 * π) + 0)‖ = a at *
  generalize ‖G (k * (2 * π) + π / 2)‖ = b at *
  generalize ‖G (k * (2 * π) + π)‖ = c at *
  rw [q0] at m0; rw [q1] at m1; rw [q2] at m2
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem m0).1 hc
  obtain ⟨r1, e1⟩ := hd _ m1
  obtain ⟨r2, e2⟩ := hd _ m2
  have e1r := congrArg Complex.re e1
  have e1i := congrArg Complex.im e1
  have e2r := congrArg Complex.re e2
  have e2i := congrArg Complex.im e2
  simp at e1r e1i e2r e2i
  rcases e2i with h | h
  · rw [h] at e2r; linarith
  · rw [h] at e1i; linarith

end P2503

open OMA.S_arxiv_2503_11847_c2 P2503 Filter Topology Set Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847_c2.main := by
  intro F F' G G' h0 hr hp hu hd
  have prop : ∀ n, Tendsto (fun t => ‖F n t‖) atTop atTop := by
    intro n
    induction n with
    | zero =>
      have : Tendsto (fun t : ℝ => √(t / (2 * π))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * π)] with t ht
      rw [h0 t ht, spiral_norm]
    | succ n ih => exact proper_step (hr n) ih
  have hG : Tendsto (fun t => ‖G t‖) atTop atTop := by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).exists
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) (prop n))
    filter_upwards [eventually_ge_atTop (2 * π)] with t ht
    have a := hn t ht
    rw [dist_comm, dist_eq_norm] at a
    have := norm_sub_norm_le (F n t) (G t)
    linarith
  have pol : ∀ t ∈ Ici (2 * π), G t = ‖G t‖ * Complex.exp (t * Complex.I) := by
    intro t ht
    have a := hu.tendsto_at ht
    have b : Tendsto (fun n => (‖F n t‖ : ℂ) * Complex.exp (t * Complex.I)) atTop
        (𝓝 (‖G t‖ * Complex.exp (t * Complex.I))) :=
      ((Complex.continuous_ofReal.tendsto _).comp a.norm).mul_const _
    refine tendsto_nhds_unique a (b.congr fun n => (hp n t ht).symm)
  refine ⟨⟨fun t ht => ⟨(hd t ht).1, (hd t ht).2.1, ?_⟩, not_collinear G pol hG⟩, pol, hG⟩
  have ne := (hd t ht).2.1
  choose φ _ _ _ hφ using fun n => (hr n).front
  have lim : Tendsto (fun n => F n (φ n t)) atTop (𝓝 (frontPoint (G t) (G' t))) := by
    have a : Tendsto (fun n => F (n + 1) t) atTop (𝓝 (G t)) := (tendsto_add_atTop_iff_nat 1).2 (hu.tendsto_at ht)
    have b : Tendsto (fun n => F' (n + 1) t) atTop (𝓝 (G' t)) := (tendsto_add_atTop_iff_nat 1).2 (hd t ht).2.2
    have c : Tendsto (fun n => frontPoint (F (n + 1) t) (F' (n + 1) t)) atTop (𝓝 (frontPoint (G t) (G' t))) :=
      a.add ((b.norm.inv₀ (norm_ne_zero_iff.2 ne)).smul b)
    exact c.congr fun n => ((hφ n t ht).2).symm
  have lim2 : Tendsto (fun n => G (φ n t)) atTop (𝓝 (frontPoint (G t) (G' t))) := by
    have z : Tendsto (fun n => G (φ n t) - F n (φ n t)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn
      have := hn (φ n t) (hφ n t ht).1
      rwa [dist_zero_right, ← dist_eq_norm]
    simpa using z.add lim
  set w := frontPoint (G t) (G' t)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hG.eventually_gt_atTop (‖w‖ + 1))
  have cont : ContinuousOn G (Ici (2 * π)) := fun s hs => (hd s hs).1.continuousWithinAt
  have cl : IsClosed (G '' Icc (2 * π) R) := (isCompact_Icc.image_of_continuousOn (cont.mono Icc_subset_Ici_self)).isClosed
  refine image_mono Icc_subset_Ici_self (cl.mem_of_tendsto lim2 ?_)
  filter_upwards [lim2.norm.eventually_lt_const (lt_add_one ‖w‖)] with n hn
  refine ⟨φ n t, ⟨(hφ n t ht).1, ?_⟩, rfl⟩
  by_contra! h
  linarith [hR _ h.le]
