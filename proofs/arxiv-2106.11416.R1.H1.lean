import OMAReductions.R_arxiv_2106_11416_R1
import Mathlib

/-!
# The index formula for a planar field with inward pointing punctures

Target: `arxiv-2106.11416.R1.H1`, a step of the reduction `reductions/arxiv-2106.11416.R1.lean`.
Question: https://arxiv.org/abs/2106.11416

Let `G` be a field on the plane, strictly differentiable off a finite set `A`. It points inward near each point of `A` and
outward near infinity, and its zeros off `A` are regular and finite in number. Let `P` and `N` be the numbers of zeros with positive
and negative determinant. Then `P - N = 1 - |A|`, stated as `(P + N) + 1 = |A| + 2 P`.

**The result is known.** It is a case of the Poincare-Hopf index theorem in the plane; see J. Milnor, *Topology from the Differentiable
Viewpoint*, section 6. It does not bound the number of equilibria. The other step of the reduction, H2, is not treated here.

The proof avoids degree theory. `Idx g s n` says that on arbitrarily small circles about `s`, `g x = (x - s)^n exp(L x)` with `L`
continuous.

1. `disc_log`: a continuous function without zeros on a closed disc has a continuous logarithm.
2. `circle_pow`: if `x^k` has a continuous logarithm on a circle about `0`, then `k = 0`.
3. `idx_disc`, `idx_sum`: the indices inside a disc add up to the exponent on its boundary. Divide by `(x - s)^n` and fill the small disc
   with an extension of the logarithm (Tietze).
4. `idx_inward`, `idx_zero`: an inward puncture has index 1, a regular zero has the sign of its determinant as index.
5. `complex_count`, `index_formula`: the count in the complex plane, and the transfer to `EuclideanSpace`.
-/

/-! ### Part: Lg -/
section
open Set Filter Topology Metric

namespace PlaneIdx

/-- A continuous function without zeros on a closed disc has a continuous logarithm. -/
lemma disc_log {g : ℂ → ℂ} {R : ℝ} (hg : ContinuousOn g (closedBall 0 R))
    (h0 : ∀ x ∈ closedBall (0 : ℂ) R, g x ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 R) ∧
      ∀ x ∈ closedBall (0 : ℂ) R, g x = Complex.exp (L x) := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨0, by simp [closedBall_eq_empty.mpr hR], by simp [closedBall_eq_empty.mpr hR]⟩
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn ⟨0, h00⟩ hg.norm
  have hm : 0 < ‖g x0‖ := norm_pos_iff.mpr (h0 x0 hx0)
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg) ‖g x0‖ hm
  obtain ⟨N, hN⟩ := exists_nat_gt (R / d)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hR hd.le) hN
  let p : ℕ → ℂ → ℂ := fun k x => ((k / N : ℝ) : ℂ) * x
  have hp : ∀ k ≤ N, ∀ x ∈ closedBall (0 : ℂ) R, p k x ∈ closedBall (0 : ℂ) R := by
    intro k hk x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 : (k / N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ k / N := by positivity
    simp only [p, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
    nlinarith [norm_nonneg x]
  have hpc : ∀ k, Continuous (p k) := fun k => by fun_prop
  have hsl : ∀ k < N, ∀ x ∈ closedBall (0 : ℂ) R,
      g (p (k + 1) x) / g (p k x) ∈ Complex.slitPlane := by
    intro k hk x hx
    have a := hp k hk.le x hx
    have b := hp (k + 1) hk x hx
    have hdist : dist (p (k + 1) x) (p k x) < d := by
      have e : p (k + 1) x - p k x = ((1 / N : ℝ) : ℂ) * x := by
        simp only [p]; push_cast; ring
      rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      rw [mem_closedBall_zero_iff] at hx
      rw [div_lt_iff₀ hd] at hN
      rw [one_div, inv_mul_lt_iff₀ hN0]
      linarith
    have h1 := hu _ b _ a hdist
    have h2 : ‖g x0‖ ≤ ‖g (p k x)‖ := hmin a
    have h3 := h0 _ a
    have h4 : ‖g (p (k + 1) x) / g (p k x) - 1‖ < 1 := by
      rw [div_sub_one h3, norm_div, div_lt_one (norm_pos_iff.mpr h3), ← dist_eq_norm]
      exact h1.trans_le h2
    have h5 := Complex.mem_slitPlane_of_norm_lt_one h4
    simpa using h5
  refine ⟨fun x => Complex.log (g 0) +
    ∑ k ∈ Finset.range N, Complex.log (g (p (k + 1) x) / g (p k x)), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_)
    have hk := Finset.mem_range.mp hk
    refine ContinuousOn.clog ?_ (hsl k hk)
    exact (hg.comp (hpc _).continuousOn (hp (k + 1) hk)).div
      (hg.comp (hpc _).continuousOn (hp k hk.le)) (fun x hx => h0 _ (hp k hk.le x hx))
  · intro x hx
    have key : ∀ n ≤ N, g (p n x) = Complex.exp (Complex.log (g 0) +
        ∑ k ∈ Finset.range n, Complex.log (g (p (k + 1) x) / g (p k x))) := by
      intro n
      induction n with
      | zero => intro _; simp [p, Complex.exp_log (h0 0 h00)]
      | succ n ih =>
        intro hn
        have hn' : n < N := hn
        rw [Finset.sum_range_succ, ← add_assoc, Complex.exp_add, ← ih hn'.le,
          Complex.exp_log (Complex.slitPlane_ne_zero (hsl n hn' x hx)),
          mul_div_cancel₀ _ (h0 _ (hp n hn'.le x hx))]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have e : p N x = x := by simp [p, div_self hNc]
    have := key N le_rfl
    rwa [e] at this

/-- A power of `x` with a continuous logarithm on a circle about `0` has exponent zero. -/
lemma circle_pow {k : ℤ} {R : ℝ} (hR : 0 < R) {L : ℂ → ℂ} (hL : ContinuousOn L (sphere 0 R))
    (h : ∀ x ∈ sphere (0 : ℂ) R, x ^ k = Complex.exp (L x)) : k = 0 := by
  let c : ℝ → ℂ := fun t => R * Complex.exp (t * Complex.I)
  have hc : ∀ t, c t ∈ sphere (0 : ℂ) R := fun t => by
    simp [c, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]
  have hcc : Continuous c := by fun_prop
  let f : ℝ → ℂ := fun t => L (c t) - k * (Real.log R + t * Complex.I)
  have hf : Continuous f :=
    (hL.comp_continuous hcc hc).sub (by fun_prop)
  have hce : ∀ t : ℝ, c t = Complex.exp (Real.log R + t * Complex.I) := fun t => by
    simp only [c]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
  have hf1 : ∀ t, Complex.exp (f t) = 1 := by
    intro t
    simp only [f]
    rw [Complex.exp_sub, ← h _ (hc t), hce, Complex.exp_int_mul, div_self]
    exact zpow_ne_zero _ (Complex.exp_ne_zero _)
  choose n hn using fun t => Complex.exp_eq_one_iff.mp (hf1 t)
  have hnc : Continuous fun t => ((n t : ℤ) : ℝ) := by
    have : (fun t => ((n t : ℤ) : ℝ)) = fun t => (f t).im / (2 * Real.pi) := by
      funext t
      rw [hn t]
      have : ((n t : ℂ) * (2 * Real.pi * Complex.I)).im = n t * (2 * Real.pi) := by
        simp
      rw [this, mul_div_cancel_right₀ _ (by positivity)]
    rw [this]
    fun_prop
  have hni : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hnc
  have e : n 0 = n (2 * Real.pi) := PreconnectedSpace.constant inferInstance hni
  have ec : c (2 * Real.pi) = c 0 := by
    simp [c, Complex.exp_two_pi_mul_I]
  have e2 : f 0 = f (2 * Real.pi) := by rw [hn, hn, e]
  simp only [f, ec] at e2
  have e3 : (k : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast at e2
    linear_combination e2
  have h4 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  exact_mod_cast (mul_eq_zero.mp e3).resolve_right h4

end PlaneIdx
end

/-! ### Part: Ind -/
section
open Set Filter Topology Metric

namespace PlaneIdx

/-- On arbitrarily small circles about `s` the map is `(x - s)^n` times a continuous exponential. -/
def Idx (g : ℂ → ℂ) (s : ℂ) (n : ℤ) : Prop :=
  ∀ ε > 0, ∃ r, 0 < r ∧ r < ε ∧ ∃ L : ℂ → ℂ, ContinuousOn L (sphere s r) ∧
    ∀ x ∈ sphere s r, g x = (x - s) ^ n * Complex.exp (L x)

/-- Two maps whose quotient avoids the negative half-line near `s` have the same index. -/
lemma Idx.slit {g h : ℂ → ℂ} {s : ℂ} {n : ℤ} (hi : Idx h s n)
    (H : ∀ᶠ x in 𝓝[≠] s, ContinuousAt g x ∧ ContinuousAt h x ∧ g x / h x ∈ Complex.slitPlane) :
    Idx g s n := by
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at H
  obtain ⟨d, hd, H⟩ := H
  obtain ⟨r, hr, hrε, L, hL, he⟩ := hi (min ε d) (lt_min hε hd)
  have H' : ∀ x ∈ sphere s r,
      ContinuousAt g x ∧ ContinuousAt h x ∧ g x / h x ∈ Complex.slitPlane := by
    intro x hx
    refine H ?_ ?_
    · rw [mem_sphere.mp hx]; exact hrε.trans_le (min_le_right _ _)
    · rintro rfl
      simp at hx
      exact hr.ne hx
  have hne : ∀ x ∈ sphere s r, h x ≠ 0 := fun x hx h0 =>
    Complex.slitPlane_ne_zero (H' x hx).2.2 (by simp [h0])
  refine ⟨r, hr, hrε.trans_le (min_le_left _ _), fun x => L x + Complex.log (g x / h x), ?_, ?_⟩
  · refine hL.add fun x hx => ?_
    exact (((H' x hx).1.div (H' x hx).2.1 (hne x hx)).clog (H' x hx).2.2).continuousWithinAt
  · intro x hx
    rw [Complex.exp_add, ← mul_assoc, ← he x hx,
      Complex.exp_log (Complex.slitPlane_ne_zero (H' x hx).2.2), mul_div_cancel₀ _ (hne x hx)]

lemma Idx.congr {g h : ℂ → ℂ} {s : ℂ} {n : ℤ} (hi : Idx h s n) (H : g =ᶠ[𝓝 s] h) :
    Idx g s n := by
  intro ε hε
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp H
  obtain ⟨r, hr, hrε, L, hL, he⟩ := hi (min ε d) (lt_min hε hd)
  refine ⟨r, hr, hrε.trans_le (min_le_left _ _), L, hL, fun x hx => ?_⟩
  rw [H (by rw [mem_sphere.mp hx]; exact hrε.trans_le (min_le_right _ _)), he x hx]

/-- Multiplication by a constant does not change the index. -/
lemma Idx.const_mul {g : ℂ → ℂ} {s c : ℂ} {n : ℤ} (hi : Idx g s n) (hc : c ≠ 0) :
    Idx (fun x => c * g x) s n := by
  intro ε hε
  obtain ⟨r, hr, hrε, L, hL, he⟩ := hi ε hε
  refine ⟨r, hr, hrε, fun x => Complex.log c + L x, continuousOn_const.add hL, fun x hx => ?_⟩
  simp only
  rw [Complex.exp_add, Complex.exp_log hc, he x hx]
  ring

/-- Multiplication by a continuous function without zeros does not change the index. -/
lemma Idx.mul {g q : ℂ → ℂ} {s : ℂ} {n : ℤ} (hi : Idx g s n)
    (hq : ∀ᶠ x in 𝓝 s, ContinuousAt q x) (h0 : q s ≠ 0) :
    Idx (fun x => q x * g x) s n := by
  intro ε hε
  have hsl : ∀ᶠ x in 𝓝 s, q x / q s ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun x => q x / q s) s := hq.self_of_nhds.div_const _
    refine hc.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [div_self h0]
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.mp (hq.and hsl)
  obtain ⟨r, hr, hrε, L, hL, he⟩ := hi (min ε d) (lt_min hε hd)
  have H' : ∀ x ∈ sphere s r, ContinuousAt q x ∧ q x / q s ∈ Complex.slitPlane := fun x hx =>
    H (by rw [mem_sphere.mp hx]; exact hrε.trans_le (min_le_right _ _))
  refine ⟨r, hr, hrε.trans_le (min_le_left _ _),
    fun x => L x + (Complex.log (q s) + Complex.log (q x / q s)), ?_, ?_⟩
  · refine hL.add (continuousOn_const.add fun x hx => ?_)
    exact (((H' x hx).1.div_const _).clog (H' x hx).2).continuousWithinAt
  · intro x hx
    simp only
    rw [he x hx, Complex.exp_add, Complex.exp_add, Complex.exp_log h0,
      Complex.exp_log (Complex.slitPlane_ne_zero (H' x hx).2), mul_div_cancel₀ _ h0]
    ring

/-- The index formula on a disc: the boundary values are determined by the indices inside. -/
lemma idx_disc {R : ℝ} (n : ℂ → ℤ) (S : Finset ℂ) : ∀ g : ℂ → ℂ, (S : Set ℂ) ⊆ ball 0 R →
    ContinuousOn g (closedBall 0 R \ S) → (∀ x ∈ closedBall (0 : ℂ) R \ S, g x ≠ 0) →
    (∀ s ∈ S, Idx g s (n s)) →
    ∃ L : ℂ → ℂ, ContinuousOn L (sphere 0 R) ∧
      ∀ x ∈ sphere (0 : ℂ) R, g x = (∏ s ∈ S, (x - s) ^ n s) * Complex.exp (L x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g _ hg h0 _
    obtain ⟨L, hL, he⟩ := disc_log (g := g) (R := R) (by simpa using hg) (by simpa using h0)
    exact ⟨L, hL.mono sphere_subset_closedBall, fun x hx => by
      simpa using he x (sphere_subset_closedBall hx)⟩
  | insert a S ha ih =>
    intro g hS hg h0 hi
    rw [Finset.coe_insert] at hS hg h0
    have haR : a ∈ ball (0 : ℂ) R := hS (mem_insert _ _)
    have hSR : (S : Set ℂ) ⊆ ball 0 R := (subset_insert _ _).trans hS
    have hU : IsOpen (ball (0 : ℂ) R \ S) := isOpen_ball.sdiff S.finite_toSet.isClosed
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a ⟨haR, by simpa using ha⟩
    obtain ⟨r, hr, hrε, L, hL, he⟩ := hi a (Finset.mem_insert_self _ _) ε hε
    have hB : closedBall a r ⊆ ball (0 : ℂ) R \ S := (closedBall_subset_ball hrε).trans hεU
    obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := a) (ε := r))
      ⟨(sphere a r).domRestrict L, hL.domRestrict⟩
    have hFL : ∀ x ∈ sphere a r, F x = L x := fun x hx =>
      congrArg (fun f : C(sphere a r, ℂ) => f ⟨x, hx⟩) hF
    let q : ℂ → ℂ := fun x => (x - a) ^ (-n a)
    have hq : ∀ x, x ≠ a → ContinuousAt q x := fun x hx =>
      (continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl (sub_ne_zero.mpr hx))
    have hq0 : ∀ x, x ≠ a → q x ≠ 0 := fun x hx => zpow_ne_zero _ (sub_ne_zero.mpr hx)
    let G : ℂ → ℂ := fun x => if x ∈ closedBall a r then Complex.exp (F x) else q x * g x
    have hout : ∀ x ∉ closedBall a r, G x = q x * g x := fun x hx => if_neg hx
    have hna : ∀ x ∉ closedBall a r, x ≠ a := by
      rintro x hx rfl
      exact hx (mem_closedBall_self hr.le)
    have hGc : ContinuousOn G (closedBall 0 R \ S) := by
      refine ContinuousOn.if ?_ ?_ ?_
      · intro x hx
        have hx' : x ∈ sphere a r := by
          have := hx.2
          rwa [show {y | y ∈ closedBall a r} = closedBall a r from rfl,
            frontier_closedBall _ hr.ne'] at this
        have hxa : x ≠ a := by
          rintro rfl
          simp at hx'
          exact hr.ne hx'
        rw [hFL x hx', he x hx', ← mul_assoc]
        simp only [q]
        rw [← zpow_add₀ (sub_ne_zero.mpr hxa)]
        simp
      · exact (Complex.continuous_exp.comp F.continuous).continuousOn
      · have hsub : closure {x | ¬ x ∈ closedBall a r} ⊆ {x | r ≤ dist x a} := by
          refine closure_minimal (fun x hx => ?_)
            (isClosed_le continuous_const (continuous_id.dist continuous_const))
          simp only [mem_closedBall, not_le, mem_ofPred_eq] at hx ⊢
          exact hx.le
        have hxa : ∀ x ∈ (closedBall (0 : ℂ) R \ S) ∩ closure {x | ¬ x ∈ closedBall a r},
            x ≠ a := by
          rintro x hx rfl
          have := hsub hx.2
          simp at this
          linarith
        refine ContinuousOn.mul (fun x hx => (hq x (hxa x hx)).continuousWithinAt) (hg.mono ?_)
        intro x hx
        refine ⟨hx.1.1, ?_⟩
        rintro (h | h)
        · exact hxa x hx h
        · exact hx.1.2 h
    have hG0 : ∀ x ∈ closedBall (0 : ℂ) R \ S, G x ≠ 0 := by
      intro x hx
      by_cases hxb : x ∈ closedBall a r
      · simp only [G, if_pos hxb]; exact Complex.exp_ne_zero _
      · rw [hout x hxb]
        refine mul_ne_zero (hq0 x (hna x hxb)) (h0 x ⟨hx.1, ?_⟩)
        rintro (h | h)
        · exact hna x hxb h
        · exact hx.2 h
    have hGi : ∀ s ∈ S, Idx G s (n s) := by
      intro s hs
      have hsb : s ∉ closedBall a r := fun h => (hB h).2 hs
      have hev : ∀ᶠ x in 𝓝 s, x ∉ closedBall a r :=
        isClosed_closedBall.isOpen_compl.mem_nhds hsb
      exact ((hi s (Finset.mem_insert_of_mem hs)).mul
        (hev.mono fun x hx => hq x (hna x hx)) (hq0 s (hna s hsb))).congr (hev.mono hout)
    obtain ⟨M, hM, hMe⟩ := ih G hSR hGc hG0 hGi
    refine ⟨M, hM, fun x hx => ?_⟩
    have hxb : x ∉ closedBall a r := by
      intro h
      have := (hB h).1
      rw [mem_ball] at this
      rw [mem_sphere] at hx
      linarith
    have h1 := hMe x hx
    rw [hout x hxb] at h1
    have h2 := zpow_ne_zero (n a) (sub_ne_zero.mpr (hna x hxb))
    rw [Finset.prod_insert ha, mul_assoc, ← h1]
    simp only [q]
    rw [zpow_neg, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

lemma zpow_sum {x : ℂ} (hx : x ≠ 0) (n : ℂ → ℤ) (S : Finset ℂ) :
    x ^ (∑ s ∈ S, n s) = ∏ s ∈ S, x ^ n s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

/-- The indices inside add up to the winding exponent on the boundary. -/
lemma idx_sum {R : ℝ} (hR : 0 < R) (n : ℂ → ℤ) (S : Finset ℂ) {g : ℂ → ℂ}
    (hS : (S : Set ℂ) ⊆ ball 0 R)
    (hg : ContinuousOn g (closedBall 0 R \ S)) (h0 : ∀ x ∈ closedBall (0 : ℂ) R \ S, g x ≠ 0)
    (hi : ∀ s ∈ S, Idx g s (n s)) {m : ℤ} {M : ℂ → ℂ} (hM : ContinuousOn M (sphere 0 R))
    (hm : ∀ x ∈ sphere (0 : ℂ) R, g x = x ^ m * Complex.exp (M x)) :
    ∑ s ∈ S, n s = m := by
  obtain ⟨L, hL, he⟩ := idx_disc n S g hS hg h0 hi
  have hx0 : ∀ x ∈ sphere (0 : ℂ) R, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
    exact hR.ne hx
  have hsl : ∀ s ∈ S, ∀ x ∈ sphere (0 : ℂ) R, (x - s) / x ∈ Complex.slitPlane := by
    intro s hs x hx
    have h1 : ‖(x - s) / x - 1‖ < 1 := by
      rw [div_sub_one (hx0 x hx), norm_div, div_lt_one (norm_pos_iff.mpr (hx0 x hx)),
        mem_sphere_zero_iff_norm.mp hx]
      have := mem_ball_zero_iff.mp (hS hs)
      simpa using this
    simpa using Complex.mem_slitPlane_of_norm_lt_one h1
  have hprod : ∀ x ∈ sphere (0 : ℂ) R, ∏ s ∈ S, (x - s) ^ n s =
      x ^ (∑ s ∈ S, n s) * Complex.exp (∑ s ∈ S, n s * Complex.log ((x - s) / x)) := by
    intro x hx
    rw [Complex.exp_sum, zpow_sum (hx0 x hx), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Complex.exp_int_mul, Complex.exp_log (Complex.slitPlane_ne_zero (hsl s hs x hx)),
      ← mul_zpow, mul_div_cancel₀ _ (hx0 x hx)]
  have key : ∑ s ∈ S, n s - m = 0 := by
    refine circle_pow hR (L := fun x =>
      M x - L x - ∑ s ∈ S, n s * Complex.log ((x - s) / x)) ?_ ?_
    · refine (hM.sub hL).sub (continuousOn_finsetSum _ fun s hs => ?_)
      refine continuousOn_const.mul (ContinuousOn.clog ?_ (hsl s hs))
      exact (continuousOn_id.sub continuousOn_const).div continuousOn_id hx0
    · intro x hx
      have h1 := he x hx
      rw [hm x hx, hprod x hx] at h1
      rw [zpow_sub₀ (hx0 x hx), Complex.exp_sub, Complex.exp_sub]
      have a1 := zpow_ne_zero m (hx0 x hx)
      have a2 := Complex.exp_ne_zero (L x)
      have a3 := Complex.exp_ne_zero (∑ s ∈ S, n s * Complex.log ((x - s) / x))
      field_simp
      linear_combination -h1
  linarith

end PlaneIdx
end

/-! ### Part: Loc -/
section
open Set Filter Topology Metric
open scoped ComplexConjugate

namespace PlaneIdx

lemma idx_id (s : ℂ) : Idx (fun x => x - s) s 1 := fun ε hε =>
  ⟨ε / 2, half_pos hε, half_lt_self hε, 0, continuousOn_const, fun x _ => by simp⟩

lemma idx_conj (s : ℂ) : Idx (fun x => conj (x - s)) s (-1) := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, half_lt_self hε, fun _ => Complex.log (((ε / 2 : ℝ) : ℂ) ^ 2),
    continuousOn_const, fun x hx => ?_⟩
  have hr : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
  have hn : ‖x - s‖ = ε / 2 := by rw [← dist_eq_norm]; exact hx
  have h0 : x - s ≠ 0 := by
    rw [← norm_pos_iff, hn]; exact half_pos hε
  rw [Complex.exp_log (pow_ne_zero 2 hr), ← hn, ← Complex.conj_mul', zpow_neg_one]
  field_simp

/-- An inward pointing field has index one. -/
lemma idx_inward {g : ℂ → ℂ} {s : ℂ}
    (H : ∀ᶠ x in 𝓝[≠] s, ContinuousAt g x ∧ (g x * conj (x - s)).re < 0) : Idx g s 1 := by
  have h1 : Idx (fun x => (-1 : ℂ) * (x - s)) s 1 := (idx_id s).const_mul (by norm_num)
  refine h1.slit ?_
  filter_upwards [H, self_mem_nhdsWithin] with x hx hxs
  have h0 : x - s ≠ 0 := sub_ne_zero.mpr hxs
  refine ⟨hx.1, by fun_prop, Or.inl ?_⟩
  have e : g x / (-1 * (x - s)) = ((-(1 / ‖x - s‖ ^ 2) : ℝ) : ℂ) * (g x * conj (x - s)) := by
    have hc : conj (x - s) ≠ 0 := (map_ne_zero _).mpr h0
    have := Complex.mul_conj' (x - s)
    push_cast
    rw [← this]
    field_simp
  rw [e, Complex.re_ofReal_mul]
  have : 0 < 1 / ‖x - s‖ ^ 2 := by
    have := norm_pos_iff.mpr h0
    positivity
  nlinarith [hx.2]

/-- A real linear map of the plane in complex coordinates. -/
lemma lin_split (D : ℂ →L[ℝ] ℂ) : ∃ a b : ℂ, (∀ w, D w = a * w + b * conj w) ∧
    D.det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  refine ⟨(D 1 - Complex.I * D Complex.I) / 2, (D 1 + Complex.I * D Complex.I) / 2, ?_, ?_⟩
  · intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp [Complex.re_add_im]
    have h1 : D w = w.re * D 1 + w.im * D Complex.I := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]
      simp
    have h2 : conj w = w.re - w.im * Complex.I := by
      apply Complex.ext <;> simp
    have h3 : w = w.re + w.im * Complex.I := (Complex.re_add_im w).symm
    rw [h1, h2]
    conv_rhs => rw [h3]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    linear_combination ((w.im : ℂ) * D Complex.I) * Complex.I_sq
  · have hd : D.det = (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
      change LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) = _
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    rw [hd, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring

/-- The index of a regular zero is the sign of the determinant. -/
lemma idx_zero {g : ℂ → ℂ} {s : ℂ} {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt g D s) (h0 : g s = 0)
    (hc : ∀ᶠ x in 𝓝 s, ContinuousAt g x) :
    (0 < D.det → Idx g s 1) ∧ (D.det < 0 → Idx g s (-1)) := by
  obtain ⟨a, b, hab, hdet⟩ := lin_split D
  -- `g` is compared with the dominant one of its two linear parts
  have main : ∀ (h : ℂ → ℂ) (c e : ℝ), (∀ x, ContinuousAt h x) → 0 ≤ e → e < c →
      (∀ x, ‖h x‖ = c * ‖x - s‖) → (∀ x, ‖D (x - s) - h x‖ = e * ‖x - s‖) →
      ∀ᶠ x in 𝓝[≠] s, ContinuousAt g x ∧ ContinuousAt h x ∧ g x / h x ∈ Complex.slitPlane := by
    intro h c e hh he hec h1 h2
    have hl := (hasFDerivAt_iff_isLittleO.mp hD).def (half_pos (sub_pos.mpr hec))
    filter_upwards [nhdsWithin_le_nhds hl, nhdsWithin_le_nhds hc, self_mem_nhdsWithin]
      with x hx hcx hxs
    have hp : 0 < ‖x - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxs)
    have hhp : 0 < ‖h x‖ := by rw [h1]; exact mul_pos (he.trans_lt hec) hp
    have hh0 : h x ≠ 0 := norm_pos_iff.mp hhp
    refine ⟨hcx, hh x, ?_⟩
    have h3 : ‖g x / h x - 1‖ < 1 := by
      rw [div_sub_one hh0, norm_div, div_lt_one hhp]
      rw [h0, sub_zero] at hx
      calc ‖g x - h x‖ = ‖(g x - D (x - s)) + (D (x - s) - h x)‖ := by congr 1; ring
        _ ≤ ‖g x - D (x - s)‖ + ‖D (x - s) - h x‖ := norm_add_le _ _
        _ ≤ (c - e) / 2 * ‖x - s‖ + e * ‖x - s‖ := by rw [h2]; gcongr
        _ < ‖h x‖ := by rw [h1]; nlinarith
    simpa using Complex.mem_slitPlane_of_norm_lt_one h3
  constructor
  · intro hpos
    have hlt : ‖b‖ < ‖a‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
    refine ((idx_id s).const_mul ha).slit (main _ ‖a‖ ‖b‖ (fun x => by fun_prop)
      (norm_nonneg _) hlt (fun x => norm_mul _ _) fun x => ?_)
    rw [hab, add_sub_cancel_left, norm_mul, Complex.norm_conj]
  · intro hneg
    have hlt : ‖a‖ < ‖b‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
    refine ((idx_conj s).const_mul hb).slit (main _ ‖b‖ ‖a‖ (fun x => ?_)
      (norm_nonneg _) hlt (fun x => ?_) fun x => ?_)
    · exact (continuous_const.mul (Complex.continuous_conj.comp
        (continuous_id.sub continuous_const))).continuousAt
    · rw [norm_mul, Complex.norm_conj]
    · rw [hab, add_sub_cancel_right, norm_mul]

end PlaneIdx
end

/-! ### Part: Fin -/
section
open Set Filter Topology Metric
open scoped ComplexConjugate

namespace PlaneIdx

/-- The index formula in the complex plane. -/
lemma complex_count {A : Set ℂ} (hA : A.Finite) {g : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hD : ∀ x ∉ A, HasFDerivAt g (D x) x)
    (hin : ∀ a ∈ A, ∀ᶠ x in 𝓝[≠] a, (g x * conj (x - a)).re < 0)
    {R : ℝ} (hout : ∀ x : ℂ, R < ‖x‖ → 0 < (g x * conj x).re)
    (hreg : ∀ x ∉ A, g x = 0 → (D x).det ≠ 0)
    (hZ : {x | x ∉ A ∧ g x = 0}.Finite) :
    {x | x ∉ A ∧ g x = 0}.ncard + 1 =
      A.ncard + 2 * {x ∈ {x | x ∉ A ∧ g x = 0} | 0 < (D x).det}.ncard := by
  classical
  have hco : ∀ x ∉ A, ContinuousAt g x := fun x hx => (hD x hx).continuousAt
  have hAo : ∀ s ∉ A, ∀ᶠ x in 𝓝 s, x ∉ A := fun s hs => hA.isClosed.isOpen_compl.mem_nhds hs
  let a := hA.toFinset
  let z := hZ.toFinset
  let p := z.filter fun x => 0 < (D x).det
  let q := z.filter fun x => ¬ 0 < (D x).det
  have hma : ∀ x, x ∈ a ↔ x ∈ A := fun x => hA.mem_toFinset
  have hmz : ∀ x, x ∈ z ↔ x ∉ A ∧ g x = 0 := fun x => hZ.mem_toFinset
  have hdj : Disjoint a z := Finset.disjoint_left.mpr fun x h1 h2 =>
    ((hmz x).mp h2).1 ((hma x).mp h1)
  let n : ℂ → ℤ := fun x => if x ∈ A then 1 else if 0 < (D x).det then 1 else -1
  -- a disc containing everything
  obtain ⟨T, hT⟩ := ((a ∪ z).finite_toSet.isBounded).subset_ball 0
  let r := max (max T R) 0 + 1
  have hr0 : 0 < r := by have := le_max_right (max T R) 0; simp only [r]; linarith
  have hrT : T ≤ r := by
    have := (le_max_left T R).trans (le_max_left (max T R) 0); simp only [r]; linarith
  have hrR : R < r := by
    have := (le_max_right T R).trans (le_max_left (max T R) 0); simp only [r]; linarith
  have hoff : ∀ x ∈ closedBall (0 : ℂ) r \ ((a ∪ z : Finset ℂ) : Set ℂ), x ∉ A ∧ g x ≠ 0 := by
    intro x hx
    have h := hx.2
    rw [Finset.mem_coe, Finset.mem_union, hma, hmz] at h
    tauto
  have hx0 : ∀ x ∈ sphere (0 : ℂ) r, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
    exact hr0.ne hx
  have hsA : ∀ x ∈ sphere (0 : ℂ) r, x ∉ A := by
    intro x hx h
    have h1 := hT (show x ∈ ((a ∪ z : Finset ℂ) : Set ℂ) by simp [hma, h])
    rw [mem_ball] at h1
    rw [mem_sphere] at hx
    linarith
  have hsl : ∀ x ∈ sphere (0 : ℂ) r, g x / x ∈ Complex.slitPlane := by
    intro x hx
    have h0 := hx0 x hx
    have hp := hout x (by rw [mem_sphere_zero_iff_norm.mp hx]; exact hrR)
    left
    have e : g x / x = ((1 / ‖x‖ ^ 2 : ℝ) : ℂ) * (g x * conj x) := by
      have hc : conj x ≠ 0 := (map_ne_zero _).mpr h0
      push_cast
      rw [← Complex.mul_conj' x]
      field_simp
    rw [e, Complex.re_ofReal_mul]
    have := norm_pos_iff.mpr h0
    positivity
  have hsum : ∑ s ∈ a ∪ z, n s = 1 := by
    refine idx_sum hr0 n (a ∪ z) (g := g) (hT.trans (ball_subset_ball hrT))
      (fun x hx => (hco x (hoff x hx).1).continuousWithinAt) (fun x hx => (hoff x hx).2) ?_
      (m := 1) (M := fun x => Complex.log (g x / x)) ?_ ?_
    · intro s hs
      by_cases hsA : s ∈ A
      · simp only [n, if_pos hsA]
        refine idx_inward ?_
        have h1 : ∀ᶠ x in 𝓝[≠] s, x ∉ A := by
          have h2 := (hA.subset (sdiff_subset (t := {s}))).isClosed.isOpen_compl.mem_nhds
            (show s ∈ (A \ {s})ᶜ by simp)
          filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with x hx hxs hxA
          exact hx ⟨hxA, hxs⟩
        filter_upwards [hin s hsA, h1] with x hx hxA
        exact ⟨hco x hxA, hx⟩
      · have hsz : g s = 0 := by
          rw [Finset.mem_union, hma, hmz] at hs
          tauto
        have h := idx_zero (hD s hsA) hsz ((hAo s hsA).mono hco)
        by_cases hd : 0 < (D s).det
        · simp only [n, if_neg hsA, if_pos hd]
          exact h.1 hd
        · simp only [n, if_neg hsA, if_neg hd]
          exact h.2 (lt_of_le_of_ne (not_lt.mp hd) (hreg s hsA hsz))
    · exact ContinuousOn.clog (ContinuousOn.div
        (fun x hx => (hco x (hsA x hx)).continuousWithinAt) continuousOn_id hx0) hsl
    · intro x hx
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hsl x hx)), zpow_one,
        mul_div_cancel₀ _ (hx0 x hx)]
  rw [Finset.sum_union hdj, ← Finset.sum_filter_add_sum_filter_not z fun x => 0 < (D x).det] at hsum
  have s1 : ∑ x ∈ a, n x = a.card := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    exact Finset.sum_congr rfl fun x hx => if_pos ((hma x).mp hx)
  have s2 : ∑ x ∈ p, n x = p.card := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.mem_filter.mp hx
    simp only [n, if_neg ((hmz x).mp h.1).1, if_pos h.2]
  have s3 : ∑ x ∈ q, n x = -q.card := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.mem_filter.mp hx
    simp only [n, if_neg ((hmz x).mp h.1).1, if_neg h.2]
  have s4 : p.card + q.card = z.card := Finset.card_filter_add_card_filter_not _
  have c1 : {x | x ∉ A ∧ g x = 0}.ncard = z.card := Set.ncard_eq_toFinset_card _ hZ
  have c2 : A.ncard = a.card := Set.ncard_eq_toFinset_card _ hA
  have c3 : {x ∈ {x | x ∉ A ∧ g x = 0} | 0 < (D x).det}.ncard = p.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [p, Finset.coe_filter, hmz, mem_ofPred_eq]
  change _ + (∑ x ∈ p, n x + ∑ x ∈ q, n x) = 1 at hsum
  rw [s1, s2, s3] at hsum
  rw [c1, c2, c3]
  omega

end PlaneIdx
end

/-! ### Part: Sol -/
section
open Set Filter Topology Metric
open scoped ComplexConjugate

namespace PlaneIdx

/-- The field `G` in the complex coordinate `e`, and its derivative. -/
lemma transfer {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (e : ℂ ≃ₗᵢ[ℝ] P) (L : P →L[ℝ] P) :
    ∃ D : ℂ →L[ℝ] ℂ, D.det = L.det ∧
      ∀ (G : P → P) (x : ℂ), HasFDerivAt G L (e x) → HasFDerivAt (fun y => e.symm (G (e y))) D x := by
  let E : ℂ →L[ℝ] P := (e.toContinuousLinearEquiv : ℂ →L[ℝ] P)
  let E' : P →L[ℝ] ℂ := (e.symm.toContinuousLinearEquiv : P →L[ℝ] ℂ)
  refine ⟨E'.comp (L.comp E), ?_, fun G x h => ?_⟩
  · exact LinearMap.det_conj (L : P →ₗ[ℝ] P) e.symm.toLinearEquiv
  · exact E'.hasFDerivAt.comp x (h.comp x E.hasFDerivAt)

/-- The index formula for a planar field with finitely many inward pointing punctures. -/
theorem index_formula : OMA.R_arxiv_2106_11416_R1.H1 := by
  intro A hA G hd hin ⟨R, hout⟩ hreg Z hZ
  obtain ⟨e⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨Complex.orthonormalBasisOneI.repr⟩
  let g : ℂ → ℂ := fun x => e.symm (G (e x))
  choose D hdet hDd using fun x : ℂ => transfer e (fderiv ℝ G (e x))
  have hg0 : ∀ x, g x = 0 ↔ G (e x) = 0 := fun x => by simp [g]
  have hinner : ∀ x a : ℂ, (g x * conj (x - a)).re = inner ℝ (G (e x)) (e x - e a) := by
    intro x a
    have h1 : G (e x) = e (g x) := by simp [g]
    rw [h1, ← map_sub, e.inner_map_map, Complex.inner, ← Complex.conj_re]
    simp
    ring
  have hZe : {x | x ∉ e ⁻¹' A ∧ g x = 0} = e ⁻¹' Z := by
    ext x
    simp [Z, hg0]
  have hcount := complex_count (A := e ⁻¹' A) (hA.preimage e.injective.injOn) (g := g) (D := D)
    (R := R) ?_ ?_ ?_ ?_ ?_
  · rw [hZe] at hcount
    have hP : {x ∈ e ⁻¹' Z | 0 < (D x).det} = e ⁻¹' {x ∈ Z | 0 < (fderiv ℝ G x).det} := by
      ext x
      simp [hdet]
    have hn : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), (e ⁻¹' S).ncard = S.ncard := fun S =>
      Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])
    rwa [hP, hn, hn, hn] at hcount
  · intro x hx
    exact hDd x G x (hd (e x) hx).hasFDerivAt
  · intro a ha
    have ht : Tendsto e (𝓝[≠] a) (𝓝[≠] (e a)) :=
      e.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        fun x hx h => hx (e.injective h)
    filter_upwards [ht.eventually (hin (e a) ha)] with x hx
    rwa [hinner]
  · intro x hx
    have h := hinner x 0
    rw [sub_zero, map_zero, sub_zero] at h
    rw [h]
    exact hout _ (by rwa [e.norm_map])
  · intro x hx h0
    rw [hdet]
    exact hreg _ hx ((hg0 x).mp h0)
  · rw [hZe]
    exact hZ.preimage e.injective.injOn

end PlaneIdx
end

/-- The signed count of zeros of a planar field with inward punctures, pointing outward at infinity. -/
theorem OMA.solution : OMA.R_arxiv_2106_11416_R1.H1 := PlaneIdx.index_formula
