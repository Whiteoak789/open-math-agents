import OMAStatements.S_arxiv_2305_03654_c2
import Mathlib

/-! ## Proof

Use `x = v - (Λ / c) v₁` as the independent variable. It runs from `0` at the burnt end to `1` at
the ignition point. In this variable the concentration `V`, the rate `V ^ α / c ^ 2` and the
temperature deficit `Z = 1 - u` satisfy first-order equations that can be compared for two
sets of parameters. This gives the speeds. For the width with the ignition temperature as
parameter, `V (x / c)` is compared in the same way. For the other two parameters the rate
`P = V ^ α / c ^ 2` satisfies a second-order equation whose right side increases in `α`, `Λ` and
`P`. So the difference of two rates has no positive interior maximum and changes its sign at most
once, and then the widths are compared through the value of the temperature at the ignition
point. -/

namespace FlameSpeed

open Set Filter Topology

theorem canc (a : ℝ) {b : ℝ} (hb : b ≠ 0) : b * (a / b) = a := by
  calc b * (a / b) = (b * b⁻¹) * a := by ring
    _ = a := by rw [mul_inv_cancel₀ hb, one_mul]

theorem canc' (a : ℝ) {b : ℝ} (hb : b ≠ 0) : b * a / b = a := by
  calc b * a / b = (b * b⁻¹) * a := by ring
    _ = a := by rw [mul_inv_cancel₀ hb, one_mul]

/-- A function that starts at `0` and increases wherever it is not positive is positive. -/
theorem backward (N : ℝ → ℝ) (hc : ContinuousOn N (Icc 0 1)) (h0 : N 0 = 0)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, N x ≤ 0 → ∃ D, HasDerivAt N D x ∧ 0 < D) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 < N x := by
  have nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ N x := by
    intro x hx
    by_contra hneg
    have hneg' : N x < 0 := not_le.1 hneg
    have hcx : ContinuousOn N (Icc 0 x) := hc.mono (Icc_subset_Icc le_rfl hx.2.le)
    have hclosed : IsClosed (Icc 0 x ∩ N ⁻¹' Ici 0) :=
      hcx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcomp : IsCompact (Icc 0 x ∩ N ⁻¹' Ici 0) :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    have hne : (Icc 0 x ∩ N ⁻¹' Ici 0).Nonempty :=
      ⟨0, ⟨le_rfl, hx.1.le⟩, by show (0 : ℝ) ≤ N 0; rw [h0]⟩
    obtain ⟨y, ⟨hyI, hyN⟩, hymax⟩ := hcomp.exists_isGreatest hne
    have hyN' : 0 ≤ N y := hyN
    have hyx : y < x := by
      rcases hyI.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hyN'
        exact absurd hyN' (not_le.2 hneg')
    have hmono : StrictMonoOn N (Icc y x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc y x)
        (hcx.mono (Icc_subset_Icc hyI.1 le_rfl))
      intro z hz
      rw [interior_Icc] at hz
      have hzneg : N z ≤ 0 := by
        by_contra hpos
        have hzT : z ∈ Icc 0 x ∩ N ⁻¹' Ici 0 :=
          ⟨⟨hyI.1.trans hz.1.le, hz.2.le⟩, (not_le.1 hpos).le⟩
        exact absurd (hymax hzT) (not_le.2 hz.1)
      obtain ⟨D, hD, hDpos⟩ := hd z ⟨lt_of_le_of_lt hyI.1 hz.1, hz.2.trans hx.2⟩ hzneg
      rw [hD.deriv]
      exact hDpos
    have hlt := hmono (left_mem_Icc.2 hyx.le) (right_mem_Icc.2 hyx.le) hyx
    linarith
  intro x hx
  rcases (nn x hx).lt_or_eq with h | h
  · exact h
  · obtain ⟨D, hD, hDpos⟩ := hd x hx h.symm.le
    have hmin : IsLocalMin N x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [← h]
      exact nn y hy
    have := hmin.hasDerivAt_eq_zero hD
    linarith

/-- The weak form of `backward`. -/
theorem backward_weak (N : ℝ → ℝ) (hc : ContinuousOn N (Icc 0 1)) (h0 : N 0 = 0)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, N x ≤ 0 → ∃ D, HasDerivAt N D x ∧ 0 ≤ D) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ N x := by
  intro x hx
  by_contra hneg
  have hneg' : N x < 0 := not_le.1 hneg
  obtain ⟨e, he, hex⟩ : ∃ e : ℝ, 0 < e ∧ N x + e * x = 0 := by
    refine ⟨-N x / x, div_pos (by linarith) hx.1, ?_⟩
    rw [div_mul_cancel₀ _ hx.1.ne']
    ring
  have h := backward (fun y => N y + e * y)
    (hc.add (continuous_const.mul continuous_id).continuousOn)
    (by show N 0 + e * 0 = 0; rw [h0]; ring)
    (by
      intro y hy hy0
      have hy0' : N y + e * y ≤ 0 := hy0
      have hey : 0 < e * y := mul_pos he hy.1
      obtain ⟨D, hD, hDpos⟩ := hd y hy (by linarith)
      exact ⟨D + e * 1, hD.add ((hasDerivAt_id y).const_mul e), by linarith⟩) x hx
  have h' : 0 < N x + e * x := h
  linarith

/-- Where the slower rate would catch up, its logarithmic slope is smaller. -/
theorem key {α β c d x V W : ℝ} (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) (hcd : c ≤ d)
    (hV : 0 < V) (hVx : V < x) (hx1 : x < 1) (hW : 0 < W)
    (h : V ^ α / c ^ 2 ≤ W ^ β / d ^ 2) :
    β * (x / W - 1) < α * (x / V - 1) := by
  have hβ : 0 < β := hα.trans hαβ
  have hd : 0 < d := hc.trans_le hcd
  have hx : 0 < x := hV.trans hVx
  have hVa : 0 < V ^ α := Real.rpow_pos_of_pos hV α
  have hWb : 0 < W ^ β := Real.rpow_pos_of_pos hW β
  have h1 : V ^ α ≤ W ^ β := by
    have hsq : c ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hc.le hcd 2
    have hc2 : 0 < c ^ 2 := by positivity
    have hd2 : 0 < d ^ 2 := by positivity
    rw [div_le_div_iff₀ hc2 hd2] at h
    have h' : W ^ β * c ^ 2 ≤ W ^ β * d ^ 2 := mul_le_mul_of_nonneg_left hsq hWb.le
    exact le_of_mul_le_mul_right (h.trans h') hd2
  have h2 : V ^ (α / β) ≤ W := by
    have e1 : V ^ (α / β) = (V ^ α) ^ (1 / β) := by
      rw [← Real.rpow_mul hV.le, mul_one_div]
    have e2 : (W ^ β) ^ (1 / β) = W := by
      rw [← Real.rpow_mul hW.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
    rw [e1]
    calc (V ^ α) ^ (1 / β) ≤ (W ^ β) ^ (1 / β) :=
          Real.rpow_le_rpow hVa.le h1 (by positivity)
      _ = W := e2
  have hP : 0 < V ^ (α / β) := Real.rpow_pos_of_pos hV _
  have hp0 : 0 < α / β := div_pos hα hβ
  have hp1 : α / β < 1 := (div_lt_one hβ).2 hαβ
  have h3 : (V ^ (α / β))⁻¹ ≤ α / β * V⁻¹ + (1 - α / β) := by
    have hg := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.2 hp1.le)
      (inv_nonneg.2 hV.le) (zero_le_one : (0 : ℝ) ≤ 1) (by ring : α / β + (1 - α / β) = 1)
    rw [Real.one_rpow, mul_one, mul_one, Real.inv_rpow hV.le] at hg
    exact hg
  have h4 : W⁻¹ ≤ (V ^ (α / β))⁻¹ := inv_anti₀ hP h2
  have h5 : x * W⁻¹ ≤ x * (α / β * V⁻¹ + (1 - α / β)) :=
    mul_le_mul_of_nonneg_left (h4.trans h3) hx.le
  have h6 : x * W⁻¹ - 1 < α / β * (x * V⁻¹ - 1) := by
    have h7 : 0 < (1 - x) * (1 - α / β) := mul_pos (by linarith) (by linarith)
    nlinarith
  have h8 : β * (x * W⁻¹ - 1) < β * (α / β * (x * V⁻¹ - 1)) := mul_lt_mul_of_pos_left h6 hβ
  have h9 : β * (α / β * (x * V⁻¹ - 1)) = α * (x * V⁻¹ - 1) := by
    rw [← mul_assoc, canc α hβ.ne']
  rw [h9] at h8
  simpa only [div_eq_mul_inv] using h8

/-- The weak form of `key`. -/
theorem key_weak {α β c d x V W : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hc : 0 < c) (hcd : c ≤ d)
    (hV : 0 < V) (hVx : V < x) (hx1 : x < 1) (hW : 0 < W)
    (h : V ^ α / c ^ 2 ≤ W ^ β / d ^ 2) :
    β * (x / W - 1) ≤ α * (x / V - 1) := by
  rcases hαβ.lt_or_eq with hlt | heq
  · exact (key hα hlt hc hcd hV hVx hx1 hW h).le
  · rw [← heq] at h ⊢
    have hd : 0 < d := hc.trans_le hcd
    have hx : 0 < x := hV.trans hVx
    have hWb : 0 < W ^ α := Real.rpow_pos_of_pos hW α
    have h1 : V ^ α ≤ W ^ α := by
      have hsq : c ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hc.le hcd 2
      have hc2 : 0 < c ^ 2 := by positivity
      have hd2 : 0 < d ^ 2 := by positivity
      rw [div_le_div_iff₀ hc2 hd2] at h
      have h' : W ^ α * c ^ 2 ≤ W ^ α * d ^ 2 := mul_le_mul_of_nonneg_left hsq hWb.le
      exact le_of_mul_le_mul_right (h.trans h') hd2
    have h2 : V ≤ W := (Real.rpow_le_rpow_iff hV.le hW.le hα).1 h1
    have h3 : x / W ≤ x / V := div_le_div_of_nonneg_left hx.le hV h2
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le

/-- `key_weak` with two inverse Lewis numbers. -/
theorem key_le {Λ M α β c d x V W : ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M) (hα : 0 < α) (hαβ : α ≤ β)
    (hc : 0 < c) (hcd : c ≤ d) (hV : 0 < V) (hVx : V < x) (hx1 : x < 1) (hW : 0 < W)
    (h : V ^ α / c ^ 2 ≤ W ^ β / d ^ 2) :
    β * (x / W - 1) / M ≤ α * (x / V - 1) / Λ := by
  have hM : 0 < M := hΛ.trans_le hΛM
  have hA : 0 < α * (x / V - 1) := mul_pos hα (by linarith [(one_lt_div hV).2 hVx])
  have h1 : β * (x / W - 1) / M ≤ α * (x / V - 1) / M :=
    div_le_div_of_nonneg_right (key_weak hα hαβ hc hcd hV hVx hx1 hW h) hM.le
  have h2 : α * (x / V - 1) / M ≤ α * (x / V - 1) / Λ :=
    div_le_div_of_nonneg_left hA.le hΛ hΛM
  exact h1.trans h2

/-- The strict form: one of the two parameters increases. -/
theorem key_lt {Λ M α β c d x V W : ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M) (hα : 0 < α) (hαβ : α ≤ β)
    (hs : Λ < M ∨ α < β)
    (hc : 0 < c) (hcd : c ≤ d) (hV : 0 < V) (hVx : V < x) (hx1 : x < 1) (hW : 0 < W)
    (h : V ^ α / c ^ 2 ≤ W ^ β / d ^ 2) :
    β * (x / W - 1) / M < α * (x / V - 1) / Λ := by
  have hM : 0 < M := hΛ.trans_le hΛM
  have hA : 0 < α * (x / V - 1) := mul_pos hα (by linarith [(one_lt_div hV).2 hVx])
  rcases hs with hs | hs
  · have h1 : β * (x / W - 1) / M ≤ α * (x / V - 1) / M :=
      div_le_div_of_nonneg_right (key_weak hα hαβ hc hcd hV hVx hx1 hW h) hM.le
    have h2 : α * (x / V - 1) / M < α * (x / V - 1) / Λ :=
      div_lt_div_of_pos_left hA hΛ hs
    exact h1.trans_lt h2
  · have h1 : β * (x / W - 1) / M < α * (x / V - 1) / M :=
      div_lt_div_of_pos_right (key hα hs hc hcd hV hVx hx1 hW h) hM
    have h2 : α * (x / V - 1) / M ≤ α * (x / V - 1) / Λ :=
      div_le_div_of_nonneg_left hA.le hΛ hΛM
    exact h1.trans_le h2

/-- The front in the variable `x`. -/
structure Phase (Λ θ α c : ℝ) (V Z : ℝ → ℝ) : Prop where
  cV : ContinuousOn V (Icc 0 1)
  cZ : ContinuousOn Z (Icc 0 1)
  V0 : V 0 = 0
  Z0 : Z 0 = 0
  Z1 : Z 1 = 1 - θ
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x
  dV : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt V (c ^ 2 / Λ * ((x - V x) / V x ^ α)) x
  dZ : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Z ((x - Z x) * (c ^ 2 / V x ^ α)) x

/-- The time `σ` in which the front reaches the value `x`. At `x = 1` it is the width. -/
structure Clock (α c R : ℝ) (V σ : ℝ → ℝ) : Prop where
  cs : ContinuousOn σ (Icc 0 1)
  s0 : σ 0 = 0
  s1 : σ 1 = R
  ds : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt σ (V x ^ α / c)⁻¹ x

theorem Phase.V_lt {Λ θ α c : ℝ} {V Z : ℝ → ℝ} (h : Phase Λ θ α c V Z) (hΛ : 0 < Λ) :
    ∀ x ∈ Ioo (0 : ℝ) 1, V x < x := by
  have hb := backward (fun x => x - V x) (continuousOn_id.sub h.cV) (by simp [h.V0]) (by
    intro x hx hN
    refine ⟨_, (hasDerivAt_id x).sub (h.dV x hx), ?_⟩
    have hN' : x - V x ≤ 0 := hN
    have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
    have h1 : (x - V x) / V x ^ α ≤ 0 := div_nonpos_of_nonpos_of_nonneg hN' hp.le
    have h2 : c ^ 2 / Λ * ((x - V x) / V x ^ α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    linarith)
  intro x hx
  have h1 : 0 < x - V x := hb x hx
  linarith

theorem Phase.Z_lt {Λ θ α c : ℝ} {V Z : ℝ → ℝ} (h : Phase Λ θ α c V Z) :
    ∀ x ∈ Ioo (0 : ℝ) 1, Z x < x := by
  have hb := backward (fun x => x - Z x) (continuousOn_id.sub h.cZ) (by simp [h.Z0]) (by
    intro x hx hN
    refine ⟨_, (hasDerivAt_id x).sub (h.dZ x hx), ?_⟩
    have hN' : x - Z x ≤ 0 := hN
    have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
    have h2 : (x - Z x) * (c ^ 2 / V x ^ α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hN' (div_nonneg (sq_nonneg c) hp.le)
    linarith)
  intro x hx
  have h1 : 0 < x - Z x := hb x hx
  linarith

/-- The equation of the rate `V ^ α / c ^ 2`. -/
theorem Phase.dG {Λ θ α c : ℝ} {V Z : ℝ → ℝ} (h : Phase Λ θ α c V Z) (hc : 0 < c)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => V y ^ α / c ^ 2) (α * (x / V x - 1) / Λ) x := by
  have hV := h.pos x hx
  have hp : 0 < V x ^ α := Real.rpow_pos_of_pos hV α
  have h1 := ((h.dV x hx).rpow_const (p := α) (Or.inl hV.ne')).div_const (c ^ 2)
  have e : c ^ 2 / Λ * ((x - V x) / V x ^ α) * α * V x ^ (α - 1) / c ^ 2
      = α * (x / V x - 1) / Λ := by
    rw [Real.rpow_sub_one hV.ne']
    generalize V x ^ α = P at hp ⊢
    have hP : P ≠ 0 := hp.ne'
    have hv : V x ≠ 0 := hV.ne'
    have hc' : c ≠ 0 := hc.ne'
    have e1 : x / V x - 1 = (x - V x) / V x := by rw [sub_div, div_self hv]
    rw [e1]
    calc c ^ 2 / Λ * ((x - V x) / P) * α * (P / V x) / c ^ 2
        = (c ^ 2 / c ^ 2) * (P / P) * (α * ((x - V x) / V x) / Λ) := by ring
      _ = α * ((x - V x) / V x) / Λ := by
        rw [div_self (pow_ne_zero 2 hc'), div_self hP, one_mul, one_mul]
  rw [← e]
  exact h1

/-- Two fronts with the same ignition temperature. -/
theorem compare {Λ M θ α β c d : ℝ} {V Z W Y : ℝ → ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M) (hα : 0 < α)
    (hαβ : α ≤ β) (hs : Λ < M ∨ α < β) (hc : 0 < c) (hcd : c ≤ d)
    (h : Phase Λ θ α c V Z) (k : Phase M θ β d W Y) : False := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hM : 0 < M := hΛ.trans_le hΛM
  have hd : 0 < d := hc.trans_le hcd
  -- the rate with the larger order is smaller
  have hG : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x ^ α / c ^ 2 - W x ^ β / d ^ 2 := by
    apply backward (fun x => V x ^ α / c ^ 2 - W x ^ β / d ^ 2)
    · exact ((h.cV.rpow_const (fun x _ => Or.inr hα.le)).div_const _).sub
        ((k.cV.rpow_const (fun x _ => Or.inr hβ.le)).div_const _)
    · show V 0 ^ α / c ^ 2 - W 0 ^ β / d ^ 2 = 0
      rw [h.V0, k.V0, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
      simp
    · intro x hx hN
      have hN' : V x ^ α / c ^ 2 - W x ^ β / d ^ 2 ≤ 0 := hN
      refine ⟨_, (h.dG hc x hx).sub (k.dG hd x hx), ?_⟩
      have hk := key_lt hΛ hΛM hα hαβ hs hc hcd (h.pos x hx) (h.V_lt hΛ x hx) hx.2
        (k.pos x hx) (by linarith)
      linarith
  have hAB : ∀ x ∈ Ioo (0 : ℝ) 1, c ^ 2 / V x ^ α < d ^ 2 / W x ^ β := by
    intro x hx
    have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
    have hq : 0 < W x ^ β := Real.rpow_pos_of_pos (k.pos x hx) β
    have hc2 : 0 < c ^ 2 := by positivity
    have hd2 : 0 < d ^ 2 := by positivity
    have h1 : W x ^ β / d ^ 2 < V x ^ α / c ^ 2 := by linarith [hG x hx]
    rw [div_lt_div_iff₀ hd2 hc2] at h1
    rw [div_lt_div_iff₀ hp hq]
    linarith
  -- so the temperature deficit with the larger order is larger
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x - Z x := by
    apply backward (fun x => Y x - Z x) (k.cZ.sub h.cZ)
    · show Y 0 - Z 0 = 0
      rw [h.Z0, k.Z0, sub_zero]
    · intro x hx hN
      have hN' : Y x - Z x ≤ 0 := hN
      refine ⟨_, (k.dZ x hx).sub (h.dZ x hx), ?_⟩
      have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
      have hB : 0 < c ^ 2 / V x ^ α := div_pos (pow_pos hc 2) hp
      have hlt := hAB x hx
      have hz := h.Z_lt x hx
      have h1 : (x - Z x) * (c ^ 2 / V x ^ α) < (x - Z x) * (d ^ 2 / W x ^ β) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have h2 : (x - Z x) * (d ^ 2 / W x ^ β) ≤ (x - Y x) * (d ^ 2 / W x ^ β) :=
        mul_le_mul_of_nonneg_right (by linarith) (hB.trans hlt).le
      linarith
  -- this persists up to the ignition point
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hWmono : MonotoneOn W (Icc (1 / 2) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (k.cV.mono hsub)
    · intro x hx
      rw [interior_Icc] at hx
      exact (k.dV x ⟨hhalf.1.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hhalf.1.trans hx.1, hx.2⟩
      rw [(k.dV x hx').deriv]
      have hq : 0 < W x ^ β := Real.rpow_pos_of_pos (k.pos x hx') β
      have h1 : 0 ≤ x - W x := by linarith [k.V_lt hM x hx']
      exact mul_nonneg (by positivity) (div_nonneg h1 hq.le)
  have hw : 0 < W (1 / 2) := k.pos _ hhalf
  have hw' : 0 < W (1 / 2) ^ β := Real.rpow_pos_of_pos hw β
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = d ^ 2 / W (1 / 2) ^ β := ⟨_, rfl⟩
  have hE : MonotoneOn (fun x => (Y x - Z x) * Real.exp (K * x)) (Icc (1 / 2) 1) := by
    have hder : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt (fun x => (Y x - Z x) * Real.exp (K * x))
        (((x - Y x) * (d ^ 2 / W x ^ β) - (x - Z x) * (c ^ 2 / V x ^ α)) * Real.exp (K * x)
          + (Y x - Z x) * (Real.exp (K * x) * (K * 1))) x := by
      intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hhalf.1.trans hx.1, hx.2⟩
      exact ((k.dZ x hx').sub (h.dZ x hx')).mul (((hasDerivAt_id x).const_mul K).exp)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((k.cZ.sub h.cZ).mono hsub).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hder x hx).deriv]
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hhalf.1.trans hx.1, hx.2⟩
      have hle : W (1 / 2) ≤ W x :=
        hWmono (left_mem_Icc.2 (by norm_num)) ⟨hx.1.le, hx.2.le⟩ hx.1.le
      have hle' : W (1 / 2) ^ β ≤ W x ^ β := Real.rpow_le_rpow hw.le hle hβ.le
      have hAK : d ^ 2 / W x ^ β ≤ K := by
        rw [hK]
        exact div_le_div_of_nonneg_left (by positivity) hw' hle'
      have hlt := hAB x hx'
      have hz := h.Z_lt x hx'
      have hy := hD x hx'
      have h1 : 0 ≤ (x - Z x) * (d ^ 2 / W x ^ β - c ^ 2 / V x ^ α) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (Y x - Z x) * (d ^ 2 / W x ^ β) ≤ (Y x - Z x) * K :=
        mul_le_mul_of_nonneg_left hAK hy.le
      have h3 : 0 ≤ (x - Y x) * (d ^ 2 / W x ^ β) - (x - Z x) * (c ^ 2 / V x ^ α)
          + (Y x - Z x) * K := by nlinarith
      have h4 := mul_nonneg h3 (Real.exp_pos (K * x)).le
      refine le_of_le_of_eq h4 ?_
      ring
  have h1 := hE (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h2 : (Y (1 / 2) - Z (1 / 2)) * Real.exp (K * (1 / 2))
      ≤ (Y 1 - Z 1) * Real.exp (K * 1) := h1
  rw [k.Z1, h.Z1, sub_self, zero_mul] at h2
  have h3 := mul_pos (hD _ hhalf) (Real.exp_pos (K * (1 / 2)))
  linarith

/-- Two fronts with different ignition temperatures. -/
theorem compare_weak {Λ M θ η α β c d : ℝ} {V Z W Y : ℝ → ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M)
    (hθ : θ < η) (hα : 0 < α) (hαβ : α ≤ β) (hc : 0 < c) (hcd : c ≤ d)
    (h : Phase Λ θ α c V Z) (k : Phase M η β d W Y) : False := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hd : 0 < d := hc.trans_le hcd
  have hG : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ V x ^ α / c ^ 2 - W x ^ β / d ^ 2 := by
    apply backward_weak (fun x => V x ^ α / c ^ 2 - W x ^ β / d ^ 2)
    · exact ((h.cV.rpow_const (fun x _ => Or.inr hα.le)).div_const _).sub
        ((k.cV.rpow_const (fun x _ => Or.inr hβ.le)).div_const _)
    · show V 0 ^ α / c ^ 2 - W 0 ^ β / d ^ 2 = 0
      rw [h.V0, k.V0, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
      simp
    · intro x hx hN
      have hN' : V x ^ α / c ^ 2 - W x ^ β / d ^ 2 ≤ 0 := hN
      refine ⟨_, (h.dG hc x hx).sub (k.dG hd x hx), ?_⟩
      have hk := key_le hΛ hΛM hα hαβ hc hcd (h.pos x hx) (h.V_lt hΛ x hx) hx.2
        (k.pos x hx) (by linarith)
      linarith
  have hAB : ∀ x ∈ Ioo (0 : ℝ) 1, c ^ 2 / V x ^ α ≤ d ^ 2 / W x ^ β := by
    intro x hx
    have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
    have hq : 0 < W x ^ β := Real.rpow_pos_of_pos (k.pos x hx) β
    have hc2 : 0 < c ^ 2 := by positivity
    have hd2 : 0 < d ^ 2 := by positivity
    have h1 : W x ^ β / d ^ 2 ≤ V x ^ α / c ^ 2 := by linarith [hG x hx]
    rw [div_le_div_iff₀ hd2 hc2] at h1
    rw [div_le_div_iff₀ hp hq]
    linarith
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ Y x - Z x := by
    apply backward_weak (fun x => Y x - Z x) (k.cZ.sub h.cZ)
    · show Y 0 - Z 0 = 0
      rw [h.Z0, k.Z0, sub_zero]
    · intro x hx hN
      have hN' : Y x - Z x ≤ 0 := hN
      refine ⟨_, (k.dZ x hx).sub (h.dZ x hx), ?_⟩
      have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
      have hB : 0 < c ^ 2 / V x ^ α := div_pos (pow_pos hc 2) hp
      have hle := hAB x hx
      have hz := h.Z_lt x hx
      have h1 : (x - Z x) * (c ^ 2 / V x ^ α) ≤ (x - Z x) * (d ^ 2 / W x ^ β) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      have h2 : (x - Z x) * (d ^ 2 / W x ^ β) ≤ (x - Y x) * (d ^ 2 / W x ^ β) :=
        mul_le_mul_of_nonneg_right (by linarith) (hB.trans_le hle).le
      linarith
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (by norm_num)
  have h1 : Z 1 ≤ Y 1 := by
    apply le_on_closure (s := Ioo (0 : ℝ) 1) (f := Z) (g := Y)
    · intro x hx
      linarith [hD x hx]
    · rw [hcl]
      exact h.cZ
    · rw [hcl]
      exact k.cZ
    · rw [hcl]
      exact ⟨by norm_num, le_rfl⟩
  rw [h.Z1, k.Z1] at h1
  linarith

/-- The far field fixes a linear relation at the ignition point. -/
theorem far {Λ c a l : ℝ} {g g₁ : ℝ → ℝ} (hΛ : 0 < Λ) (hg : ∀ s, HasDerivAt g (g₁ s) s)
    (hg₁ : Continuous g₁) (h : ∀ s, s < a → HasDerivAt g₁ (c * g₁ s / Λ) s)
    (hl : Tendsto g atBot (𝓝 l)) : Λ * g₁ a = c * (g a - l) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hconst : ∀ s, s ≤ a → Λ * g₁ s - c * g s = Λ * g₁ a - c * g a := by
    intro s hs
    rcases hs.lt_or_eq with hs | hs
    · obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope (fun t => Λ * g₁ t - c * g t)
        (fun _ => 0) hs ((continuous_const.mul hg₁).sub (continuous_const.mul hgc)).continuousOn
        (by
          intro t ht
          have h1 := ((h t ht.2).const_mul Λ).sub ((hg t).const_mul c)
          have e : Λ * (c * g₁ t / Λ) - c * g₁ t = 0 := by
            rw [canc _ hΛ.ne', sub_self]
          rw [e] at h1
          exact h1)
      have h2 : a - s ≠ 0 := (sub_pos.2 hs).ne'
      have h3 : (Λ * g₁ a - c * g a) - (Λ * g₁ s - c * g s) = 0 := by
        have h4 : ((Λ * g₁ a - c * g a) - (Λ * g₁ s - c * g s)) / (a - s) = 0 := hξ.symm
        rcases div_eq_zero_iff.1 h4 with h5 | h5
        · exact h5
        · exact absurd h5 h2
      linarith
    · rw [hs]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Λ * g₁ a - c * g a + c * l) / Λ := ⟨_, rfl⟩
  have hlim : Tendsto g₁ atBot (𝓝 m) := by
    have h1 : Tendsto (fun s => (Λ * g₁ a - c * g a + c * g s) / Λ) atBot (𝓝 m) := by
      rw [hm]
      exact ((tendsto_const_nhds).add (hl.const_mul c)).div_const Λ
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot a] with s hs
    show (Λ * g₁ a - c * g a + c * g s) / Λ = g₁ s
    rw [← hconst s hs, div_eq_iff hΛ.ne']
    ring
  have hm0 : m = 0 := by
    by_contra hne
    have hpos : 0 < |m| := abs_pos.2 hne
    have e1 : ∀ᶠ s in atBot, |g₁ s - m| < |m| / 2 := by
      have := Metric.tendsto_nhds.1 hlim (|m| / 2) (by positivity)
      simpa only [Real.dist_eq] using this
    have e2 : ∀ᶠ s in atBot, |g s - l| < |m| / 8 := by
      have := Metric.tendsto_nhds.1 hl (|m| / 8) (by positivity)
      simpa only [Real.dist_eq] using this
    obtain ⟨A, hA⟩ := eventually_atBot.1 (e1.and e2)
    obtain ⟨ξ, hξI, hξ⟩ := exists_hasDerivAt_eq_slope g g₁ (by linarith : A - 1 < A)
      hgc.continuousOn (fun t _ => hg t)
    have e3 : A - (A - 1) = 1 := by ring
    rw [e3, div_one] at hξ
    have b1 := abs_lt.1 (hA ξ hξI.2.le).1
    have b2 := abs_lt.1 (hA A le_rfl).2
    have b3 := abs_lt.1 (hA (A - 1) (by linarith)).2
    rcases abs_cases m with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at b1 b2 b3 hpos <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  rw [hm0] at hm
  have h6 : Λ * g₁ a - c * g a + c * l = 0 := by
    rcases div_eq_zero_iff.1 hm.symm with h7 | h7
    · exact h7
    · exact absurd h7 hΛ.ne'
  linarith

/-- The inverse of an increasing function on an interval. -/
theorem exists_inv {R : ℝ} (hR : 0 < R) {f f' : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (h1 : f R = 1) (hd : ∀ t ∈ Ioo 0 R, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo 0 R, 0 < f' t) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ σ 0 = 0 ∧ σ 1 = R ∧ (∀ x ∈ Icc (0 : ℝ) 1, σ x ∈ Icc 0 R ∧ f (σ x) = x) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, σ x ∈ Ioo 0 R ∧ HasDerivAt σ (f' (σ x))⁻¹ x := by
  have hm : StrictMonoOn f (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 R) hf.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun t => max 0 (min t R) := ⟨_, rfl⟩
  have hpc : Continuous p := by
    rw [hp]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hpI : ∀ t, p t ∈ Icc 0 R := by
    intro t
    rw [hp]
    exact ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩
  have hpid : ∀ t ∈ Icc 0 R, p t = t := by
    intro t ht
    rw [hp]
    show max 0 (min t R) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hpm : ∀ s t, s ≤ t → p s ≤ p t := by
    intro s t hst
    rw [hp]
    exact max_le_max le_rfl (min_le_min hst le_rfl)
  have hpm' : ∀ s t, s ≤ t → s - p s ≤ t - p t := by
    intro s t hst
    rw [hp]
    show s - max 0 (min s R) ≤ t - max 0 (min t R)
    simp only [max_def, min_def]
    split_ifs <;> linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => f (p t) + (t - p t) := ⟨_, rfl⟩
  have hFt : ∀ t, F t = f (p t) + (t - p t) := fun t => by rw [hF]
  have hFc : Continuous F := by
    rw [hF]
    exact (hf.comp hpc).add (continuous_id.sub hpc)
  have hFm : StrictMono F := by
    intro s t hst
    rw [hFt, hFt]
    have a1 := hpm' s t hst.le
    rcases (hpm s t hst.le).lt_or_eq with a2 | a2
    · have a3 := hm (hpI s) (hpI t) a2
      linarith
    · rw [a2]
      rw [a2] at a1
      linarith
  have hFid : ∀ t ∈ Icc 0 R, F t = f t := by
    intro t ht
    rw [hFt, hpid t ht]
    ring
  have hfI : ∀ t, 0 ≤ f (p t) ∧ f (p t) ≤ 1 := by
    intro t
    constructor
    · rw [← h0]
      exact hm.monotoneOn (left_mem_Icc.2 hR.le) (hpI t) (hpI t).1
    · rw [← h1]
      exact hm.monotoneOn (hpI t) (right_mem_Icc.2 hR.le) (hpI t).2
  have htop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono (f := fun t => t + -R) ?_
      (tendsto_atTop_add_const_right _ (-R) tendsto_id)
    intro t
    show t + -R ≤ F t
    rw [hFt]
    linarith [(hfI t).1, (hpI t).2]
  have hle : ∀ t : ℝ, F t ≤ t + (1 : ℝ) := by
    intro t
    rw [hFt]
    linarith [(hfI t).2, (hpI t).1]
  have hlin : Tendsto (fun t : ℝ => t + (1 : ℝ)) atBot atBot :=
    tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id
  have hbot : Tendsto F atBot atBot := tendsto_atBot_mono hle hlin
  have hFs : Function.Surjective F := hFc.surjective htop hbot
  obtain ⟨σ, hσc, hσ⟩ : ∃ σ : ℝ → ℝ, Continuous σ ∧ ∀ x, F (σ x) = x := by
    refine ⟨(StrictMono.orderIsoOfSurjective F hFm hFs).symm, OrderIso.continuous _, ?_⟩
    intro x
    exact (StrictMono.orderIsoOfSurjective F hFm hFs).apply_symm_apply x
  have hF0 : F 0 = 0 := by rw [hFid 0 (left_mem_Icc.2 hR.le), h0]
  have hF1 : F R = 1 := by rw [hFid R (right_mem_Icc.2 hR.le), h1]
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, σ x ∈ Icc 0 R := by
    intro x hx
    constructor
    · apply hFm.le_iff_le.1
      rw [hF0, hσ]
      exact hx.1
    · apply hFm.le_iff_le.1
      rw [hF1, hσ]
      exact hx.2
  refine ⟨σ, hσc, hFm.injective (by rw [hσ, hF0]), hFm.injective (by rw [hσ, hF1]), ?_, ?_⟩
  · intro x hx
    exact ⟨hI x hx, by rw [← hFid _ (hI x hx), hσ]⟩
  · intro x hx
    have hx' : σ x ∈ Ioo 0 R := by
      constructor
      · apply hFm.lt_iff_lt.1
        rw [hF0, hσ]
        exact hx.1
      · apply hFm.lt_iff_lt.1
        rw [hF1, hσ]
        exact hx.2
    refine ⟨hx', ?_⟩
    have hdF : HasDerivAt F (f' (σ x)) (σ x) := by
      apply (hd _ hx').congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with t ht
      exact hFid t ⟨ht.1.le, ht.2.le⟩
    exact HasDerivAt.of_local_left_inverse hσc.continuousAt hdF (hpos _ hx').ne'
      (Eventually.of_forall hσ)

theorem deriv_zero {g g₁ : ℝ → ℝ} {k : ℝ} (hg : ∀ s, HasDerivAt g (g₁ s) s)
    (hg₁ : Continuous g₁) (h : ∀ s, 0 ≤ s → g s = k) : g₁ 0 = 0 := by
  have h1 : ∀ s ∈ Ioi (0 : ℝ), g₁ s = 0 := by
    intro s hs
    have h2 : HasDerivAt g 0 s := by
      apply (hasDerivAt_const s k).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact h t (le_of_lt ht)
    exact (hg s).unique h2
  have h3 : Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) := (hg₁.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto g₁ (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h1 s hs).symm
  exact tendsto_nhds_unique h3 h4

theorem comp_neg {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' (-t)) :
    HasDerivAt (fun t => g (-t)) (-g') t := by
  have h1 := HasDerivAt.comp t h (hasDerivAt_neg t)
  have e : g' * -1 = -g' := by ring
  rw [e] at h1
  exact h1

theorem phase_of_front {Λ θ α c R : ℝ} (hΛ : 0 < Λ)
    (h : OMA.S_arxiv_2305_03654_c2.IsFront θ Λ α c R) :
    ∃ V Z σ : ℝ → ℝ, Phase Λ θ α c V Z ∧ Clock α c R V σ := by
  obtain ⟨hc, hR, u, v, u₁, v₁, hu, hv, hcu, hcv, hL, hM, hpos, hE, hθ, -, hv1⟩ := h
  have hc' : c ≠ 0 := hc.ne'
  have hΛ' : Λ ≠ 0 := hΛ.ne'
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have hfar := far hΛ hv hcv (fun s hs => (hL s hs).2) hv1
  have hv₁0 : v₁ 0 = 0 := deriv_zero hv hcv (fun s hs => (hE s hs).2)
  have hu₁0 : u₁ 0 = 0 := deriv_zero hu hcu (fun s hs => (hE s hs).1)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => v (-t) - Λ / c * v₁ (-t) := ⟨_, rfl⟩
  have hft : ∀ t, f t = v (-t) - Λ / c * v₁ (-t) := fun t => by rw [hf]
  have hfc : Continuous f := by
    rw [hf]
    exact (hvc.comp continuous_neg).sub (continuous_const.mul (hcv.comp continuous_neg))
  have hf0 : f 0 = 0 := by
    rw [hft, neg_zero, hv₁0, (hE 0 le_rfl).2]
    ring
  have hfR : f R = 1 := by
    rw [hft]
    have e : Λ / c * v₁ (-R) = v (-R) - 1 := by
      rw [div_mul_eq_mul_div, hfar, canc' _ hc']
    rw [e]
    ring
  have hin : ∀ t ∈ Ioo 0 R, -R < -t ∧ -t < 0 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfd : ∀ t ∈ Ioo 0 R, HasDerivAt f (v (-t) ^ α / c) t := by
    intro t ht
    have h1 := (hM (-t) (hin t ht).1 (hin t ht).2).2
    have h2 := (comp_neg (hv (-t))).sub ((comp_neg h1).const_mul (Λ / c))
    have e : -v₁ (-t) - Λ / c * -((c * v₁ (-t) + v (-t) ^ α) / Λ) = v (-t) ^ α / c := by
      generalize v (-t) ^ α = P
      calc -v₁ (-t) - Λ / c * -((c * v₁ (-t) + P) / Λ)
          = -v₁ (-t) + (Λ * Λ⁻¹) * ((c * c⁻¹) * v₁ (-t) + P / c) := by ring
        _ = P / c := by
          rw [mul_inv_cancel₀ hΛ', mul_inv_cancel₀ hc']
          ring
    rw [e] at h2
    rw [hf]
    exact h2
  have hvpos : ∀ t ∈ Ioo 0 R, 0 < v (-t) := fun t ht =>
    hpos (-t) (hin t ht).2
  have hfpos : ∀ t ∈ Ioo 0 R, 0 < v (-t) ^ α / c := fun t ht =>
    div_pos (Real.rpow_pos_of_pos (hvpos t ht) α) hc
  -- the energy balance
  have hbal : ∀ t ∈ Ioo 0 R, u (-t) - u₁ (-t) / c + f t = 1 := by
    intro t ht
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope
      (fun t => u (-t) - u₁ (-t) / c + f t) (fun _ => 0) ht.1
      (((huc.comp continuous_neg).sub
        ((hcu.comp continuous_neg).div_const c)).add hfc).continuousOn
      (by
        intro s hs
        have hs' : s ∈ Ioo 0 R := ⟨hs.1, hs.2.trans ht.2⟩
        have h1 := (hM (-s) (hin s hs').1 (hin s hs').2).1
        have h2 := ((comp_neg (hu (-s))).sub ((comp_neg h1).div_const c)).add (hfd s hs')
        have e : -u₁ (-s) - -(c * u₁ (-s) - v (-s) ^ α) / c + v (-s) ^ α / c = 0 := by
          generalize v (-s) ^ α = P
          calc -u₁ (-s) - -(c * u₁ (-s) - P) / c + P / c
              = (c * c⁻¹ - 1) * u₁ (-s) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hc', sub_self, zero_mul]
        rw [e] at h2
        exact h2)
    have h3 : t - 0 ≠ 0 := by
      rw [sub_zero]
      exact ht.1.ne'
    have h4 : ((u (-t) - u₁ (-t) / c + f t) - (u (-0) - u₁ (-0) / c + f 0)) / (t - 0) = 0 :=
      hξ.symm
    rcases div_eq_zero_iff.1 h4 with h5 | h5
    · have h6 : (u (-t) - u₁ (-t) / c + f t) - (u (-0) - u₁ (-0) / c + f 0) = 0 := h5
      rw [neg_zero, hu₁0, hf0, (hE 0 le_rfl).1, zero_div] at h6
      linarith
    · exact absurd h5 h3
  obtain ⟨σ, hσc, hσ0, hσ1, hσI, hσd⟩ := exists_inv hR hfc hf0 hfR hfd hfpos
  refine ⟨fun x => v (-σ x), fun x => 1 - u (-σ x), σ, ?_,
    ⟨hσc.continuousOn, hσ0, hσ1, fun x hx => (hσd x hx).2⟩⟩
  refine
    { cV := (hvc.comp hσc.neg).continuousOn
      cZ := (continuous_const.sub (huc.comp hσc.neg)).continuousOn
      V0 := ?_
      Z0 := ?_
      Z1 := ?_
      pos := fun x hx => hvpos _ (hσd x hx).1
      dV := ?_
      dZ := ?_ }
  · show v (-σ 0) = 0
    rw [hσ0, neg_zero]
    exact (hE 0 le_rfl).2
  · show 1 - u (-σ 0) = 0
    rw [hσ0, neg_zero, (hE 0 le_rfl).1, sub_self]
  · show 1 - u (-σ 1) = 1 - θ
    rw [hσ1, hθ]
  · intro x hx
    show HasDerivAt (fun x => v (-σ x))
      (c ^ 2 / Λ * ((x - v (-σ x)) / v (-σ x) ^ α)) x
    have hs := hσd x hx
    have hp : 0 < v (-σ x) ^ α := Real.rpow_pos_of_pos (hvpos _ hs.1) α
    have hx1 := (hσI x ⟨hx.1.le, hx.2.le⟩).2
    rw [hft] at hx1
    have h0 : HasDerivAt (fun t => v (-t)) (-v₁ (-σ x)) (σ x) := comp_neg (hv (-σ x))
    have h1 := HasDerivAt.comp x h0 hs.2
    have hv₁ : v₁ (-σ x) = c / Λ * (v (-σ x) - x) := by
      have e : v (-σ x) - x = Λ / c * v₁ (-σ x) := by linarith
      rw [e]
      calc v₁ (-σ x) = 1 * 1 * v₁ (-σ x) := by ring
        _ = (c * c⁻¹) * (Λ * Λ⁻¹) * v₁ (-σ x) := by
          rw [mul_inv_cancel₀ hc', mul_inv_cancel₀ hΛ']
        _ = c / Λ * (Λ / c * v₁ (-σ x)) := by ring
    have e : -v₁ (-σ x) * (v (-σ x) ^ α / c)⁻¹
        = c ^ 2 / Λ * ((x - v (-σ x)) / v (-σ x) ^ α) := by
      rw [hv₁, inv_div]
      ring
    rw [e] at h1
    exact h1
  · intro x hx
    show HasDerivAt (fun x => 1 - u (-σ x))
      ((x - (1 - u (-σ x))) * (c ^ 2 / v (-σ x) ^ α)) x
    have hs := hσd x hx
    have hx1 := (hσI x ⟨hx.1.le, hx.2.le⟩).2
    have hb := hbal _ hs.1
    rw [hx1] at hb
    have h0 : HasDerivAt (fun t => u (-t)) (-u₁ (-σ x)) (σ x) := comp_neg (hu (-σ x))
    have h1 := (HasDerivAt.comp x h0 hs.2).const_sub 1
    have hu₁ : u₁ (-σ x) = c * (x - (1 - u (-σ x))) := by
      have e : x - (1 - u (-σ x)) = u₁ (-σ x) / c := by linarith
      rw [e, canc _ hc']
    have e : -(-u₁ (-σ x) * (v (-σ x) ^ α / c)⁻¹)
        = (x - (1 - u (-σ x))) * (c ^ 2 / v (-σ x) ^ α) := by
      rw [hu₁, inv_div]
      ring
    rw [e] at h1
    exact h1

/-! ### The width -/

/-- A function with a negative derivative is larger somewhere on the left. -/
theorem left_larger {g : ℝ → ℝ} {D a : ℝ} (ha : 0 < a) (hg : HasDerivAt g D a) (hD : D < 0) :
    ∃ z, 0 < z ∧ z < a ∧ g a < g z := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hg
  have h2 : ∀ᶠ z in 𝓝[≠] a, slope g a z ∈ Iio (0 : ℝ) := h1.eventually (Iio_mem_nhds hD)
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨z, hz1, hz2⟩ : ∃ z, max 0 (a - e) < z ∧ z < a :=
    exists_between (max_lt ha (by linarith))
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz1
  have hz3 : a - e < z := lt_of_le_of_lt (le_max_right _ _) hz1
  refine ⟨z, hz0, hz2, ?_⟩
  have h4 : dist z a < e := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hne : z ∈ ({a}ᶜ : Set ℝ) := by
    intro h
    have h' : z = a := h
    linarith
  have h5 : slope g a z < 0 := h3 h4 hne
  rw [slope_def_field] at h5
  by_contra hcon
  have h6 : g z - g a ≤ 0 := by linarith [not_lt.1 hcon]
  have h7 : 0 ≤ (g z - g a) / (z - a) := div_nonneg_of_nonpos h6 (by linarith)
  linarith

/-- No local maximum where the second derivative is positive. -/
theorem no_max {N N₁ : ℝ → ℝ} {D a : ℝ} (hN : ∀ᶠ x in 𝓝 a, HasDerivAt N (N₁ x) x)
    (h1 : HasDerivAt N₁ D a) (hD : 0 < D) (h0 : N₁ a = 0) (hm : IsLocalMax N a) : False := by
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : ∀ᶠ z in 𝓝[≠] a, slope N₁ a z ∈ Ioi (0 : ℝ) := h2.eventually (Ioi_mem_nhds hD)
  rw [eventually_nhdsWithin_iff] at h3
  have hm' : ∀ᶠ x in 𝓝 a, N x ≤ N a := hm
  obtain ⟨e, he, h4⟩ := Metric.eventually_nhds_iff.1 ((hN.and hm').and h3)
  have hd : ∀ y, a ≤ y → y ≤ a + e / 2 → dist y a < e := by
    intro y hy1 hy2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlt : a < a + e / 2 := by linarith
  obtain ⟨ξ, hξI, hξ⟩ := exists_hasDerivAt_eq_slope N N₁ hlt
    (fun y hy => (h4 (hd y hy.1 hy.2)).1.1.continuousAt.continuousWithinAt)
    (fun y hy => (h4 (hd y hy.1.le hy.2.le)).1.1)
  have hne : ξ ∈ ({a}ᶜ : Set ℝ) := by
    intro h
    have h' : ξ = a := h
    linarith [hξI.1]
  have h5 : 0 < slope N₁ a ξ := (h4 (hd ξ hξI.1.le hξI.2.le)).2 hne
  rw [slope_def_field, h0, sub_zero] at h5
  have h6 : 0 < ξ - a := by linarith [hξI.1]
  have h7 : 0 < N₁ ξ := by
    have h8 := mul_pos h5 h6
    rwa [div_mul_cancel₀ _ h6.ne'] at h8
  have h9 : N (a + e / 2) ≤ N a := (h4 (hd _ hlt.le le_rfl)).1.2
  have h10 : (N (a + e / 2) - N a) / (a + e / 2 - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- `V x / x` does not decrease. -/
theorem Phase.elastic {Λ θ α c : ℝ} {V Z : ℝ → ℝ} (h : Phase Λ θ α c V Z) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    V a ≤ a * (c ^ 2 / Λ * ((a - V a) / V a ^ α)) := by
  by_contra hcon
  have hcon' := not_le.1 hcon
  have hVa := h.pos a ha
  have hVl := h.V_lt hΛ a ha
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = c ^ 2 / Λ * ((a - V a) / V a ^ α) := ⟨_, rfl⟩
  rw [← hS] at hcon'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = V a / a := ⟨_, rfl⟩
  have hra : r * a = V a := by rw [hr, div_mul_cancel₀ _ ha.1.ne']
  have hr0 : 0 < r := by rw [hr]; exact div_pos hVa ha.1
  have hr1 : r < 1 := by rw [hr]; exact (div_lt_one ha.1).2 hVl
  have hSr : S < r := by
    rw [hr, lt_div_iff₀ ha.1]
    linarith
  have hk0 : 0 ≤ c ^ 2 / Λ := by positivity
  -- below the line of slope `r` on the left of `a`
  have hb := backward (fun y => r * (a * y) - V (a * y))
    ((continuous_const.mul (continuous_const.mul continuous_id)).continuousOn.sub
      (h.cV.comp (continuous_const.mul continuous_id).continuousOn (by
        intro y hy
        have hy1 : a * y ≤ a * 1 := mul_le_mul_of_nonneg_left hy.2 ha.1.le
        exact ⟨mul_nonneg ha.1.le hy.1, by linarith [ha.2]⟩)))
    (by simp [h.V0])
    (by
      intro y hy hN
      have hN' : r * (a * y) - V (a * y) ≤ 0 := hN
      obtain ⟨z, hz⟩ : ∃ z : ℝ, z = a * y := ⟨_, rfl⟩
      have hz0 : 0 < a * y := mul_pos ha.1 hy.1
      have hza : a * y < a := by
        have h1 := mul_lt_mul_of_pos_left hy.2 ha.1
        linarith
      have hzI : a * y ∈ Ioo (0 : ℝ) 1 := ⟨hz0, hza.trans ha.2⟩
      have hm : HasDerivAt (fun y : ℝ => a * y) a y := by
        have h1 := (hasDerivAt_id y).const_mul a
        rw [mul_one] at h1
        exact h1
      have hV := HasDerivAt.comp y (h.dV (a * y) hzI) hm
      refine ⟨_, (hm.const_mul r).sub hV, ?_⟩
      rw [← hz] at hN' hz0 hza hzI ⊢
      have hw0 : 0 < r * z := mul_pos hr0 hz0
      have hw : 0 < (r * z) ^ α := Real.rpow_pos_of_pos hw0 α
      have hrl : (r * z) ^ α ≤ V z ^ α := Real.rpow_le_rpow hw0.le (by linarith) hα.le
      have hVz := h.V_lt hΛ z hzI
      have h1 : (z - V z) / V z ^ α ≤ (z - r * z) / (r * z) ^ α := by
        calc (z - V z) / V z ^ α ≤ (z - V z) / (r * z) ^ α :=
              div_le_div_of_nonneg_left (by linarith) hw hrl
          _ ≤ (z - r * z) / (r * z) ^ α := div_le_div_of_nonneg_right (by linarith) hw.le
      have h2 : ∀ t : ℝ, 0 < t → (t - r * t) / (r * t) ^ α
          = (1 - r) / r * (r * t) ^ (1 - α) := by
        intro t ht
        rw [Real.rpow_sub (mul_pos hr0 ht), Real.rpow_one]
        have e : t - r * t = (1 - r) / r * (r * t) := by
          calc t - r * t = (1 - r) * t := by ring
            _ = (1 - r) / r * r * t := by rw [div_mul_cancel₀ _ hr0.ne']
            _ = (1 - r) / r * (r * t) := by ring
        rw [e, mul_div_assoc]
      have h3 : (z - r * z) / (r * z) ^ α ≤ (a - r * a) / (r * a) ^ α := by
        rw [h2 z hz0, h2 a ha.1]
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) hr0.le)
        exact Real.rpow_le_rpow hw0.le (mul_le_mul_of_nonneg_left hza.le hr0.le) (by linarith)
      rw [hra] at h3
      have h4 : c ^ 2 / Λ * ((z - V z) / V z ^ α) ≤ S := by
        rw [hS]
        exact mul_le_mul_of_nonneg_left (h1.trans h3) hk0
      have h5 : c ^ 2 / Λ * ((z - V z) / V z ^ α) * a < r * a :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 hSr) ha.1
      linarith)
  have hda : HasDerivAt (fun y => V y - r * y) (S - r * 1) a := by
    rw [hS]
    exact (h.dV a ha).sub ((hasDerivAt_id a).const_mul r)
  obtain ⟨z, hz0, hza, hz⟩ := left_larger ha.1 hda (by linarith)
  have hz' : V a - r * a < V z - r * z := hz
  have hb' : 0 < r * (a * (z / a)) - V (a * (z / a)) :=
    hb (z / a) ⟨div_pos hz0 ha.1, (div_lt_one ha.1).2 hza⟩
  rw [canc z ha.1.ne'] at hb'
  linarith

/-- The second-order equation of the rate. -/
theorem Phase.dA {Λ θ α c : ℝ} {V Z : ℝ → ℝ} (h : Phase Λ θ α c V Z) (hΛ : 0 < Λ) (hα : 0 < α)
    (hc : 0 < c) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => α * (y / V y - 1) / Λ)
      ((α / Λ + α * (x / V x - 1) / Λ) *
        (1 - x * (α * (x / V x - 1) / Λ) / (α * (V x ^ α / c ^ 2))) / x) x := by
  have hV := h.pos x hx
  have hp : 0 < V x ^ α := Real.rpow_pos_of_pos hV α
  have hd : HasDerivAt (fun y => y / V y)
      ((1 * V x - x * (c ^ 2 / Λ * ((x - V x) / V x ^ α))) / V x ^ 2) x :=
    (hasDerivAt_id x).div (h.dV x hx) hV.ne'
  have h1 := ((hd.sub_const 1).const_mul α).div_const Λ
  have e : α * ((1 * V x - x * (c ^ 2 / Λ * ((x - V x) / V x ^ α))) / V x ^ 2) / Λ
      = (α / Λ + α * (x / V x - 1) / Λ) *
        (1 - x * (α * (x / V x - 1) / Λ) / (α * (V x ^ α / c ^ 2))) / x := by
    generalize V x ^ α = P at hp ⊢
    generalize V x = w at hV ⊢
    have hP : P ≠ 0 := hp.ne'
    have hw : w ≠ 0 := hV.ne'
    have hc' : c ≠ 0 := hc.ne'
    have hx' : x ≠ 0 := hx.1.ne'
    have hα' : α ≠ 0 := hα.ne'
    have hΛ' : Λ ≠ 0 := hΛ.ne'
    have e1 : x / w - 1 = (x - w) / w := by rw [sub_div, div_self hw]
    have e2 : α / Λ + α * ((x - w) / w) / Λ = α * x / (Λ * w) := by
      field_simp
      ring
    have e3 : x * (α * ((x - w) / w) / Λ) / (α * (P / c ^ 2))
        = x * (x - w) * c ^ 2 / (w * Λ * P) := by
      field_simp
    rw [e1, e2, e3]
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [← e]
  exact h1

/-- The right side of that equation increases in the parameters and in the rate. -/
theorem alg {x q α β Λ M P Q : ℝ} (hx : 0 < x) (hq : 0 < q) (hα : 0 < α) (hαβ : α ≤ β)
    (hΛ : 0 < Λ) (hΛM : Λ ≤ M) (hP : 0 < P) (hPQ : P < Q) (he : α ≤ x * q / P) :
    (α / Λ + q) * (1 - x * q / (α * P)) < (β / M + q) * (1 - x * q / (β * Q)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hM : 0 < M := hΛ.trans_le hΛM
  have hxq : 0 < x * q := mul_pos hx hq
  have hQ : 0 < Q := hP.trans hPQ
  have hab : x * q / Q < x * q / P := div_lt_div_of_pos_left hxq hP hPQ
  have hb0 : 0 < x * q / Q := div_pos hxq hQ
  have e1 : x * q / (α * P) = x * q / P / α := by rw [div_div, mul_comm α P]
  have e2 : x * q / (β * Q) = x * q / Q / β := by rw [div_div, mul_comm β Q]
  rw [e1, e2]
  generalize x * q / P = a at *
  generalize x * q / Q = b at *
  have f : ∀ s t L : ℝ, s ≠ 0 →
      (s / L + q) * (1 - t / s) = (s - t) / L + q - q * (t / s) := by
    intro s t L hs
    calc (s / L + q) * (1 - t / s) = (s - s * (t / s)) / L + q - q * (t / s) := by ring
      _ = (s - t) / L + q - q * (t / s) := by rw [canc t hs]
  rw [f α a Λ hα.ne', f β b M hβ.ne']
  have h1 : (a - α) / M ≤ (a - α) / Λ :=
    div_le_div_of_nonneg_left (by linarith) hΛ hΛM
  have h2 : (α - a) / M ≤ (β - b) / M := div_le_div_of_nonneg_right (by linarith) hM.le
  have h3 : b / β ≤ b / α := div_le_div_of_nonneg_left hb0.le hα hαβ
  have h4 : b / α < a / α := div_lt_div_of_pos_right hab hα
  have h5 : q * (b / β) < q * (a / α) := mul_lt_mul_of_pos_left (h3.trans_lt h4) hq
  have h6 : (α - a) / M = -((a - α) / M) := by ring
  have h7 : (α - a) / Λ = -((a - α) / Λ) := by ring
  rw [h7]
  rw [h6] at h2
  linarith

/-- Once the second rate is larger, it stays larger. -/
theorem stays {Λ M θ η α β c d : ℝ} {V Z W Y : ℝ → ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M) (hα : 0 < α)
    (hα1 : α < 1) (hαβ : α ≤ β) (hc : 0 < c) (hd : 0 < d)
    (h : Phase Λ θ α c V Z) (k : Phase M η β d W Y) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hlt : V x ^ α / c ^ 2 < W x ^ β / d ^ 2) (y : ℝ) (hxy : x < y) (hy1 : y < 1) :
    V y ^ α / c ^ 2 < W y ^ β / d ^ 2 := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hM : 0 < M := hΛ.trans_le hΛM
  by_contra hcon
  have hcon' := not_lt.1 hcon
  have hy0 : 0 < y := hx.1.trans hxy
  obtain ⟨N, hNe⟩ : ∃ N : ℝ → ℝ, N = fun t => W t ^ β / d ^ 2 - V t ^ α / c ^ 2 := ⟨_, rfl⟩
  have hNt : ∀ t, N t = W t ^ β / d ^ 2 - V t ^ α / c ^ 2 := fun t => by rw [hNe]
  have hNc : ContinuousOn N (Icc 0 y) := by
    rw [hNe]
    exact (((k.cV.rpow_const (fun x _ => Or.inr hβ.le)).div_const _).sub
      ((h.cV.rpow_const (fun x _ => Or.inr hα.le)).div_const _)).mono
        (Icc_subset_Icc le_rfl hy1.le)
  have hN0 : N 0 = 0 := by
    rw [hNt, h.V0, k.V0, Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
    simp
  have hNx : 0 < N x := by rw [hNt]; linarith
  have hNy : N y ≤ 0 := by rw [hNt]; linarith
  obtain ⟨a, haI, hamax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hy0.le) hNc
  have hmax : ∀ t ∈ Icc 0 y, N t ≤ N a := fun t ht => hamax ht
  have hNa : 0 < N a := hNx.trans_le (hmax x ⟨hx.1.le, hxy.le⟩)
  have ha0 : 0 < a := by
    rcases haI.1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, hN0] at hNa
      exact absurd hNa (lt_irrefl _)
  have hay : a < y := by
    rcases haI.2.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1] at hNa
      linarith
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, hay.trans hy1⟩
  have hloc : IsLocalMax N a := by
    filter_upwards [Ioo_mem_nhds ha0 hay] with t ht
    exact hmax t ⟨ht.1.le, ht.2.le⟩
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt N (β * (t / W t - 1) / M - α * (t / V t - 1) / Λ) t := by
    intro t ht
    rw [hNe]
    exact (k.dG hd t ht).sub (h.dG hc t ht)
  have hz := hloc.hasDerivAt_eq_zero (hder a ha)
  have hq : β * (a / W a - 1) / M = α * (a / V a - 1) / Λ := by linarith
  have h2 := (k.dA hM hβ hd a ha).sub (h.dA hΛ hα hc a ha)
  have hVa := h.pos a ha
  have hp : 0 < V a ^ α := Real.rpow_pos_of_pos hVa α
  have hP : 0 < V a ^ α / c ^ 2 := by positivity
  have hPQ : V a ^ α / c ^ 2 < W a ^ β / d ^ 2 := by
    rw [hNt] at hNa
    linarith
  have hq0 : 0 < α * (a / V a - 1) / Λ :=
    div_pos (mul_pos hα (by linarith [(one_lt_div hVa).2 (h.V_lt hΛ a ha)])) hΛ
  have he : α ≤ a * (α * (a / V a - 1) / Λ) / (V a ^ α / c ^ 2) := by
    have h3 := h.elastic hΛ hα hα1 a ha
    have e : a * (α * (a / V a - 1) / Λ) / (V a ^ α / c ^ 2)
        = α * (a * (c ^ 2 / Λ * ((a - V a) / V a ^ α)) / V a) := by
      have e1 : a / V a - 1 = (a - V a) / V a := by rw [sub_div, div_self hVa.ne']
      rw [e1, div_div_eq_mul_div]
      ring
    rw [e]
    have h4 : 1 ≤ a * (c ^ 2 / Λ * ((a - V a) / V a ^ α)) / V a := (one_le_div hVa).2 h3
    have h5 := mul_le_mul_of_nonneg_left h4 hα.le
    linarith
  have h6 := alg ha0 hq0 hα hαβ hΛ hΛM hP hPQ he
  refine no_max (N := N) (N₁ := fun t => β * (t / W t - 1) / M - α * (t / V t - 1) / Λ) ?_
    h2 ?_ hz hloc
  · filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
    exact hder t ht
  · rw [hq]
    have h7 := div_lt_div_of_pos_right h6 ha0
    linarith

/-- The width decreases in the ignition temperature. -/
theorem width_theta {Λ θ η α c d R S : ℝ} {V Z W Y σ τ : ℝ → ℝ} (hΛ : 0 < Λ) (hα : 0 < α)
    (hd : 0 < d) (hdc : d < c) (h : Phase Λ θ α c V Z) (k : Phase Λ η α d W Y)
    (hs : Clock α c R V σ) (ht : Clock α d S W τ) : S < R := by
  have hc : 0 < c := hd.trans hdc
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = d / c := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact div_pos hd hc
  have hm1 : m < 1 := by rw [hm]; exact (div_lt_one hc).2 hdc
  have hdm : d = m * c := by rw [hm, div_mul_cancel₀ _ hc.ne']
  have hmI : ∀ x ∈ Ioo (0 : ℝ) 1, m * x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    have h1 := mul_lt_mul_of_pos_right hm1 hx.1
    exact ⟨mul_pos hm0 hx.1, by linarith [hx.2]⟩
  have hmc : ∀ x ∈ Icc (0 : ℝ) 1, m * x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right hm1.le hx.1
    exact ⟨mul_nonneg hm0.le hx.1, by linarith [hx.2]⟩
  have hmd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => m * y) m x := by
    intro x
    have h1 := (hasDerivAt_id x).const_mul m
    rw [mul_one] at h1
    exact h1
  have hmcont : ContinuousOn (fun y : ℝ => m * y) (Icc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hVW : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < W x - V (m * x) := by
    apply backward (fun x => W x - V (m * x)) (k.cV.sub (h.cV.comp hmcont hmc))
    · show W 0 - V (m * 0) = 0
      rw [mul_zero, h.V0, k.V0, sub_zero]
    · intro x hx hN
      have hN' : W x - V (m * x) ≤ 0 := hN
      refine ⟨_, (k.dV x hx).sub (HasDerivAt.comp x (h.dV (m * x) (hmI x hx)) (hmd x)), ?_⟩
      have hWx := k.pos x hx
      have hVx := h.pos _ (hmI x hx)
      have hVl := h.V_lt hΛ _ (hmI x hx)
      have hp : 0 < W x ^ α := Real.rpow_pos_of_pos hWx α
      have hpq : W x ^ α ≤ V (m * x) ^ α := Real.rpow_le_rpow hWx.le (by linarith) hα.le
      have hmW : m * W x < W x := by
        have h1 := mul_lt_mul_of_pos_right hm1 hWx
        linarith
      have h1 : (m * x - V (m * x)) / V (m * x) ^ α < (m * x - m * W x) / W x ^ α := by
        calc (m * x - V (m * x)) / V (m * x) ^ α ≤ (m * x - V (m * x)) / W x ^ α :=
              div_le_div_of_nonneg_left (by linarith) hp hpq
          _ < (m * x - m * W x) / W x ^ α := div_lt_div_of_pos_right (by linarith) hp
      have h2 : 0 < c ^ 2 / Λ * m := by positivity
      have h3 := mul_lt_mul_of_pos_left h1 h2
      have e : d ^ 2 / Λ * ((x - W x) / W x ^ α)
          = c ^ 2 / Λ * m * ((m * x - m * W x) / W x ^ α) := by
        rw [hdm]
        ring
      rw [e]
      have e' : c ^ 2 / Λ * ((m * x - V (m * x)) / V (m * x) ^ α) * m
          = c ^ 2 / Λ * m * ((m * x - V (m * x)) / V (m * x) ^ α) := by ring
      rw [e']
      linarith
  have hmono : StrictMonoOn (fun x => σ (m * x) - τ x) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) ((hs.cs.comp hmcont hmc).sub ht.cs)
    intro x hx
    rw [interior_Icc] at hx
    have hD : HasDerivAt (fun x => σ (m * x) - τ x)
        ((V (m * x) ^ α / c)⁻¹ * m - (W x ^ α / d)⁻¹) x :=
      (HasDerivAt.comp x (hs.ds (m * x) (hmI x hx)) (hmd x)).sub (ht.ds x hx)
    show 0 < deriv (fun x => σ (m * x) - τ x) x
    rw [hD.deriv]
    have hVx := h.pos _ (hmI x hx)
    have hp : 0 < V (m * x) ^ α := Real.rpow_pos_of_pos hVx α
    have hpq : V (m * x) ^ α < W x ^ α := Real.rpow_lt_rpow hVx.le (by linarith [hVW x hx]) hα
    have h1 : d / W x ^ α < d / V (m * x) ^ α := div_lt_div_of_pos_left hd hp hpq
    have e : (V (m * x) ^ α / c)⁻¹ * m = d / V (m * x) ^ α := by
      rw [inv_div, hdm]
      ring
    rw [e, inv_div]
    linarith
  have hσ : StrictMonoOn σ (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hs.cs
    intro x hx
    rw [interior_Icc] at hx
    rw [(hs.ds x hx).deriv]
    exact inv_pos.2 (div_pos (Real.rpow_pos_of_pos (h.pos x hx) α) hc)
  have h1 : σ (m * 0) - τ 0 < σ (m * 1) - τ 1 :=
    hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [mul_zero, mul_one, hs.s0, ht.s0, ht.s1, sub_zero] at h1
  have h2 : σ m < σ 1 := hσ ⟨hm0.le, hm1.le⟩ (right_mem_Icc.2 zero_le_one) hm1
  rw [hs.s1] at h2
  linarith

/-- The derivative of the weighted temperature. -/
theorem dJ {Λ θ α c R : ℝ} {V Z σ : ℝ → ℝ} (hc : 0 < c) (h : Phase Λ θ α c V Z)
    (hs : Clock α c R V σ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => Real.exp (c * σ y - c * R) * (y - Z y))
      (Real.exp (c * σ x - c * R)) x := by
  have hp : 0 < V x ^ α := Real.rpow_pos_of_pos (h.pos x hx) α
  have h1 := (((hs.ds x hx).const_mul c).sub_const (c * R)).exp.mul
    ((hasDerivAt_id x).sub (h.dZ x hx))
  have e : Real.exp (c * σ x - c * R) * (c * (V x ^ α / c)⁻¹) * (x - Z x)
      + Real.exp (c * σ x - c * R) * (1 - (x - Z x) * (c ^ 2 / V x ^ α))
      = Real.exp (c * σ x - c * R) := by
    rw [inv_div]
    ring
  rw [← e]
  exact h1

/-- The width increases in the inverse Lewis number and in the reaction order. -/
theorem width_up {Λ M θ α β c d R S : ℝ} {V Z W Y σ τ : ℝ → ℝ} (hΛ : 0 < Λ) (hΛM : Λ ≤ M)
    (hα : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β) (hd : 0 < d) (hdc : d < c) (hR : 0 < R)
    (h : Phase Λ θ α c V Z) (k : Phase M θ β d W Y)
    (hs : Clock α c R V σ) (ht : Clock β d S W τ) : R < S := by
  have hc : 0 < c := hd.trans hdc
  by_contra hcon
  have hSR : S ≤ R := not_lt.1 hcon
  have hlt : d * S < c * R := by
    have h1 : d * S ≤ d * R := mul_le_mul_of_nonneg_left hSR hd.le
    have h2 : d * R < c * R := mul_lt_mul_of_pos_right hdc hR
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => d * τ x - c * σ x := ⟨_, rfl⟩
  have hEx : ∀ x, E x = d * τ x - c * σ x := fun x => by rw [hE]
  have hEc : ContinuousOn E (Icc 0 1) := by
    rw [hE]
    exact (continuousOn_const.mul ht.cs).sub (continuousOn_const.mul hs.cs)
  have hE0 : E 0 = 0 := by rw [hEx, hs.s0, ht.s0]; ring
  have hE1 : E 1 = d * S - c * R := by rw [hEx, hs.s1, ht.s1]
  have hPpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x ^ α / c ^ 2 := fun x hx =>
    div_pos (Real.rpow_pos_of_pos (h.pos x hx) α) (pow_pos hc 2)
  have hQpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < W x ^ β / d ^ 2 := fun x hx =>
    div_pos (Real.rpow_pos_of_pos (k.pos x hx) β) (pow_pos hd 2)
  have hEd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt E ((W x ^ β / d ^ 2)⁻¹ - (V x ^ α / c ^ 2)⁻¹) x := by
    intro x hx
    have h1 := ((ht.ds x hx).const_mul d).sub ((hs.ds x hx).const_mul c)
    have e : d * (W x ^ β / d)⁻¹ - c * (V x ^ α / c)⁻¹
        = (W x ^ β / d ^ 2)⁻¹ - (V x ^ α / c ^ 2)⁻¹ := by
      rw [inv_div, inv_div, inv_div, inv_div]
      ring
    rw [e] at h1
    rw [hE]
    exact h1
  have key2 : ∀ x ∈ Ioo (0 : ℝ) 1, E 1 < E x := by
    intro x hx
    by_cases hx2 : V x ^ α / c ^ 2 < W x ^ β / d ^ 2
    · have hanti : StrictAntiOn E (Icc x 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc x 1)
          (hEc.mono (Icc_subset_Icc hx.1.le le_rfl))
        intro y hy
        rw [interior_Icc] at hy
        have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
        rw [(hEd y hyI).deriv]
        have h1 := stays hΛ hΛM hα hα1 hαβ hc hd h k x hx hx2 y hy.1 hy.2
        have h2 := inv_strictAnti₀ (hPpos y hyI) h1
        linarith
      exact hanti (left_mem_Icc.2 hx.2.le) (right_mem_Icc.2 hx.2.le) hx.2
    · have hmono : MonotoneOn E (Icc 0 x) := by
        have hI : ∀ y ∈ Ioo 0 x, y ∈ Ioo (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (hEc.mono (Icc_subset_Icc le_rfl hx.2.le))
        · intro y hy
          rw [interior_Icc] at hy
          exact (hEd y (hI y hy)).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hEd y (hI y hy)).deriv]
          have h1 : W y ^ β / d ^ 2 ≤ V y ^ α / c ^ 2 := by
            by_contra hn
            exact hx2 (stays hΛ hΛM hα hα1 hαβ hc hd h k y (hI y hy) (not_le.1 hn) x hy.2 hx.2)
          have h2 := inv_anti₀ (hQpos y (hI y hy)) h1
          linarith
      have h1 := hmono (left_mem_Icc.2 hx.1.le) (right_mem_Icc.2 hx.1.le) hx.1.le
      rw [hE0] at h1
      rw [hE1]
      linarith
  have hJ : StrictMonoOn (fun y => Real.exp (d * τ y - d * S) * (y - Y y)
      - Real.exp (c * σ y - c * R) * (y - Z y)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact ((((continuousOn_const.mul ht.cs).sub continuousOn_const).rexp).mul
        (continuousOn_id.sub k.cZ)).sub
        ((((continuousOn_const.mul hs.cs).sub continuousOn_const).rexp).mul
        (continuousOn_id.sub h.cZ))
    · intro x hx
      rw [interior_Icc] at hx
      have hD : HasDerivAt (fun y => Real.exp (d * τ y - d * S) * (y - Y y)
          - Real.exp (c * σ y - c * R) * (y - Z y))
          (Real.exp (d * τ x - d * S) - Real.exp (c * σ x - c * R)) x :=
        (dJ hd k ht x hx).sub (dJ hc h hs x hx)
      rw [hD.deriv]
      have h1 := key2 x hx
      rw [hE1, hEx] at h1
      have h2 : Real.exp (c * σ x - c * R) < Real.exp (d * τ x - d * S) :=
        Real.exp_lt_exp.2 (by linarith)
      linarith
  have h1 : Real.exp (d * τ 0 - d * S) * (0 - Y 0) - Real.exp (c * σ 0 - c * R) * (0 - Z 0)
      < Real.exp (d * τ 1 - d * S) * (1 - Y 1) - Real.exp (c * σ 1 - c * R) * (1 - Z 1) :=
    hJ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [h.Z0, k.Z0, h.Z1, k.Z1, hs.s1, ht.s1, sub_self (d * S), sub_self (c * R)] at h1
  simp only [sub_self, mul_zero] at h1
  exact absurd h1 (lt_irrefl _)

end FlameSpeed

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_03654_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ₁ θ₂ Λ α c₁ c₂ R₁ R₂ _ hθ _ hΛ hα _ h1 h2
    obtain ⟨V, Z, σ, h, hs⟩ := FlameSpeed.phase_of_front hΛ h1
    obtain ⟨W, Y, τ, k, ht⟩ := FlameSpeed.phase_of_front hΛ h2
    have hc : c₂ < c₁ := by
      by_contra hcon
      exact FlameSpeed.compare_weak hΛ le_rfl hθ hα le_rfl h1.1 (not_lt.1 hcon) h k
    exact ⟨hc, FlameSpeed.width_theta hΛ hα h2.1 hc h k hs ht⟩
  · intro θ Λ₁ Λ₂ α c₁ c₂ R₁ R₂ _ _ hΛ hΛM hα hα1 h1 h2
    obtain ⟨V, Z, σ, h, hs⟩ := FlameSpeed.phase_of_front hΛ h1
    obtain ⟨W, Y, τ, k, ht⟩ := FlameSpeed.phase_of_front (hΛ.trans hΛM) h2
    have hc : c₂ < c₁ := by
      by_contra hcon
      exact FlameSpeed.compare hΛ hΛM.le hα le_rfl (Or.inl hΛM) h1.1 (not_lt.1 hcon) h k
    exact ⟨hc, FlameSpeed.width_up hΛ hΛM.le hα hα1 le_rfl h2.1 hc h1.2.1 h k hs ht⟩
  · intro θ Λ α₁ α₂ c₁ c₂ R₁ R₂ _ _ hΛ hα hαβ hβ h1 h2
    obtain ⟨V, Z, σ, h, hs⟩ := FlameSpeed.phase_of_front hΛ h1
    obtain ⟨W, Y, τ, k, ht⟩ := FlameSpeed.phase_of_front hΛ h2
    have hc : c₂ < c₁ := by
      by_contra hcon
      exact FlameSpeed.compare hΛ le_rfl hα hαβ.le (Or.inr hαβ) h1.1 (not_lt.1 hcon) h k
    exact ⟨hc, FlameSpeed.width_up hΛ le_rfl hα (hαβ.trans hβ) hαβ.le h2.1 hc h1.2.1 h k hs ht⟩
