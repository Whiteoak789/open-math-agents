import OMAStatements.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability_c2

/-!
把轨道标记为它在时刻零的初值 y。稳定性保证标记的平方范数在远离零的状态上有
一致正下界。严格情形取初值球上的光滑截断 b，用 2 - exp(-t) + exp(t) b(y)
除这个平方范数。等度吸引性保证在远离零处，截断项非零的时间有界。周期系统
可在整周期后重新应用初始时刻的稳定性，再用紧致性统一收敛时间。
-/

open OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability_c2
open Filter Topology Set

namespace LyapunovConverse

variable {n : ℕ} {f F : ℝ → State n → State n} {B : ℝ × State n → State n}
  {V : ℝ × State n → ℝ} {b : Bool}

private theorem orbit_solves (h : Evolution f F B) (y : State n) (s : ℝ) :
    SolvesFrom f s (fun t => F t y) :=
  fun t _ => (h.trajectory y t).hasDerivWithinAt

private theorem back_zero (h : Evolution f F B) (t : ℝ) (ht : 0 ≤ t) :
    B (t, 0) = 0 := by
  have hz : SolvesFrom f 0 (fun _ => 0) := by
    intro r _
    rw [h.equilibrium]
    exact (hasDerivAt_const r (0 : State n)).hasDerivWithinAt
  have e := h.unique 0 _ hz t ht
  change F t (B (0, 0)) = 0 at e
  have e₀ := h.left_inv 0 0
  rw [h.initial] at e₀
  rw [e₀] at e
  exact (congrArg (fun x => B (t, x)) e.symm).trans (h.left_inv t 0)

private theorem small_energy (hp : PositiveEnergy V)
    (hv : ∀ p, 0 ≤ p.1 → ContinuousAt V p)
    (s : ℝ) (hs : 0 ≤ s) (a : ℝ) (ha : 0 < a) :
    ∃ δ > (0 : ℝ), ∀ x : State n, ‖x‖ < δ → V (s, x) < a := by
  have h : ContinuousAt (fun x => V (s, x)) (0 : State n) :=
    (hv (s, 0) hs).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h a ha
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have e := hd (x := x) (by simpa using hx)
  simp only [hp.1 s hs, dist_zero_right, Real.norm_eq_abs] at e
  exact (le_abs_self _).trans_lt e

private theorem stable_of_test (g : GeneralizedTest f b) : Stable f := by
  obtain ⟨V, hp, hv, c, _, _, _, h⟩ := g
  intro s hs ε hε
  obtain ⟨a, ha, hlow⟩ := hp.2 ε hε
  obtain ⟨δ, hδ, hd⟩ := small_energy hp hv s hs a ha
  refine ⟨δ, hδ, fun u hu hx t ht => ?_⟩
  by_contra! he
  exact (not_lt_of_ge (hlow t (hs.trans ht) _ he))
    ((h s hs u hu t ht).1.trans_lt (hd _ hx))

private theorem equi_of_test (g : GeneralizedTest f true) :
    EquiAsymptoticallyStable f := by
  refine ⟨stable_of_test g, ?_⟩
  obtain ⟨V, hp, hv, c, hc, w, hw, h⟩ := g
  intro s hs
  obtain ⟨δ, hδ, hd⟩ := small_energy hp hv s hs c hc
  refine ⟨δ / 2, half_pos hδ, fun ε hε => ?_⟩
  obtain ⟨a, ha, hlow⟩ := hp.2 ε hε
  have hwpos : 0 < w a := hw.2.2 ▸ hw.2.1 ha
  refine ⟨s + c / w a, le_add_of_nonneg_right (div_pos hc hwpos).le, fun u hu hx t ht => ?_⟩
  have htime : c / w a ≤ t - s := by linarith
  have hst : s ≤ t := by linarith [div_pos hc hwpos]
  have hi := hd (u s) (hx.trans_lt (half_lt_self hδ))
  have bound := ((h s hs u hu t hst).2 rfl).2 hi
  by_contra! he
  have h₁ := hlow t (hs.trans hst) _ he
  have h₂ := mul_le_mul_of_nonneg_left (hw.2.1.monotone h₁) (sub_nonneg.mpr hst)
  have h₃ := (div_le_iff₀ hwpos).mp htime
  linarith

private theorem asymptotic_of_equi (e : EquiAsymptoticallyStable f) :
    AsymptoticallyStable f := by
  refine ⟨e.1, fun s hs => ?_⟩
  obtain ⟨r, hr, he⟩ := e.2 s hs
  refine ⟨r, hr, fun u hu hx => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨T, _, hT⟩ := he ε hε
  filter_upwards [eventually_ge_atTop T] with t ht
  simpa using hT u hu hx.le t ht

/- 轨道上的微分不等式，既可由经典判据推出，也可在连续坐标中直接验证。 -/
private def Rate (F : ℝ → State n → State n) (V : ℝ × State n → ℝ) (b : Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ w : ℝ → ℝ, Comparison w ∧ ∀ y t, 0 ≤ t → ∃ d : ℝ,
    HasDerivAt (fun r => V (r, F r y)) d t ∧ d ≤ 0 ∧
      (b = true → (F t y ≠ 0 → d < 0) ∧ (V (t, F t y) < c → d ≤ -w (V (t, F t y))))

private theorem nonincreasing {v : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (h : ∀ t ∈ D, ∃ d : ℝ, HasDerivAt v d t ∧ d ≤ 0) :
    AntitoneOn v D := by
  apply antitoneOn_of_deriv_nonpos hD
  · intro t ht
    obtain ⟨d, hd, _⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, hd, _⟩ := h t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd, hn⟩ := h t (interior_subset ht)
    exact hd.deriv.symm ▸ hn

private theorem generalized_of_rate (h : Evolution f F B) (hp : PositiveEnergy V)
    (hv : ∀ p, 0 ≤ p.1 → ContinuousAt V p) (r : Rate F V b) :
    GeneralizedTest f b := by
  obtain ⟨c, hc, w, hw, hrate⟩ := r
  refine ⟨V, hp, hv, c, hc, w, hw, fun s hs u hu t ht => ?_⟩
  let y := B (s, u s)
  let v := fun z => V (z, F z y)
  have mono : AntitoneOn v (Ici s) := by
    apply nonincreasing (convex_Ici s)
    intro z hz
    obtain ⟨d, hd, hn, _⟩ := hrate y z (hs.trans hz)
    exact ⟨d, hd, hn⟩
  have est : ∀ z, s ≤ z → v z ≤ v s :=
    fun z hz => mono (le_refl s) hz hz
  have et : u t = F t y := (h.unique s u hu t ht).symm
  have es : u s = F s y := (h.unique s u hu s le_rfl).symm
  rw [et, es]
  refine ⟨est t ht, fun hb => ⟨?_, ?_⟩⟩
  · intro hst hsne
    have hstrict : StrictAntiOn v (Ici s) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici s)
      · intro z hz
        obtain ⟨d, hd, _⟩ := hrate y z (hs.trans hz)
        exact hd.continuousAt.continuousWithinAt
      · intro z hz
        have hz0 := hs.trans (show s ≤ z from interior_subset hz)
        obtain ⟨d, hd, _, hdec⟩ := hrate y z hz0
        have hn : F z y ≠ 0 := by
          intro he
          have hy := h.left_inv z y
          rw [he, back_zero h z hz0] at hy
          have eq := h.right_inv s 0
          rw [back_zero h s hs] at eq
          exact hsne (by rw [← hy]; exact eq)
        exact hd.deriv.trans_lt ((hdec hb).1 hn)
    exact hstrict (le_refl s) ht hst
  · intro hsmall
    have hm : AntitoneOn (fun z => v z + (z - s) * w (v t)) (Icc s t) := by
      apply nonincreasing (convex_Icc s t)
      intro z hz
      obtain ⟨d, hd, _, hdec⟩ := hrate y z (hs.trans hz.1)
      have hbound : d ≤ -w (v z) := (hdec hb).2 ((est z hz.1).trans_lt hsmall)
      have hcomp := hw.2.1.monotone (show v t ≤ v z from mono hz.1 ht hz.2)
      have hd' : HasDerivAt v d z := hd
      refine ⟨_, hd'.add (((hasDerivAt_id' z).sub_const s).mul_const (w (v t))), ?_⟩
      linarith
    have e := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simpa only [sub_self, zero_mul, add_zero] using e

private theorem chain (h : Evolution f F B) (y : State n) (t : ℝ)
    (hv : ContDiffAt ℝ 1 V (t, F t y)) :
    HasDerivAt (fun r => V (r, F r y)) (fderiv ℝ V (t, F t y) (1, f t (F t y))) t :=
  (hv.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (h.trajectory y t))

private theorem generalized_of_classical (h : Evolution f F B) (g : ClassicalTest f b) :
    GeneralizedTest f b := by
  obtain ⟨V, hp, hv, c, hc, w, hw, hd⟩ := g
  apply generalized_of_rate h hp (fun p h0 => (hv p h0).continuousAt)
  exact ⟨c, hc, w, hw, fun y t ht => ⟨_, chain h y t (hv _ ht), hd t ht (F t y)⟩⟩

private theorem classical_of_rate (h : Evolution f F B) (hp : PositiveEnergy V)
    (hv : ∀ p, 0 ≤ p.1 → ContDiffAt ℝ 1 V p) (r : Rate F V b) :
    ClassicalTest f b := by
  obtain ⟨c, hc, w, hw, hd⟩ := r
  refine ⟨V, hp, hv, c, hc, w, hw, fun t ht x => ?_⟩
  obtain ⟨d, hder, hrest⟩ := hd (B (t, x)) t ht
  rw [hder.unique (chain h _ _ (hv _ ht)), h.right_inv] at hrest
  exact hrest

private theorem tests_of_rate (h : Evolution f F B) (hp : PositiveEnergy V)
    (hv : ∀ p, 0 ≤ p.1 → ContinuousAt V p)
    (hv' : ContDiff ℝ 1 B → ∀ p, 0 ≤ p.1 → ContDiffAt ℝ 1 V p) (r : Rate F V b) :
    GeneralizedTest f b ∧ (ContDiff ℝ 1 B → ClassicalTest f b) :=
  ⟨generalized_of_rate h hp hv r, fun hb => classical_of_rate h hp (hv' hb) r⟩

private theorem label_bound (h : Evolution f F B) (hs : Stable f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ∀ x, ε ≤ ‖x‖ → δ ≤ ‖B (t, x)‖ := by
  obtain ⟨δ, hδ, hd⟩ := hs 0 le_rfl ε hε
  refine ⟨δ, hδ, fun t ht x hx => ?_⟩
  by_contra! hy
  have he := hd _ (orbit_solves h (B (t, x)) 0) (by rwa [h.initial]) t ht
  rw [h.right_inv] at he
  exact (not_lt_of_ge hx) he

private theorem tests_of_stable (h : Evolution f F B) (hs : Stable f) :
    GeneralizedTest f false ∧ (ContDiff ℝ 1 B → ClassicalTest f false) := by
  apply tests_of_rate (V := fun p => ‖B p‖ ^ 2) h
  · constructor
    · intro t ht
      simp [back_zero h t ht]
    · intro ε hε
      obtain ⟨δ, hδ, hd⟩ := label_bound h hs ε hε
      exact ⟨δ ^ 2, sq_pos_of_pos hδ, fun t ht x hx =>
        pow_le_pow_left₀ hδ.le (hd t ht x hx) 2⟩
  · exact fun _ _ => (h.inverse_cont.norm.pow 2).continuousAt
  · exact fun hb _ _ => hb.contDiffAt.norm_sq ℝ
  · refine ⟨1, one_pos, id, ⟨continuous_id, strictMono_id, rfl⟩, fun y t _ => ⟨0, ?_, le_rfl, by simp⟩⟩
    simp only [h.left_inv]
    exact hasDerivAt_const t _

/- 周期系统中，在任意整周期处可从零时刻的稳定性估计重新开始。 -/
private theorem shift_solves (h : Evolution f F B) {p : ℝ} (hp : Function.Periodic f p)
    (y : State n) : SolvesFrom f 0 (fun t => F (t + p) y) := by
  intro t _
  have d := (h.trajectory y (t + p)).scomp t ((hasDerivAt_id' t).add_const p)
  rw [hp t, one_smul] at d
  exact d.hasDerivWithinAt

private theorem equi_of_periodic (h : Evolution f F B) (per : PeriodicField f)
    (ha : AsymptoticallyStable f) : EquiAsymptoticallyStable f := by
  obtain ⟨P, hP, hp⟩ := per
  refine ⟨ha.1, fun s hs => ?_⟩
  obtain ⟨r, hr, hlim⟩ := ha.2 s hs
  refine ⟨r / 2, half_pos hr, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := ha.1 0 le_rfl ε hε
  let K := Metric.closedBall (0 : State n) (r / 2)
  let good := fun A : Set (State n) =>
    ∃ T : ℝ, s ≤ T ∧ ∀ x ∈ A, ∀ t, T ≤ t → ‖F t (B (s, x))‖ < ε
  have hall : good K := by
    have compact : IsCompact K := isCompact_closedBall _ _
    apply compact.induction_on (p := good)
    · exact ⟨s, le_rfl, fun _ hx => False.elim hx⟩
    · rintro A C sub ⟨T, hT, he⟩
      exact ⟨T, hT, fun x hx => he x (sub hx)⟩
    · rintro A C ⟨T, hT, he⟩ ⟨U, hU, hu⟩
      refine ⟨max T U, hT.trans (le_max_left _ _), fun x hx t ht => ?_⟩
      rcases hx with hx | hx
      · exact he x hx t ((le_max_left _ _).trans ht)
      · exact hu x hx t ((le_max_right _ _).trans ht)
    · intro x hx
      have hx' : ‖x‖ ≤ r / 2 := by simpa [K, Metric.mem_closedBall] using hx
      have conv := hlim _ (orbit_solves h (B (s, x)) s)
        (by rw [h.right_inv]; exact hx'.trans_lt (half_lt_self hr))
      obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 conv δ hδ)
      obtain ⟨k, hk⟩ := exists_nat_gt (max T s / P)
      let p : ℝ := k * P
      have hkp : max T s < p := (div_lt_iff₀ hP).mp hk
      have hsmall : ‖F p (B (s, x))‖ < δ := by
        simpa using hT p ((le_max_left _ _).trans hkp.le)
      refine ⟨{z | ‖F p (B (s, z))‖ < δ}, ?_, p, (le_max_right _ _).trans hkp.le, ?_⟩
      · have hc : Continuous (fun z => F p (B (s, z))) :=
          (h.dependence p).comp (h.inverse_cont.comp (continuous_const.prodMk continuous_id))
        exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc.norm continuous_const).mem_nhds hsmall)
      · intro z hz t ht
        have e := hd _ (shift_solves h (hp.nat_mul k) (B (s, z)))
          (by rw [zero_add]; exact hz) (t - p) (sub_nonneg.mpr ht)
        change ‖F (t - p + p) (B (s, z))‖ < ε at e
        rwa [sub_add_cancel] at e
  obtain ⟨T, hT, he⟩ := hall
  refine ⟨T, hT, fun u hu hx t ht => ?_⟩
  have mem : u s ∈ K := by simpa [K, Metric.mem_closedBall] using hx
  have e := he (u s) mem t ht
  rwa [h.unique s u hu t (hT.trans ht)] at e

/- 严格证书。分母在小初值处有指数项，在截断支撑外仍严格递增且有界。 -/
private noncomputable def denom (a t : ℝ) : ℝ :=
  2 - Real.exp (-t) + Real.exp t * a

private noncomputable def energy (B : ℝ × State n → State n)
    (χ : ContDiffBump (0 : State n)) (p : ℝ × State n) : ℝ :=
  ‖B p‖ ^ 2 / denom (χ (B p)) p.1

private theorem denom_pos {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) : 0 < denom a t := by
  have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  unfold denom
  linarith [mul_nonneg (Real.exp_pos t).le ha]

private theorem denom_deriv (a t : ℝ) :
    HasDerivAt (denom a) (Real.exp (-t) + Real.exp t * a) t := by
  have h := (((hasDerivAt_id' t).neg.exp).const_sub (2 : ℝ)).add
    ((Real.hasDerivAt_exp t).mul_const a)
  simp at h
  exact h

private theorem energy_cont (h : Evolution f F B) (χ : ContDiffBump (0 : State n))
    (p : ℝ × State n) (ht : 0 ≤ p.1) : ContinuousAt (energy B χ) p := by
  have hc : Continuous (fun z : ℝ × State n => denom (χ (B z)) z.1) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_fst.neg)).add
      ((Real.continuous_exp.comp continuous_fst).mul (χ.continuous.comp h.inverse_cont))
  exact (h.inverse_cont.norm.pow 2).continuousAt.div hc.continuousAt
    (denom_pos ht χ.nonneg).ne'

private theorem energy_smooth (hb : ContDiff ℝ 1 B) (χ : ContDiffBump (0 : State n))
    (p : ℝ × State n) (ht : 0 ≤ p.1) : ContDiffAt ℝ 1 (energy B χ) p := by
  have hχ : ContDiff ℝ 1 (fun y => χ y) := χ.contDiff (n := 1)
  have hc : ContDiff ℝ 1 (fun z : ℝ × State n => denom (χ (B z)) z.1) :=
    (contDiff_const.sub contDiff_fst.neg.exp).add
      (contDiff_fst.exp.mul (hχ.comp hb))
  exact (hb.contDiffAt.norm_sq ℝ).div hc.contDiffAt (denom_pos ht χ.nonneg).ne'

/- 在低能级，分母的指数项至少为一。否则初值在内球之外且分母小于三。 -/
private theorem fast_denom (χ : ContDiffBump (0 : State n)) (y : State n)
    (t : ℝ) (ht : 0 ≤ t)
    (hs : ‖y‖ ^ 2 / denom (χ y) t < χ.rIn ^ 2 / 3) :
    denom (χ y) t ≤ 3 * (Real.exp (-t) + Real.exp t * χ y) := by
  have hlarge : 1 ≤ Real.exp t * χ y := by
    by_cases hy : ‖y‖ ≤ χ.rIn
    · rw [χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hy), mul_one]
      exact Real.one_le_exp_iff.mpr ht
    · have hsq := pow_le_pow_left₀ χ.rIn_pos.le (le_of_not_ge hy) 2
      have hlt := (div_lt_iff₀ (denom_pos ht χ.nonneg)).mp hs
      by_contra! hsmall
      have hden : denom (χ y) t < 3 := by
        unfold denom
        linarith [Real.exp_pos (-t)]
      have hprod := mul_lt_mul_of_pos_left hden (show 0 < χ.rIn ^ 2 / 3 from
        div_pos (sq_pos_of_pos χ.rIn_pos) (by norm_num))
      linarith
  unfold denom
  linarith [Real.exp_pos (-t)]

private theorem energy_rate (h : Evolution f F B) (χ : ContDiffBump (0 : State n)) :
    Rate F (energy B χ) true := by
  refine ⟨χ.rIn ^ 2 / 3, div_pos (sq_pos_of_pos χ.rIn_pos) (by norm_num),
    fun x => x / 3, ⟨continuous_id.div_const 3, fun _ _ e => div_lt_div_of_pos_right e
      (by norm_num), zero_div _⟩, ?_⟩
  intro y t ht
  let D := denom (χ y) t
  let A := Real.exp (-t) + Real.exp t * χ y
  have hD : 0 < D := denom_pos ht χ.nonneg
  have hA : 0 < A := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg (Real.exp_pos _).le χ.nonneg)
  have hd : HasDerivAt (fun z => ‖y‖ ^ 2 / denom (χ y) z)
      (-(‖y‖ ^ 2 * A) / D ^ 2) t := by
    have e := (hasDerivAt_const t (‖y‖ ^ 2)).div (denom_deriv (χ y) t) hD.ne'
    simp only [zero_mul, zero_sub] at e
    exact e
  simp only [energy, h.left_inv]
  refine ⟨_, hd, div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hA.le)) (sq_nonneg _), fun _ => ⟨?_, ?_⟩⟩
  · intro hx
    have hy : y ≠ 0 := by
      intro e
      have eq := h.right_inv t 0
      rw [back_zero h t ht] at eq
      exact hx (e ▸ eq)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hy)) hA)) (sq_pos_of_pos hD)
  · intro hs
    have hfast : D ≤ 3 * A := fast_denom χ y t ht hs
    change -(‖y‖ ^ 2 * A) / D ^ 2 ≤ -(‖y‖ ^ 2 / D / 3)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hfast (sq_nonneg ‖y‖)]

private theorem tests_of_equi (h : Evolution f F B) (ha : EquiAsymptoticallyStable f) :
    GeneralizedTest f true ∧ (ContDiff ℝ 1 B → ClassicalTest f true) := by
  obtain ⟨r, hr, he⟩ := ha.2 0 le_rfl
  let χ : ContDiffBump (0 : State n) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine tests_of_rate h ?_ (energy_cont h χ) (fun hb => energy_smooth hb χ) (energy_rate h χ)
  constructor
  · intro t ht
    simp [energy, back_zero h t ht]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := label_bound h ha.1 ε hε
  obtain ⟨T, _, hT⟩ := he ε hε
  refine ⟨δ ^ 2 / (2 + Real.exp T), by positivity, fun t ht x hx => ?_⟩
  let y := B (t, x)
  have hbound : Real.exp t * χ y ≤ Real.exp T := by
    rcases le_total t T with hle | hge
    · exact (mul_le_of_le_one_right (Real.exp_pos t).le χ.le_one).trans
        (Real.exp_le_exp.mpr hle)
    · have hout : r ≤ ‖y‖ := by
        by_contra! hin
        have hlt := hT _ (orbit_solves h y 0) (by rw [h.initial]; exact hin.le) t hge
        change ‖F t (B (t, x))‖ < ε at hlt
        rw [h.right_inv] at hlt
        exact (not_lt_of_ge hx) hlt
      have dist : χ.rOut ≤ dist y 0 := by rw [dist_zero_right]; exact hout
      rw [χ.zero_of_le_dist dist, mul_zero]
      exact (Real.exp_pos _).le
  have hden : denom (χ y) t ≤ 2 + Real.exp T := by
    unfold denom
    linarith [Real.exp_pos (-t)]
  have hpos : 0 < denom (χ y) t := denom_pos ht χ.nonneg
  exact (div_le_div_of_nonneg_left (sq_nonneg δ) hpos hden).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le (hd t ht x hx) 2) hpos.le)

end LyapunovConverse

open LyapunovConverse

theorem OMA.solution : type_of% @OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability_c2.main := by
  intro n f F B h
  have sg : Stable f ↔ GeneralizedTest f false :=
    ⟨fun hs => (tests_of_stable h hs).1, stable_of_test⟩
  have ag : EquiAsymptoticallyStable f ↔ GeneralizedTest f true :=
    ⟨fun ha => (tests_of_equi h ha).1, equi_of_test⟩
  have sc : ContDiff ℝ 1 B → (Stable f ↔ ClassicalTest f false) :=
    fun hb => ⟨fun hs => (tests_of_stable h hs).2 hb,
      fun hc => stable_of_test (generalized_of_classical h hc)⟩
  have ac : ContDiff ℝ 1 B → (EquiAsymptoticallyStable f ↔ ClassicalTest f true) :=
    fun hb => ⟨fun ha => (tests_of_equi h ha).2 hb,
      fun hc => equi_of_test (generalized_of_classical h hc)⟩
  refine ⟨sg, ag, fun hb => ⟨sc hb, ac hb⟩, fun per => ?_⟩
  have eq : AsymptoticallyStable f ↔ EquiAsymptoticallyStable f :=
    ⟨equi_of_periodic h per, asymptotic_of_equi⟩
  exact ⟨eq.trans ag, fun hb => eq.trans (ac hb)⟩
