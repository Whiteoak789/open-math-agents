import OMAStatements.S_mo_194922_c2
import Mathlib

namespace W4e194922
open OMA.S_mo_194922_c2 Filter Topology

lemma path_ne (x h : ℝ) (hh : h ≠ 0) : (x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h ≠ 0 := by
  intro e
  have := congrArg Complex.im e
  simp [pow_two] at this
  exact hh this

lemma path_cont (x : ℝ) : Continuous fun h : ℝ => (x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h := by
  fun_prop

lemma path_tendsto (x : ℝ) :
    Tendsto (fun h : ℝ => (x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (path_cont x).tendsto 0
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact path_ne x h hh

lemma forward (f g : ℂ → ℂ) (a : ℝ) (hg : ContinuousAt g 0) (hf : SimplePart f a g) (x : ℝ) :
    Profile f x (a * x + (g 0).re) := by
  have h1 : Tendsto (fun h : ℝ => a * x / (x ^ 2 * h ^ 2 + 1)) (𝓝[≠] 0) (𝓝 (a * x)) := by
    have : Continuous fun h : ℝ => a * x / (x ^ 2 * h ^ 2 + 1) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun h => by positivity
    have := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
      div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => (g ((x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h)).re) (𝓝[≠] 0)
      (𝓝 (g 0).re) :=
    (Complex.continuous_re.tendsto _).comp
      (hg.tendsto.comp ((path_tendsto x).mono_right nhdsWithin_le_nhds))
  refine (h1.add h2).congr' ?_
  filter_upwards [(path_tendsto x).eventually hf, self_mem_nhdsWithin] with h hh h0
  have h0' : h ≠ 0 := h0
  rw [hh, Complex.add_re]
  congr 1
  rw [Complex.div_re]
  have hp : (x ^ 2 * h ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  have hq : (x * h ^ 2) * (x * h ^ 2) + h * h ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h0')).ne'
  simp [Complex.normSq_apply, pow_two]
  simp only [pow_two] at hp hq
  field_simp

lemma gamma (x : ℝ) : Profile Complex.Gamma x (x - Real.eulerMascheroniConstant) := by
  have hd : HasDerivAt (fun z : ℂ => Complex.Gamma (z + 1))
      (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h := Complex.hasDerivAt_Gamma_one
    have h' : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
      simpa using h
    simpa using h'.comp_add_const 0 1
  have hc : ContinuousAt (dslope (fun z : ℂ => Complex.Gamma (z + 1)) 0) 0 :=
    continuousAt_dslope_same.2 hd.differentiableAt
  have := forward Complex.Gamma _ 1 hc ?_ x
  · rw [dslope_same, hd.deriv] at this
    simpa [sub_eq_add_neg] using this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    rw [dslope_of_ne _ hz', slope_def_field, Complex.Gamma_add_one z hz']
    simp only [zero_add, Complex.Gamma_one, sub_zero, Complex.ofReal_one]
    field_simp
    ring

lemma pow_zero_lim {k : ℕ} (hk : 0 < k) : Tendsto (fun h : ℝ => h ^ k) (𝓝[≠] 0) (𝓝 0) := by
  have := (continuous_pow (M := ℝ) k).tendsto 0
  rw [zero_pow (by omega)] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma lead_re {f g : ℂ → ℂ} {N : ℕ} (hN : 0 < N) (hg : AnalyticAt ℂ g 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z / z ^ N) {L : ℝ} (hL : Profile f 0 L) :
    (g 0 / Complex.I ^ N).re = 0 := by
  have h1 := (pow_zero_lim hN).mul hL
  rw [zero_mul] at h1
  have h2 : Tendsto (fun h : ℝ => (g (((0 : ℝ) : ℂ) * (h : ℂ) ^ 2 + Complex.I * h)
      / Complex.I ^ N).re) (𝓝[≠] 0) (𝓝 (g 0 / Complex.I ^ N).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((hg.continuousAt.tendsto.comp
        ((path_tendsto 0).mono_right nhdsWithin_le_nhds)).div_const _)
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  filter_upwards [(path_tendsto 0).eventually hf, self_mem_nhdsWithin] with h hh h0
  have h0' : (h : ℂ) ≠ 0 := by exact_mod_cast h0
  rw [hh, ← Complex.re_ofReal_mul]
  congr 1
  have hI := Complex.I_ne_zero
  simp only [Complex.ofReal_zero, zero_mul, zero_add, mul_pow, Complex.ofReal_pow]
  field_simp

lemma lead_im {f g : ℂ → ℂ} {N : ℕ} (hN : 2 ≤ N) (hg : AnalyticAt ℂ g 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z / z ^ N) {L M x : ℝ} (hx : x ≠ 0)
    (hL : Profile f 0 L) (hM : Profile f x M) :
    (g 0 / Complex.I ^ N).im = 0 := by
  have h1 := (pow_zero_lim (show 0 < N - 1 by omega)).mul (hM.sub hL)
  rw [zero_mul] at h1
  have hI := Complex.I_ne_zero
  let φ : ℝ → ℂ := fun h => g ((x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h) / ((x : ℂ) * h + Complex.I) ^ N
    - g (((0 : ℝ) : ℂ) * (h : ℂ) ^ 2 + Complex.I * h) / Complex.I ^ N
  have hid : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hpath : ∀ y : ℝ, HasDerivAt (fun h : ℝ => (y : ℂ) * (h : ℂ) ^ 2 + Complex.I * h)
      Complex.I 0 := by
    intro y
    have : HasDerivAt (fun h : ℝ => (y : ℂ) * (h : ℂ) ^ 2 + Complex.I * h) _ 0 :=
      ((hid.pow 2).const_mul (y : ℂ)).add (hid.const_mul Complex.I)
    simpa using this
  have hgd : ∀ y : ℝ, HasDerivAt (fun h : ℝ => g ((y : ℂ) * (h : ℂ) ^ 2 + Complex.I * h))
      (deriv g 0 * Complex.I) 0 := by
    intro y
    have hg' : HasDerivAt g (deriv g 0) ((y : ℂ) * ((0 : ℝ) : ℂ) ^ 2 + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using hg.differentiableAt.hasDerivAt
    exact HasDerivAt.comp (h₂ := g) (0 : ℝ) hg' (hpath y)
  have hden : HasDerivAt (fun h : ℝ => ((x : ℂ) * h + Complex.I) ^ N)
      (N * Complex.I ^ (N - 1) * x) 0 := by
    have : HasDerivAt (fun h : ℝ => ((x : ℂ) * h + Complex.I) ^ N) _ 0 :=
      ((hid.const_mul (x : ℂ)).add_const Complex.I).pow N
    simpa using this
  have hφ : HasDerivAt φ (-(N * x * (g 0 / Complex.I ^ N) / Complex.I)) 0 := by
    have := ((hgd x).div hden (by simp)).sub ((hgd 0).div_const (Complex.I ^ N))
    refine HasDerivAt.congr_deriv (f := φ) this ?_
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [Complex.ofReal_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Nat.add_sub_cancel]
    field_simp
    ring
  have hs := hasDerivAt_iff_tendsto_slope.1 hφ
  have hs' := (Complex.continuous_re.tendsto _).comp hs
  have key : (-(N * x * (g 0 / Complex.I ^ N) / Complex.I)).re = 0 := by
    refine tendsto_nhds_unique hs' (h1.congr' ?_)
    filter_upwards [(path_tendsto 0).eventually hf, (path_tendsto x).eventually hf,
      self_mem_nhdsWithin] with h hh hh2 h0
    have h0' : (h : ℂ) ≠ 0 := by exact_mod_cast h0
    have h0r : h ≠ 0 := h0
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hb : (x : ℂ) * h + Complex.I ≠ 0 := by
      intro e
      have := congrArg Complex.im e
      simp at this
    rw [hh, hh2, ← Complex.sub_re, ← Complex.re_ofReal_mul, Function.comp_apply, slope_def_module,
      hφ0, sub_zero, sub_zero, Complex.real_smul]
    congr 1
    have e1 : (x : ℂ) * (h : ℂ) ^ 2 + Complex.I * h = h * (x * h + Complex.I) := by ring
    have e2 : ((0 : ℝ) : ℂ) * (h : ℂ) ^ 2 + Complex.I * h = h * Complex.I := by simp; ring
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [φ]
    rw [show k + 1 - 1 = k by omega, e1, e2, mul_pow, mul_pow]
    push_cast
    field_simp
    ring
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [Complex.div_I] at key
  have : (N * x : ℝ) * (g 0 / Complex.I ^ N).im = 0 := by
    have e : -(-((N : ℂ) * x * (g 0 / Complex.I ^ N) * Complex.I)) =
      ((N * x : ℝ) : ℂ) * ((g 0 / Complex.I ^ N) * Complex.I) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.mul_I_re] at key
    linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hN0 hx)

lemma classify (f : ℂ → ℂ) (hf : MeromorphicAt f 0) {L M x : ℝ} (hx : x ≠ 0)
    (hL : Profile f 0 L) (hM : Profile f x M) :
    ∃ (a : ℝ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧ SimplePart f a g := by
  rcases h : meromorphicOrderAt f 0 with _ | n
  · refine ⟨0, 0, analyticAt_const, ?_⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h] with z hz
    simp [hz]
  · obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_eq_int_iff hf).1 h
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine ⟨0, fun z => z ^ k * g z, (analyticAt_id.pow k).mul hg, ?_⟩
      filter_upwards [he] with z hz
      simp [hz]
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = -(N : ℤ) := ⟨n.natAbs, by omega⟩
      have hN : 0 < N := by omega
      have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z / z ^ N := by
        filter_upwards [he] with z hz
        rw [hz, sub_zero, zpow_neg, zpow_natCast, smul_eq_mul]; ring
      have hre := lead_re hN hg he' hL
      rcases Nat.lt_or_ge N 2 with h2 | h2
      · obtain rfl : N = 1 := by omega
        have him : (g 0).im = 0 := by
          rw [pow_one, Complex.div_I] at hre
          simpa using hre
        refine ⟨(g 0).re, dslope g 0, ?_, ?_⟩
        · obtain ⟨p, hp⟩ := hg
          exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
        · filter_upwards [he', self_mem_nhdsWithin] with z hz h0
          have hz' : z ≠ 0 := h0
          have hr : (((g 0).re : ℝ) : ℂ) = g 0 := Complex.ext (by simp) (by simp [him])
          rw [hz, hr, dslope_of_ne _ hz', slope_def_field]
          field_simp
          ring
      · exfalso
        have h0 : g 0 / Complex.I ^ N = 0 :=
          Complex.ext hre (lead_im h2 hg he' hx hL hM)
        rcases div_eq_zero_iff.1 h0 with h | h
        · exact hg0 h
        · exact pow_ne_zero _ Complex.I_ne_zero h

end W4e194922

theorem OMA.solution : type_of% @OMA.S_mo_194922_c2.main := by
  refine ⟨fun f hf => ⟨?_, ?_⟩, W4e194922.forward, W4e194922.gamma⟩
  · rintro ⟨⟨L, hL⟩, x, hx, M, hM⟩
    exact W4e194922.classify f hf hx hL hM
  · rintro ⟨a, g, hg, h⟩
    exact ⟨⟨_, W4e194922.forward f g a hg.continuousAt h 0⟩, 1, one_ne_zero,
      _, W4e194922.forward f g a hg.continuousAt h 1⟩
