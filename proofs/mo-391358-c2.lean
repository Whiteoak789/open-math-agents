import OMAStatements.S_mo_391358_c2
import Mathlib

/-!
Test the inequality on the indicator of a set of small measure `m`: it would give
`c m^{1/q} ≤ C m^{1/p}`, i.e. `c ≤ C m^{1/p - 1/q}`, which fails as `m → 0`.
-/

open MeasureTheory OMA.S_mo_391358_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_391358_c2.main := by
  intro α _ μ _ hsmall P c hc hP p q C hp hpq hC H
  have hq : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  set δ := 1 / p - 1 / q with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos]; exact one_div_lt_one_div_of_lt hp0 hpq
  set ε := (c / (C + 1)) ^ (1 / δ) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεδ : ε ^ δ = c / (C + 1) := by
    rw [hε, ← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one]
  obtain ⟨s, hs, hpos, hlt⟩ := hsmall ε hε0
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  set m := (μ s).toReal with hm
  have hms : μ s = ENNReal.ofReal m := (ENNReal.ofReal_toReal hfin).symm
  have hm0 : 0 < m := ENNReal.toReal_pos hpos.ne' hfin
  have hmε : m < ε := by
    rw [hms] at hlt; exact (ENNReal.ofReal_lt_ofReal_iff hε0).1 hlt
  have h1 := H (s.indicator fun _ => (1 : ℝ))
  have h2 : eLpNorm (s.indicator fun _ => c) (ENNReal.ofReal q) μ ≤
      eLpNorm (P (s.indicator fun _ => (1 : ℝ))) (ENNReal.ofReal q) μ := by
    refine eLpNorm_mono fun x => ?_
    have := hP s hs x
    have e : s.indicator (fun _ => c) x = c * s.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ s <;> simp [hx]
    have h0 : 0 ≤ c * s.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ s <;> simp [hx, hc.le]
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (h0.trans this)]
    exact this
  have h3 := h2.trans h1
  rw [eLpNorm_indicator_const hs (by simpa using hq) ENNReal.ofReal_ne_top,
    eLpNorm_indicator_const hs (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp0.le, Real.enorm_eq_ofReal hc.le,
    Real.enorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, one_mul, hms,
    ENNReal.ofReal_rpow_of_nonneg hm0.le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hm0.le (by positivity), ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hsplit : m ^ (1 / p) = m ^ δ * m ^ (1 / q) := by
    rw [← Real.rpow_add hm0, hδ]; ring_nf
  rw [hsplit] at h3
  have hq' : 0 < m ^ (1 / q) := Real.rpow_pos_of_pos hm0 _
  have h4 : c ≤ C * m ^ δ := by nlinarith
  have h5 : m ^ δ < ε ^ δ := Real.rpow_lt_rpow hm0.le hmε hδ0
  rw [hεδ] at h5
  have h6 : C * m ^ δ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left h5.le hC
  have h7 : C * (c / (C + 1)) < c := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith
