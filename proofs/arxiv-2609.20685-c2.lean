import OMAStatements.S_arxiv_2609_20685_c2
import Mathlib

namespace L3KD20685

open Filter Topology

lemma off (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun ω => (ω ^ 2 - a ^ 2) * (f ω / (ω ^ 2 - b ^ 2))) (𝓝[>] a) (𝓝 0) := by
  have hne : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have hc : ContinuousAt (fun ω => (ω ^ 2 - a ^ 2) * (f ω / (ω ^ 2 - b ^ 2))) a := by
    apply ContinuousAt.mul (by fun_prop)
    exact ContinuousAt.div hf.continuousAt (by fun_prop) hne
  have := hc.tendsto
  simp only [sub_self, zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma on (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun ω => (ω ^ 2 - a ^ 2) * (f ω / (ω ^ 2 - a ^ 2))) (𝓝[>] a) (𝓝 (f a)) := by
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω' : a < ω := hω
  have : ω ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  field_simp

lemma term (N : ℕ) (s : Fin N → ℝ) (i₀ : Fin N) (hs : ∀ i, 0 ≤ s i) (h0 : 0 < s i₀)
    (hlt : ∀ i, i ≠ i₀ → s i < s i₀) (f : ℝ → ℝ) (hf : Continuous f) (i : Fin N) :
    Tendsto (fun ω => (ω ^ 2 - s i₀ ^ 2) * (f ω / (ω ^ 2 - s i ^ 2))) (𝓝[>] s i₀)
      (𝓝 (if i = i₀ then f (s i₀) else 0)) := by
  by_cases h : i = i₀
  · subst h; simpa using on (s i) h0 f hf
  · simpa [h] using off (s i₀) (s i) (hs i) (hlt i h) f hf

end L3KD20685

open Filter Topology L3KD20685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685_c2.main := by
  intro N s u v i₀ hs h0 hlt
  set a := s i₀ with ha
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Fin.pos i₀
    exact_mod_cast this.ne'
  -- rescaled numerator and denominator
  have hA : Tendsto (fun ω : ℝ => ∑ i, (((ω ^ 2 - a ^ 2) * (s i / (ω ^ 2 - s i ^ 2)) : ℝ) : ℂ) *
      inner ℂ (u i) (v i)) (𝓝[>] a) (𝓝 ((a : ℂ) * inner ℂ (u i₀) (v i₀))) := by
    have : ((a : ℂ) * inner ℂ (u i₀) (v i₀)) =
        ∑ i, (((if i = i₀ then (fun _ : ℝ => s i) a else 0 : ℝ)) : ℂ) * inner ℂ (u i) (v i) := by
      rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [hb]) (by simp)]
      simp [ha]
    rw [this]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.mul ?_ tendsto_const_nhds
    exact (Complex.continuous_ofReal.tendsto _).comp
      (term N s i₀ hs h0 hlt (fun _ => s i) continuous_const i)
  have hB : Tendsto (fun ω : ℝ => ∑ i, (ω ^ 2 - a ^ 2) * (ω / (ω ^ 2 - s i ^ 2)))
      (𝓝[>] a) (𝓝 a) := by
    have : a = ∑ i, (if i = i₀ then (fun ω : ℝ => ω) a else 0) := by simp
    conv => rhs; rw [this]
    exact tendsto_finsetSum _ fun i _ => term N s i₀ hs h0 hlt (fun ω => ω) continuous_id i
  have hB' : Tendsto (fun ω : ℝ => (((∑ i, (ω ^ 2 - a ^ 2) * (ω / (ω ^ 2 - s i ^ 2))) : ℝ) : ℂ))
      (𝓝[>] a) (𝓝 (a : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hB
  have hlim := hA.div hB' (by exact_mod_cast h0.ne')
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [mul_div_cancel_left₀ _ ha0] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω' : a < ω := hω
  have hD : ω ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  have hDc : ((ω ^ 2 - a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [Pi.div_apply]
  have e1 : ∑ i, (((ω ^ 2 - a ^ 2) * (s i / (ω ^ 2 - s i ^ 2)) : ℝ) : ℂ) * inner ℂ (u i) (v i) =
      ((ω ^ 2 - a ^ 2 : ℝ) : ℂ) * ∑ i, ((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  have e2 : (((∑ i, (ω ^ 2 - a ^ 2) * (ω / (ω ^ 2 - s i ^ 2))) : ℝ) : ℂ) =
      ((ω ^ 2 - a ^ 2 : ℝ) : ℂ) * (((∑ i, ω / (ω ^ 2 - s i ^ 2)) : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, Complex.ofReal_mul]
  have e3 : ((((N : ℝ)⁻¹ * ∑ i, ω / (ω ^ 2 - s i ^ 2) : ℝ)) : ℂ) =
      (N : ℂ)⁻¹ * (((∑ i, ω / (ω ^ 2 - s i ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [e1, e2, e3, mul_div_mul_left _ _ hDc, mul_div_mul_left _ _ (inv_ne_zero hNc)]
