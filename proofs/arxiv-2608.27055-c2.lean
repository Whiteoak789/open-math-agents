import OMAStatements.S_arxiv_2608_27055_c2
import Mathlib

namespace L3KD27055
open OMA.S_arxiv_2608_27055_c2

lemma key (P a β : ℝ) (hP : 0 < P) (ha : 0 < a) (hβ : 0 < β) :
    P * (a ^ ((2 * β + 2) / (2 * β + 1)) * P ^ (1 / (2 * β + 1))) =
      (a * P) ^ ((2 * β + 2) / (2 * β + 1)) := by
  have hα : (2 * β + 1) ≠ 0 := by linarith
  rw [Real.mul_rpow ha.le hP.le]
  have : P ^ ((2 * β + 2) / (2 * β + 1)) = P * P ^ (1 / (2 * β + 1)) := by
    rw [show (2 * β + 2) / (2 * β + 1) = 1 + 1 / (2 * β + 1) by field_simp; ring,
      Real.rpow_add hP, Real.rpow_one]
  rw [this]; ring

end L3KD27055

open OMA.S_arxiv_2608_27055_c2 L3KD27055 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055_c2.main := by
  intro n m cK β hn hm hc hβ
  have hα : (2 * β + 1) ≠ 0 := by linarith
  have hα2 : (2 * β + 2) ≠ 0 := by linarith
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hP : 0 < n * m ^ 2 := by positivity
  have hK := key (n * m ^ 2) cK β hP hc hβ
  have hcP : 0 < cK * (n * m ^ 2) := by positivity
  have e1 : cK * n * m ^ 2 = cK * (n * m ^ 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h_{q♯} = h♯`
    unfold hq hSharp qSharp
    rw [hK, e1, ← Real.rpow_mul hcP.le]
    congr 1
    field_simp
  · rw [qSharp, hK, e1, ← Real.rpow_mul hcP.le]
    congr 1
    field_simp
  · unfold qSharp hSharp
    rw [e1, Real.mul_rpow hc.le hP.le]
    have : cK ^ ((2 * β + 2) / (2 * β + 1)) * (n * m ^ 2) ^ (1 / (2 * β + 1)) *
        (cK ^ (-1 / (2 * β + 1)) * (n * m ^ 2) ^ (-1 / (2 * β + 1))) =
        cK ^ ((2 * β + 2) / (2 * β + 1) + -1 / (2 * β + 1)) *
          (n * m ^ 2) ^ (1 / (2 * β + 1) + -1 / (2 * β + 1)) := by
      rw [Real.rpow_add hc, Real.rpow_add hP]; ring
    rw [this]
    have h1 : (2 * β + 2) / (2 * β + 1) + -1 / (2 * β + 1) = 1 := by field_simp; ring
    have h2 : 1 / (2 * β + 1) + -1 / (2 * β + 1) = 0 := by field_simp; ring
    rw [h1, h2, Real.rpow_one, Real.rpow_zero, mul_one]
  · -- the floor is the balance point of the saturated rate with `1/n`
    set M := mFloor n cK β with hMdef
    have hM : 0 < M := by unfold mFloor at hMdef; rw [hMdef]; positivity
    have hM2 : M ^ 2 = cK ^ (-1 : ℝ) * n ^ (1 / (2 * β)) := by
      rw [hMdef, mFloor, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hn.le]
      congr 2
      · norm_num
      · push_cast; field_simp; ring
    have hXM : cK * n * M ^ 2 = n ^ ((2 * β + 1) / (2 * β)) := by
      rw [hM2]
      have : cK * n * (cK ^ (-1 : ℝ) * n ^ (1 / (2 * β))) =
          (cK * cK ^ (-1 : ℝ)) * (n * n ^ (1 / (2 * β))) := by ring
      rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hc.ne', one_mul]
      rw [show (2 * β + 1) / (2 * β) = 1 + 1 / (2 * β) by field_simp, Real.rpow_add hn,
        Real.rpow_one]
    have hval : (cK * n * M ^ 2) ^ (-2 * β / (2 * β + 1)) = n⁻¹ := by
      rw [hXM, ← Real.rpow_mul hn.le]
      rw [show (2 * β + 1) / (2 * β) * (-2 * β / (2 * β + 1)) = -1 by field_simp,
        Real.rpow_neg_one]
    constructor
    · intro h
      rw [← hval] at h
      have hX : 0 < cK * n * m ^ 2 := by positivity
      have hY : 0 < cK * n * M ^ 2 := by positivity
      have hr : (-2 * β / (2 * β + 1)) ≠ 0 := by
        have : 0 < 2 * β / (2 * β + 1) := by positivity
        rw [neg_mul, neg_div]; linarith
      have h2 := congrArg (fun x => x ^ (-2 * β / (2 * β + 1))⁻¹) h
      simp only [Real.rpow_rpow_inv hX.le hr, Real.rpow_rpow_inv hY.le hr] at h2
      have h3 : m ^ 2 = M ^ 2 := by
        have hcn : cK * n ≠ 0 := by positivity
        have : cK * n * m ^ 2 = cK * n * M ^ 2 := h2
        exact mul_left_cancel₀ hcn this
      exact (pow_left_inj₀ hm.le hM.le two_ne_zero).mp h3
    · intro h
      rw [h]; exact hval
  · -- `q♯ = c_K n^(1/(2β))` at `m = m_floor`
    have hM2 : mFloor n cK β ^ 2 = cK ^ (-1 : ℝ) * n ^ (1 / (2 * β)) := by
      rw [mFloor, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hn.le]
      congr 2
      · norm_num
      · push_cast; field_simp; ring
    unfold qSharp
    rw [hM2]
    have : n * (cK ^ (-1 : ℝ) * n ^ (1 / (2 * β))) = cK ^ (-1 : ℝ) * n ^ ((2 * β + 1) / (2 * β)) := by
      rw [show (2 * β + 1) / (2 * β) = 1 + 1 / (2 * β) by field_simp, Real.rpow_add hn,
        Real.rpow_one]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
      ← Real.rpow_mul hn.le, ← mul_assoc, ← Real.rpow_add hc]
    have hs : (2 * β + 2) / (2 * β + 1) + -1 * (1 / (2 * β + 1)) = 1 := by field_simp; ring
    have ht : (2 * β + 1) / (2 * β) * (1 / (2 * β + 1)) = 1 / (2 * β) := by field_simp
    rw [hs, ht, Real.rpow_one]
  · -- `m*(q♯) = n^(1/(2β)) q♯^(-1/2) = m_floor`
    have hM2 : mFloor n cK β ^ 2 = cK ^ (-1 : ℝ) * n ^ (1 / (2 * β)) := by
      rw [mFloor, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hn.le]
      congr 2
      · norm_num
      · push_cast; field_simp; ring
    have hq : qSharp n (mFloor n cK β) cK β = cK * n ^ (1 / (2 * β)) := by
      unfold qSharp
      rw [hM2]
      have : n * (cK ^ (-1 : ℝ) * n ^ (1 / (2 * β))) =
          cK ^ (-1 : ℝ) * n ^ ((2 * β + 1) / (2 * β)) := by
        rw [show (2 * β + 1) / (2 * β) = 1 + 1 / (2 * β) by field_simp, Real.rpow_add hn,
          Real.rpow_one]; ring
      rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
        ← Real.rpow_mul hn.le, ← mul_assoc, ← Real.rpow_add hc]
      have hs : (2 * β + 2) / (2 * β + 1) + -1 * (1 / (2 * β + 1)) = 1 := by field_simp; ring
      have ht : (2 * β + 1) / (2 * β) * (1 / (2 * β + 1)) = 1 / (2 * β) := by field_simp
      rw [hs, ht, Real.rpow_one]
    rw [hq, Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hn.le, mFloor]
    have : n ^ (1 / (2 * β)) * (cK ^ (-1 / 2 : ℝ) * n ^ (1 / (2 * β) * (-1 / 2))) =
        cK ^ (-1 / 2 : ℝ) * (n ^ (1 / (2 * β)) * n ^ (1 / (2 * β) * (-1 / 2))) := by ring
    rw [this, ← Real.rpow_add hn]
    congr 2
    field_simp
    ring
