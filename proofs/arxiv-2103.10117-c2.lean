import OMAStatements.S_arxiv_2103_10117_c2
import Mathlib

namespace W5_10117

open OMA.S_arxiv_2103_10117_c2

theorem jac {R : Type} [Ring R] (e f a b g : R) (he : e * e = e)
    (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b) (hbe : b * e = b)
    (hg : CornerInv f (f + b * a) g) : CornerInv e (e + a * b) (e - a * g * b) := by
  obtain ⟨hfg, hgf, hg1, hg2⟩ := hg
  have k1 : a * b * a * g * b = a * b - a * g * b := by
    have h := congrArg (fun x => a * x * b) hg1
    simp only [add_mul, mul_add, ← mul_assoc, haf] at h
    try rw [hfg] at h
    calc a * b * a * g * b = (a * g * b + a * b * a * g * b) - a * g * b := by abel
      _ = a * b - a * g * b := by rw [h]
  have k2 : a * g * b * a * b = a * b - a * g * b := by
    have h := congrArg (fun x => a * x * b) hg2
    simp only [add_mul, mul_add, ← mul_assoc, haf] at h
    try rw [mul_assoc a g f, hgf] at h
    calc a * g * b * a * b = (a * g * b + a * g * b * a * b) - a * g * b := by abel
      _ = a * b - a * g * b := by rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_sub, he, ← mul_assoc, ← mul_assoc, hea]
  · rw [sub_mul, he, mul_assoc, hbe]
  · calc (e + a * b) * (e - a * g * b)
          = e * e + a * (b * e) - (e * a) * g * b - a * b * a * g * b := by noncomm_ring
      _ = e := by rw [he, hbe, hea, k1]; abel
  · calc (e - a * g * b) * (e + a * b)
          = e * e + (e * a) * b - a * g * (b * e) - a * g * b * a * b := by noncomm_ring
      _ = e := by rw [he, hbe, hea, k2]; abel

end W5_10117

open OMA.S_arxiv_2103_10117_c2 W5_10117 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_10117_c2.main := by
  intro R _ e₁ e₂ v₁₂ v₂₁ h1 h2 ha1 ha2 hb2 hb1
  refine ⟨⟨fun ⟨h, hh⟩ => ⟨_, jac e₂ e₁ v₂₁ v₁₂ h h2 hb2 hb1 ha1 ha2 hh⟩,
    fun ⟨h, hh⟩ => ⟨_, jac e₁ e₂ v₁₂ v₂₁ h h1 ha1 ha2 hb2 hb1 hh⟩⟩, ?_⟩
  intro g hg
  exact jac e₁ e₂ v₁₂ v₂₁ g h1 ha1 ha2 hb2 hb1 hg
