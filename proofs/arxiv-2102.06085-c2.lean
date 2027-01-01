import OMAStatements.S_arxiv_2102_06085_c2
import Mathlib

namespace WE04A

open MeasureTheory Set

theorem const_of (T : ℝ) (e : ℝ → ℝ) (B : Set ℝ) (hc : ContinuousOn e (Icc 0 T))
    (hB : B.Countable)
    (hd : ∀ t ∈ Icc 0 T \ B, HasDerivWithinAt e 0 (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, e t = e 0 := by
  intro t ht
  have h := integral_eq_of_hasDerivAt_off_countable_of_le e (fun _ => (0 : ℝ)) ht.1 hB
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) ?_ intervalIntegrable_const
  · simp at h
    linarith
  · intro x hx
    have hxI : x ∈ Ioo 0 T := ⟨hx.1.1, lt_of_lt_of_le hx.1.2 ht.2⟩
    have hmem : Icc 0 T ∈ nhds x := Icc_mem_nhds hxI.1 hxI.2
    exact (hd x ⟨Ioo_subset_Icc_self hxI, hx.2⟩).hasDerivAt hmem

theorem null_of (θ : NNReal) (hθ : 0 < θ) (B : Set ℝ) (hB : B.Countable) :
    μH[(θ : ℝ)] B = 0 := by
  apply hausdorffMeasure_of_dimH_lt
  rw [hB.dimH_zero]
  exact_mod_cast hθ

end WE04A

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085_c2.main := by
  intro T θ e B hθ _ hH hB _ hd
  obtain ⟨C, hC⟩ := hH
  exact ⟨WE04A.null_of θ hθ B hB, WE04A.const_of T e B (hC.continuousOn hθ) hB hd⟩
