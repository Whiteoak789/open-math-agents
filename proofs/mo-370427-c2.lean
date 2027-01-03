import OMAStatements.S_mo_370427_c2
import Mathlib

namespace Aux370427

open OMA.S_mo_370427_c2

lemma evalL_zero (l : List ℤ) : evalL l 0 = l.headD 0 := by
  cases l <;> simp [evalL]

lemma root_bound (l : List ℤ) (x : ℤ) (hx : evalL l x = 0) :
    ∃ k ∈ Finset.Icc (-((l.headD 0).natAbs : ℤ)) ((l.headD 0).natAbs : ℤ), evalL l k = 0 := by
  by_cases h0 : l.headD 0 = 0
  · exact ⟨0, by simp, by rw [evalL_zero, h0]⟩
  · refine ⟨x, ?_, hx⟩
    cases l with
    | nil => simp at h0
    | cons a l' =>
      simp only [List.headD_cons] at h0 ⊢
      simp only [evalL] at hx
      have hdvd : x ∣ a := ⟨-evalL l' x, by linarith⟩
      have hle : |x| ≤ (a.natAbs : ℤ) := by
        have := Int.natAbs_le_of_dvd_ne_zero hdvd h0
        rw [Int.abs_eq_natAbs]
        exact_mod_cast this
      rw [Finset.mem_Icc]
      constructor
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]

end Aux370427

open Aux370427 OMA.S_mo_370427_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_370427_c2.main := by
  intro l
  unfold hasIntRoot
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨_, beq_iff_eq.mp hi⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk, hk0⟩ := root_bound l x hx
    rw [Finset.mem_Icc] at hk
    refine ⟨(k + (l.headD 0).natAbs).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · rw [beq_iff_eq]
      have : ((k + (l.headD 0).natAbs).toNat : ℤ) - (l.headD 0).natAbs = k := by omega
      rw [this, hk0]
