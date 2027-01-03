import OMAStatements.S_mo_381732_c2
import Mathlib

open OMA.S_mo_381732_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_381732_c2.main := by
  intro ε hε
  set t : ℝ := min ε 1 / 4 with ht
  have ht0 : 0 < t := by rw [ht]; have := lt_min hε one_pos; linarith
  have ht1 : t ≤ 1 / 4 := by rw [ht]; have := min_le_right ε 1; linarith
  have htε : t ≤ ε / 4 := by rw [ht]; have := min_le_left ε 1; linarith
  refine ⟨![t, -t, -1], ![-t, t, -1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [dot, Fin.sum_univ_three]
  · simp only [dot, Fin.sum_univ_three]
    simp
    nlinarith
  · intro h
    have := congrFun h 0
    simp [proj] at this
    linarith
  · intro h
    have := congrFun h 1
    simp [proj] at this
    linarith
  · simp only [dot, proj, Fin.sum_univ_three]
    simp [ht0.le]
