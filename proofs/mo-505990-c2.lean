import OMAStatements.S_mo_505990_c2
import Mathlib

open OMA.S_mo_505990_c2

theorem OMA.solution : type_of% @OMA.S_mo_505990_c2.main := by
  intro f hf hper hpos x
  have hfun : (fun t : ℝ => f t * (deriv f t / f t)) = deriv f := by
    funext t
    have ht : f t ≠ 0 := ne_of_gt (hpos t)
    field_simp [ht] <;> ring
  have hcod : codiffLee f x = - deriv (deriv f) x / (f x)^2 := by
    simp only [codiffLee, thetaX]
    rw [hfun]
  simp only [ddCtop, thetaX]
  rw [hcod]
  have hx : f x ≠ 0 := ne_of_gt (hpos x)
  field_simp [hx] <;> ring
