import OMAStatements.S_mo_505990_c2

/-!
Pointwise identity on the conformally flat Hermitian surface (R / 2pi Z)^4:
f(t) * thetaX(f, t) = deriv f t for all t since f(t) > 0, so the thetaX^2 and
(deriv f)^2 terms cancel and both sides simplify to -2 * deriv (deriv f) x / (f x)^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_505990_c2.main := by
  intro f _ _ hf x
  have hfn : (fun t => f t * OMA.S_mo_505990_c2.thetaX f t) = deriv f := by
    funext t
    exact mul_div_cancel₀ (deriv f t) (hf t).ne'
  simp only [OMA.S_mo_505990_c2.ddCtop, OMA.S_mo_505990_c2.codiffLee]
  rw [hfn]
  simp only [OMA.S_mo_505990_c2.thetaX]
  have hfx : f x ≠ 0 := (hf x).ne'
  field_simp [hfx]
  ring
