import OMAStatements.S_mo_476080
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476080.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : SpecialLinearGroup (Fin 2) ℤ_[2] := ⟨!![2, 1; -1, 0], by simp [det_fin_two]⟩
  let n : SpecialLinearGroup (Fin 2) ℚ_[2] := ⟨!![1, 0; -1 / 2, 1], by simp [det_fin_two]⟩
  let b : SpecialLinearGroup (Fin 2) ℚ_[2] := ⟨!![2, 1; 0, 1 / 2], by simp [det_fin_two]⟩
  obtain ⟨m, ⟨h00, h01, _⟩, c, hc, e⟩ := (h 2 g).1 ⟨n, ⟨by simp [n], by simp [n], by simp [n]⟩, b,
    by show (!![2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 = 0; simp, Subtype.ext <| by
      show (!![2, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.Coe.ringHom = !![1, 0; -1 / 2, 1] * !![2, 1; 0, 1 / 2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> norm_num; exact map_ofNat PadicInt.Coe.ringHom 2⟩
  have e00 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℤ_[2] => M 0 0) e
  simp [g, mul_apply, Fin.sum_univ_two, h00, h01] at e00
  have hd := c.2; rw [det_fin_two, hc, mul_zero, sub_zero, ← e00] at hd
  exact (PadicInt.not_isUnit_iff.2 (show ‖((2 : ℕ) : ℤ_[2])‖ < 1 by rw [PadicInt.norm_p]; norm_num))
    (by exact_mod_cast IsUnit.of_mul_eq_one _ hd)
