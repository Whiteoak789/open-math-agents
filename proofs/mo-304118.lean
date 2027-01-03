import OMAStatements.S_mo_304118
open OMA.S_mo_304118

theorem OMA.solution : type_of% @OMA.S_mo_304118.main := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z => !![z.re, -z.im; z.im, z.re]
      map_zero' := by ext r c; fin_cases r <;> fin_cases c <;> simp
      map_one' := by ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.one_apply]
      map_add' := fun _ _ => by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring
      map_mul' := fun _ _ => by ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  change (J ^ 2 = -1 ∧ _ ∧ ∃ f : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ, Function.Injective f ∧ f Complex.I = J) ∧ _ ∧ _
  refine ⟨⟨by ext r c; fin_cases r <;> fin_cases c <;> norm_num [J, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply],
    fun A => ⟨fun h => by
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2; exact ⟨by linarith, by linarith⟩,
     fun ⟨h1, h2⟩ => by ext r c; fin_cases r <;> fin_cases c <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩,
    ⟨φ, fun _ _ h => Complex.ext (by simpa [φ] using congrArg (· 0 0) h) (by simpa [φ] using congrArg (· 1 0) h), by simp [φ, J]⟩⟩,
    ?_, ?_⟩
  · intro K EndE _ _ _ t i ht; exact ⟨i.injective, fun _ _ h => ht h⟩
  · intro p _ D hp hD
    have hne : (D : ZMod p) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hD
    exact ⟨legendreSym.eq_one_or_neg_one p hne, legendreSym.eq_one_iff p hne⟩
