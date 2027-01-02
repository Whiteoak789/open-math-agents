import OMAStatements.S_mo_241807_c2

open OMA.S_mo_241807_c2
open scoped TensorProduct

namespace OMA.P_mo_241807_c2

lemma line_rank (I : Type) [Fintype I] : Module.finrank ℂ (DetLine I) = 1 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.choose_self]

lemma perm_scalar (I : Type) [Fintype I] [DecidableEq I] (p : Equiv.Perm I) (z : DetLine I) :
    exteriorPower.map (Fintype.card I) (LinearMap.funLeft ℂ ℂ p) z =
      (↑(Equiv.Perm.sign p) : ℤ) • z := by
  classical
  let e := Fintype.equivFin I
  let b := (Pi.basisFun ℂ I).reindex e
  let w : DetLine I := exteriorPower.ιMulti ℂ (Fintype.card I) b
  have hw : w ≠ 0 := by
    intro h
    have hd := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
    simpa [w, b.det_self] using hd
  have hp : (LinearMap.funLeft ℂ ℂ p) ∘ b = b ∘ e.permCongr p.symm := by
    funext i j
    simp only [b, Function.comp_apply, LinearMap.funLeft_apply, Module.Basis.reindex_apply,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, Pi.basisFun_apply, Pi.single_apply]
    simp only [p.apply_eq_iff_eq_symm_apply]
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (line_rank I) hw z
  have he :
      exteriorPower.map (Fintype.card I) (LinearMap.funLeft ℂ ℂ p) w =
        (↑(Equiv.Perm.sign p) : ℤ) • w := by
    dsimp only [w]
    rw [exteriorPower.map_apply_ιMulti, hp, AlternatingMap.map_perm]
    simp only [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm, Units.smul_def]
  rw [map_smul, he, smul_comm]

lemma swap_scalar (n : ℕ) (z : DetLine (Fin 2 × Fin n)) :
    detSwap n z = (-1 : ℂ) ^ (n * n) • z := by
  classical
  unfold detSwap
  rw [perm_scalar]
  unfold swapComponents
  rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_const,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  rw [← Int.cast_smul_eq_zsmul ℂ]
  simp only [Units.val_pow_eq_pow_val, Units.coe_neg_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [neg_one_pow_congr (by simp [Nat.even_mul] : Even n ↔ Even (n * n))]

end OMA.P_mo_241807_c2

open OMA.P_mo_241807_c2

theorem OMA.solution : type_of% @OMA.S_mo_241807_c2.main := by
  intro n
  let e : DetLine (Fin n) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [line_rank, Module.finrank_self])
  let f : DetLine (Fin 2 × Fin n) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [line_rank, Module.finrank_self])
  let μ := TensorProduct.congr e e ≪≫ₗ TensorProduct.lid ℂ ℂ ≪≫ₗ f.symm
  refine ⟨μ, fun x y => ?_⟩
  rw [swap_scalar]
  have h : μ (x ⊗ₜ[ℂ] y) = μ (y ⊗ₜ[ℂ] x) := by
    simp [μ, smul_eq_mul, mul_comm]
  rw [h]
