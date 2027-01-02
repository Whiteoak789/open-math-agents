import OMAStatements.S_oeis_a267945
open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a267945.main := by
  intro H k hk
  have hm : (X ^ k + C 2 : ℤ[X]).Monic := monic_X_pow_add_C 2 hk.pos.ne'
  have hE : (X ^ k + C 2 : ℤ[X]).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; omega
    · intro n hn; rw [natDegree_X_pow_add_C] at hn
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C, if_neg (by omega : n ≠ k)]; split_ifs <;> omega
    · have hk0 := hk.pos.ne'
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C,
        if_neg hk0.symm, if_pos rfl]; norm_num
  have hirr : Irreducible (X ^ k + C 2 : ℤ[X]) :=
    hE.irreducible ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2 Int.prime_two)
      hm.isPrimitive (by rw [natDegree_X_pow_add_C]; exact hk.pos)
  refine Set.infinite_of_injOn_mapsTo (f := fun x : ℕ => x ^ k + 2)
    (fun _ _ _ _ h => Nat.pow_left_injective hk.pos.ne' (Nat.add_right_cancel h)) (fun x hx => ?_)
    (H 2 ![X, X ^ k + C 2] (Fin.forall_fin_two.2 ⟨⟨irreducible_X, by simp⟩, ⟨hirr, hm.leadingCoeff ▸ (by decide : (0 : ℤ) < 1)⟩⟩)
      fun p hp => ⟨-1, by simp [Fin.prod_univ_two, hk.neg_one_pow]; exact_mod_cast hp.not_dvd_one⟩)
  refine ⟨?_, x, by simpa using (hx 0).2, rfl⟩
  have h1 := (hx 1).2
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_add, eval_pow, eval_X, eval_C] at h1
  rwa [show (x : ℤ) ^ k + 2 = ((x ^ k + 2 : ℕ) : ℤ) by simp, Int.natAbs_natCast] at h1
