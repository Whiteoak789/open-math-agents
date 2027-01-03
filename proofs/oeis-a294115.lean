import OMAStatements.S_oeis_a294115

open PowerSeries OMA.S_oeis_a294115

private noncomputable abbrev sD := PowerSeries.derivative ℚ

private lemma substCC {R : ℚ⟦X⟧} (hR : constantCoeff R = 0) (F : ℚ⟦X⟧) : constantCoeff (F.subst R) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hR), finsum_eq_single _ 0]
  · simp
  · intro d hd; rw [coeff_zero_eq_constantCoeff_apply, map_pow, hR, zero_pow hd]; simp

private lemma logRule (F : ℚ⟦X⟧) (hF : constantCoeff F = 1) : F * sD (logOf F) = sD F := by
  have hsub : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have hgeom : (1 + X : ℚ⟦X⟧) * sD (PowerSeries.log ℚ) = 1 := by
    rw [PowerSeries.deriv_log]; ext (_ | n) <;> simp [add_mul, coeff_succ_X_mul, pow_succ]
  have he := congrArg (fun H : ℚ⟦X⟧ => H.subst (F - 1)) hgeom
  simp only [subst_mul hsub, subst_add hsub, subst_X hsub, show (1 : ℚ⟦X⟧).subst (F - 1) = 1 by rw [← coe_substAlgHom hsub, map_one],
    add_sub_cancel] at he
  rw [logOf_eq, derivative_subst hsub, map_sub, derivative_one, sub_zero, ← mul_assoc, he, one_mul]

private lemma odeUniq {A B P : ℚ⟦X⟧} (hA : sD A = A * P) (hB : sD B = B * P) (hc : constantCoeff A = constantCoeff B) : A = B := by
  ext n; induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hp : coeff n (A * P) = coeff n (B * P) := by
        rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun ij hij => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; rw [ih ij.1 (by omega)]
      have ha := congrArg (coeff n) hA; have hb := congrArg (coeff n) hB
      rw [coeff_derivative, hp] at ha; rw [coeff_derivative] at hb
      exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) (ha.trans hb.symm)

theorem OMA.solution : type_of% @OMA.S_oeis_a294115.main := by
  intro m G R hG hR hinv
  have hGs : constantCoeff G = 1 := by rw [hG]; simp
  have hs : HasSubst R := HasSubst.of_constantCoeff_zero' hR
  have h1s : (1 : ℚ⟦X⟧).subst R = 1 := by rw [← coe_substAlgHom hs, map_one]
  set F : ℚ⟦X⟧ := G.subst R
  have hF : constantCoeff F = 1 := (substCC hR G).trans hGs
  have hlg : logOf F = X := by
    unfold logOf at hinv ⊢; dsimp [F]
    rwa [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp [hGs])) hs, subst_sub hs, h1s] at hinv
  have hFexp : F = PowerSeries.exp ℚ := exp_unique_of_derivative_eq_self (by simpa [hlg] using (logRule F hF).symm) hF
  have hEq : F = 1 + R * F ^ m := by
    have h := congrArg (fun S : ℚ⟦X⟧ => S.subst R) hG
    change F = (1 + X * G ^ m : ℚ⟦X⟧).subst R at h
    rwa [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, h1s] at h
  set a : ℚ := (m : ℚ); set b : ℚ := a - 1
  let Ec (c : ℚ) := rescale c (PowerSeries.exp ℚ)
  have hm : F ^ m = Ec a := hFexp ▸ exp_pow_eq_rescale_exp m
  have hRval : R = Ec (-b) - Ec (-a) := by
    have hd : F - 1 = R * Ec a := by rw [hEq, add_sub_cancel_left, hm]
    have hpos : PowerSeries.exp ℚ * Ec (-a) = Ec (-b) := by
      simpa [Ec, rescale_one, show (1 : ℚ) + -a = -b by dsimp [b]; ring] using exp_mul_exp_eq_exp_add (1 : ℚ) (-a)
    calc R = (R * Ec a) * Ec (-a) := by rw [mul_assoc, show Ec a * Ec (-a) = 1 by simp [Ec, exp_mul_exp_eq_exp_add], mul_one]
      _ = Ec (-b) - Ec (-a) := by rw [← hd, hFexp, sub_mul, one_mul, hpos]
  have hW : weighted (Ec (-b) - Ec (-a)) = logOf (linear a) - logOf (linear b) := by
    have hlog (c : ℚ) : logOf (linear c) = rescale c (PowerSeries.log ℚ) := by
      rw [logOf_eq, linear, add_sub_cancel_left, rescale_eq_subst, smul_eq_C_mul]
    rw [hlog a, hlog b]; ext (_ | n)
    · simp only [weighted, map_sub, coeff_rescale, coeff_log, coeff_mk, if_true, mul_zero, sub_self]
    · simp only [weighted, Ec, coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, map_sub, coeff_rescale,
        coeff_exp, coeff_log, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, neg_pow, neg_pow, pow_succ (-1)]
      have hf : (n.factorial : ℚ) ≠ 0 := by positivity
      field_simp; ring
  have hWcc : constantCoeff (weighted R) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [weighted]
  set U := linear a; set V := linear b; set E := output R
  have hu : constantCoeff U = 1 := by simp [U, linear]
  have hv : constantCoeff V = 1 := by simp [V, linear]
  have hE : sD E = E * (sD (logOf U) - sD (logOf V)) := by
    dsimp [E, output]; rw [derivative_subst (HasSubst.of_constantCoeff_zero' hWcc), derivative_exp, hRval, hW, map_sub]
  refine odeUniq (P := sD (logOf U)) ?_ (logRule U hu).symm ?_
  · change sD (E * V) = _; rw [Derivation.leibniz, hE, ← logRule V hv, smul_eq_mul, smul_eq_mul]; ring
  · change constantCoeff (E * V) = constantCoeff U
    have he : constantCoeff E = 1 := (substCC hWcc _).trans constantCoeff_exp
    simp [he, hv, hu]
