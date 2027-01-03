import OMAStatements.S_mo_32131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_32131 MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  let p : Prime := ⟨2, Nat.prime_two⟩
  let d : Derivation ℚ Series Series := pderiv ℚ p
  have hd : constantCoeff (d zeta) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (pderiv ℚ p zeta) = 1
    rw [coeff_pderiv]
    change (1 : ℚ) * ((0 : ℕ) + 1) = 1; norm_num
  let D : Derivation ℚ Series Series := (d zeta)⁻¹ • d
  have hD : D zeta = 1 := by
    change ((d zeta)⁻¹ • d) zeta = 1
    rw [Derivation.smul_apply, smul_eq_mul]
    exact MvPowerSeries.inv_mul_cancel _ (by rw [hd]; norm_num)
  have h0 : constantCoeff (zeta - 1) = 0 := by simp [show constantCoeff zeta = 1 from rfl]
  have hs : PowerSeries.HasSubst (zeta - 1) := .of_constantCoeff_zero h0
  let b := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  have hb : b ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two]
    change PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = _
    rw [← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    simpa using PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
  let f : Series := PowerSeries.substAlgHom hs b
  have hfs : f ^ 2 = zeta := by
    rw [← map_pow, hb, map_add, map_one]
    change 1 + PowerSeries.substAlgHom hs PowerSeries.X = zeta
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs]; ring
  refine ⟨D, f, fun k => by rw [Derivation.leibniz_pow, hD, smul_eq_mul, mul_one, nsmul_eq_mul], ?_, hfs, ?_⟩
  · change constantCoeff (PowerSeries.substAlgHom hs b) = 1
    rw [PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
    · simp [b]
    · intro n hn; simp [h0, hn]
  · have hh := congrArg D hfs; rw [Derivation.leibniz_pow, hD] at hh
    simpa [smul_eq_mul, nsmul_eq_mul, mul_assoc] using hh
