import OMAStatements.S_mo_429681_c3

open scoped UpperHalfPlane MatrixGroups Manifold
open OMA.S_mo_429681_c3

namespace OMA.P_mo_429681_c3

/-- the power relation between `f` and `θ` -/
def PowRel (r : ℚ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ,
    if 0 ≤ (2 * r).num then
      f z ^ (2 * r).den = thetaFun z ^ (2 * r).num.toNat
    else
      f z ^ (2 * r).den * thetaFun z ^ (-(2 * r).num).toNat = 1

section formal
open PowerSeries

lemma bs_pow (e : ℚ) (n : ℕ) : PowerSeries.binomialSeries ℚ e ^ n = PowerSeries.binomialSeries ℚ ((n : ℚ) * e) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← binomialSeries_add]; congr 1; push_cast; ring

lemma cc_formalTheta : constantCoeff formalTheta = 1 := by
  simp [formalTheta, ← coeff_zero_eq_constantCoeff_apply]

lemma hasSubst_u : HasSubst (formalTheta - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp [cc_formalTheta])

lemma subst_one_add_X_pow (m : ℕ) :
    ((1 + X : PowerSeries ℚ) ^ m).subst (formalTheta - 1) = formalTheta ^ m := by
  rw [← coe_substAlgHom hasSubst_u, map_pow, map_add, map_one, substAlgHom_X]; ring

lemma formal_exists (r : ℚ) : ∃ B : PowerSeries ℚ, IsFormalThetaPow r B := by
  have hu := hasSubst_u
  refine ⟨(PowerSeries.binomialSeries ℚ (2 * r)).subst (formalTheta - 1), ?_, ?_⟩
  · have h0 : constantCoeff ((PowerSeries.binomialSeries ℚ (2 * r) - 1).subst (formalTheta - 1)) = 0 :=
      constantCoeff_subst_eq_zero
        (by simp only [map_sub, map_one]; exact sub_eq_zero.mpr cc_formalTheta) _ (by simp)
    rw [← coe_substAlgHom hu, map_sub, map_one, map_sub] at h0
    rw [← coe_substAlgHom hu]
    simpa [sub_eq_zero] using h0
  · have hpow : ((PowerSeries.binomialSeries ℚ (2 * r)).subst (formalTheta - 1)) ^ (2 * r).den =
        (PowerSeries.binomialSeries ℚ ((2 * r).num : ℚ)).subst (formalTheta - 1) := by
      rw [← subst_pow hu, bs_pow, mul_comm, Rat.mul_den_eq_num]
    split_ifs with h
    · rw [hpow]
      have : (((2 * r).num : ℤ) : ℚ) = (((2 * r).num.toNat : ℕ) : ℚ) := by
        have := Int.toNat_of_nonneg h
        exact_mod_cast this.symm
      rw [this, binomialSeries_nat, subst_one_add_X_pow]
    · have h2 : ((-(2 * r).num).toNat : ℤ) = -(2 * r).num := Int.toNat_of_nonneg (by omega)
      have h3 : (((2 * r).num : ℤ) : ℚ) + (((-(2 * r).num).toNat : ℕ) : ℚ) = 0 := by
        have := congrArg (Int.cast : ℤ → ℚ) h2
        push_cast at this
        linarith
      rw [hpow, ← subst_one_add_X_pow, ← subst_mul hu, ← binomialSeries_nat (R := ℚ),
        ← binomialSeries_add, h3, binomialSeries_zero, ← coe_substAlgHom hu, map_one]

lemma root_unique {K : Type*} [Field K] [CharZero K] (B C : PowerSeries K)
    (hB : constantCoeff B = 1) (hC : constantCoeff C = 1) (d : ℕ) (hd : d ≠ 0)
    (h : B ^ d = C ^ d) : B = C := by
  have h1 := (Commute.all B C).mul_geom_sum₂ d
  rw [h, sub_self] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact sub_eq_zero.mp h2
  · exfalso
    have := congrArg constantCoeff h2
    simp [map_sum, hB, hC] at this
    exact hd this

lemma formalTheta_ne_zero : formalTheta ≠ 0 := by
  intro h
  have := cc_formalTheta
  rw [h] at this
  simp at this

lemma formal_unique (r : ℚ) (B C : PowerSeries ℚ) (hB : IsFormalThetaPow r B)
    (hC : IsFormalThetaPow r C) : B = C := by
  obtain ⟨hB0, hB⟩ := hB
  obtain ⟨hC0, hC⟩ := hC
  refine root_unique B C hB0 hC0 (2 * r).den (2 * r).den_nz ?_
  split_ifs at hB hC with h
  · rw [hB, hC]
  · exact mul_right_cancel₀ (pow_ne_zero _ formalTheta_ne_zero) (hB.trans hC.symm)

end formal

section thetaNonvanishing

open Complex Real ModularForm SlashInvariantForm Filter
open UpperHalfPlane hiding I

noncomputable def t3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ
noncomputable def t4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
noncomputable def t2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

lemma J_add_one (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  refine tsum_congr fun n => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n ^ 2 = n + 2 * k := by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
    exact ⟨k, by linear_combination hk⟩
  have hk' : (n : ℂ) ^ 2 = n + 2 * k := by exact_mod_cast hk
  have h1 : (π : ℂ) * I * (n : ℂ) ^ 2 = π * I * n + k * (2 * π * I) := by rw [hk']; ring
  simp only [jacobiTheta₂_term]
  rw [show 2 * (π : ℂ) * I * ↑n * z + ↑π * I * ↑n ^ 2 * (τ + 1) =
    (2 * ↑π * I * ↑n * (z + 1 / 2) + ↑π * I * ↑n ^ 2 * τ) + k * (2 * π * I) by
      linear_combination h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma t3_T (τ : ℂ) : t3 (τ + 1) = t4 τ := by simp [t3, t4, J_add_one]

lemma t4_T (τ : ℂ) : t4 (τ + 1) = t3 τ := by
  have := jacobiTheta₂_add_left 0 τ
  unfold t3 t4
  rw [J_add_one]
  norm_num at this ⊢
  exact this

lemma t2_T (τ : ℂ) : t2 (τ + 1) = cexp (π * I / 4) * t2 τ := by
  unfold t2
  rw [J_add_one, show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show (π : ℂ) * I * (τ + 1) / 4 = π * I / 4 + π * I * τ / 4 by ring, Complex.exp_add]
  ring

lemma s_ne_zero {τ : ℂ} (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  simp [hτ]

lemma Jfe (z : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    jacobiTheta₂ (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta₂ z τ := by
  have hs := s_ne_zero hτ
  have he : cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * z ^ 2 / τ + -π * I * z ^ 2 / τ = 0 by ring,
      Complex.exp_zero]
  conv_rhs => rw [jacobiTheta₂_functional_equation z τ]
  calc jacobiTheta₂ (z / τ) (-1 / τ)
      = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
        (cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ)) * jacobiTheta₂ (z / τ) (-1 / τ) := by
        rw [he, mul_one_div_cancel hs]; ring
    _ = _ := by ring

lemma t3_S {τ : ℂ} (hτ : τ ≠ 0) : t3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t3 τ := by
  have := Jfe 0 hτ
  simpa [t3] using this

lemma t4_S {τ : ℂ} (hτ : τ ≠ 0) : t4 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t2 τ := by
  have := Jfe (τ / 2) hτ
  rw [show τ / 2 / τ = 1 / 2 by field_simp, show (π : ℂ) * I * (τ / 2) ^ 2 / τ = π * I * τ / 4 by
    field_simp; ring] at this
  rw [t4, this, t2]; ring

lemma t2_S {τ : ℂ} (hτ : τ ≠ 0) : t2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t4 τ := by
  have := Jfe (1 / 2) hτ
  have he : cexp (π * I * (-1 / τ) / 4) * cexp (π * I * (1 / 2) ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * (-1 / τ) / 4 + π * I * (1 / 2) ^ 2 / τ = 0 by
      field_simp; ring, Complex.exp_zero]
  rw [t2, show -1 / τ / 2 = -(1 / 2 / τ) by ring, jacobiTheta₂_neg_left, this, t4]
  calc _ = (cexp (π * I * (-1 / τ) / 4) * cexp (π * I * (1 / 2) ^ 2 / τ)) *
        ((-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ (1 / 2) τ) := by ring
    _ = _ := by rw [he, one_mul]

lemma s_pow8 (τ : ℂ) : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 8 = τ ^ 4 := by
  have h := Complex.cpow_nat_mul (-I * τ) 8 (1 / 2 : ℂ)
  rw [← h, show ((8 : ℕ) : ℂ) * (1 / 2) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    mul_pow]
  have : (-I) ^ 4 = 1 := by
    rw [neg_pow, Complex.I_pow_four]; norm_num
  rw [this, one_mul]

noncomputable def FF (τ : ℂ) : ℂ := (t2 τ * t3 τ * t4 τ) ^ 8

lemma FF_T (τ : ℂ) : FF (τ + 1) = FF τ := by
  unfold FF
  rw [t2_T, t3_T, t4_T]
  have : cexp (π * I / 4) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; ring
  calc _ = cexp (π * I / 4) ^ 8 * (t2 τ * t3 τ * t4 τ) ^ 8 := by ring
    _ = _ := by rw [this, one_mul]

lemma FF_S {τ : ℂ} (hτ : τ ≠ 0) : FF (-1 / τ) = τ ^ 12 * FF τ := by
  unfold FF
  rw [t2_S hτ, t3_S hτ, t4_S hτ]
  calc _ = (((-I * τ) ^ (1 / 2 : ℂ)) ^ 8) ^ 3 * (t2 τ * t3 τ * t4 τ) ^ 8 := by ring
    _ = _ := by rw [s_pow8]; ring

noncomputable def Fh (z : ℍ) : ℂ := FF z

lemma Fh_T : (Fh ∣[(12 : ℤ)] ModularGroup.T) = Fh := by
  ext z
  have h1 : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by
    rw [modular_T_smul]; simp [UpperHalfPlane.coe_vadd]; ring
  have h2 : denom ModularGroup.T z = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  rw [SL_slash_apply, Fh, h1, h2, FF_T]
  simp [Fh]

lemma Fh_S : (Fh ∣[(12 : ℤ)] ModularGroup.S) = Fh := by
  ext z
  have h1 : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / z := by
    rw [modular_S_smul]; simp [neg_div]
  have h2 : denom ModularGroup.S z = z := ModularGroup.denom_S z
  have hz := z.ne_zero
  rw [SL_slash_apply, Fh, h1, h2, FF_S hz, Fh, zpow_neg]
  have : (z : ℂ) ^ (12 : ℤ) = (z : ℂ) ^ 12 := by norm_cast
  rw [this]
  field_simp

lemma FF_diff {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ FF τ := by
  have h3 : DifferentiableAt ℂ t3 τ := differentiableAt_jacobiTheta₂_snd 0 hτ
  have h4 : DifferentiableAt ℂ t4 τ := differentiableAt_jacobiTheta₂_snd (1 / 2) hτ
  have h2 : DifferentiableAt ℂ t2 τ := by
    have hg : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        ((fun t : ℂ => (t / 2, t)) τ) := (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt
    have hJ : DifferentiableAt ℂ (fun t : ℂ => jacobiTheta₂ (t / 2) t) τ :=
      DifferentiableAt.comp (f := fun t : ℂ => (t / 2, t)) τ hg (by fun_prop)
    unfold t2
    exact (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => cexp (π * I * t / 4)) τ).mul hJ
  unfold FF
  exact ((h2.mul h3).mul h4).pow 8

noncomputable def MM : ℝ := ∑' n : ℤ, rexp (-π * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))

lemma MM_hasSum :
    HasSum (fun n : ℤ => rexp (-π * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))) MM := by
  have : Summable (fun n : ℤ => rexp (-π * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2) * |(n : ℝ)|))) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) zero_lt_one 0
  exact this.hasSum

lemma Jb (z τ : ℂ) (h1 : 1 ≤ τ.im) (hz : |z.im| ≤ τ.im / 2) : ‖jacobiTheta₂ z τ‖ ≤ MM := by
  refine tsum_of_norm_bounded MM_hasSum fun n => ?_
  rw [norm_jacobiTheta₂_term, Real.exp_le_exp]
  have hm : (0 : ℝ) ≤ |(n : ℝ)| ^ 2 - |(n : ℝ)| := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith
  have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
  have h2 : -(|(n : ℝ)| * (τ.im / 2)) ≤ (n : ℝ) * z.im := by
    have h3 : |(n : ℝ) * z.im| ≤ |(n : ℝ)| * (τ.im / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    linarith [neg_abs_le ((n : ℝ) * z.im)]
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) ^ 2 - |(n : ℝ)| ≤ (n : ℝ) ^ 2 * τ.im + 2 * ((n : ℝ) * z.im) := by
    nlinarith [abs_nonneg (n : ℝ)]
  nlinarith

lemma FF_bound (τ : ℂ) (h1 : 1 ≤ τ.im) : ‖FF τ‖ ≤ MM ^ 24 * rexp (-(2 * π) * τ.im) := by
  have h3 : ‖t3 τ‖ ≤ MM := Jb 0 τ h1 (by simp; linarith)
  have hM : 0 ≤ MM := le_trans (norm_nonneg _) h3
  have h4 : ‖t4 τ‖ ≤ MM := Jb _ τ h1 (by simp; linarith)
  have h2 : ‖t2 τ‖ ≤ rexp (-(π * τ.im / 4)) * MM := by
    unfold t2
    rw [norm_mul, Complex.norm_exp]
    have : (↑π * I * τ / 4).re = -(π * τ.im / 4) := by simp; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (Jb _ τ h1 ?_) (Real.exp_pos _).le
    have : (τ / 2).im = τ.im / 2 := by simp
    rw [this, abs_of_nonneg (by linarith)]
  unfold FF
  rw [norm_pow, norm_mul, norm_mul]
  have h5 : ‖t2 τ‖ * ‖t3 τ‖ * ‖t4 τ‖ ≤ rexp (-(π * τ.im / 4)) * MM * MM * MM := by
    gcongr
  calc (‖t2 τ‖ * ‖t3 τ‖ * ‖t4 τ‖) ^ 8 ≤ (rexp (-(π * τ.im / 4)) * MM * MM * MM) ^ 8 :=
        pow_le_pow_left₀ (by positivity) h5 8
    _ = MM ^ 24 * rexp (-(π * τ.im / 4)) ^ 8 := by ring
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma Fh_zero : IsZeroAtImInfty Fh := by
  have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have ha : Tendsto (fun y : ℝ => MM ^ 24 * rexp (-((2 * π) * y))) atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).const_mul (MM ^ 24)
    simpa using h
  refine squeeze_zero_norm' ?_ (ha.comp hi)
  filter_upwards [hi.eventually (eventually_ge_atTop 1)] with z hz
  have := FF_bound z hz
  simpa [Fh] using this

noncomputable def Fcusp : CuspForm 𝒮ℒ 12 where
  toFun := Fh
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z Fh_S Fh_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine .congr (fun z hz ↦ (FF_diff hz).differentiableWithinAt) fun z hz ↦ ?_
    simp [Fh, ofComplex_apply_of_im_pos hz]
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z Fh_S Fh_T]
    exact Fh_zero

lemma theta_ne_large (τ : ℂ) (h : 2 ≤ τ.im) : jacobiTheta τ ≠ 0 := by
  have hb := norm_jacobiTheta_sub_one_le (τ := τ) (by linarith)
  have hpi := Real.pi_gt_three
  have he : rexp (-π * τ.im) ≤ 1 / 7 := by
    have h1 : rexp (-π * τ.im) ≤ rexp (-6) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : (7 : ℝ) ≤ rexp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    have h3 : rexp (-6) = (rexp 6)⁻¹ := Real.exp_neg 6
    have h4 : (rexp 6)⁻¹ ≤ 7⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  have hpos := Real.exp_pos (-π * τ.im)
  have h5 : 2 / (1 - rexp (-π * τ.im)) * rexp (-π * τ.im) ≤ 1 / 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  linarith

lemma FF_point : ∃ τ : ℂ, 0 < τ.im ∧ FF τ ≠ 0 := by
  refine ⟨2 * I, by simp, ?_⟩
  have h3 : t3 (2 * I) ≠ 0 := by
    rw [t3, ← jacobiTheta_eq_jacobiTheta₂]; exact theta_ne_large _ (by simp)
  have h4 : t4 (2 * I) ≠ 0 := by
    rw [← t3_T, t3, ← jacobiTheta_eq_jacobiTheta₂]; exact theta_ne_large _ (by simp)
  have h2 : t2 (2 * I) ≠ 0 := by
    unfold t2
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [show 2 * I / 2 = I by ring]
    have hs := hasSum_jacobiTheta₂_term I (τ := 2 * I) (by simp)
    have ht : ∀ n : ℤ, jacobiTheta₂_term n I (2 * I) =
        ((rexp (-(2 * π * ((n : ℝ) ^ 2 + n))) : ℝ) : ℂ) := by
      intro n
      rw [jacobiTheta₂_term, Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (2 * π * n + 2 * π * n ^ 2 : ℂ) * I_sq
    simp only [ht] at hs
    have hre := Complex.reCLM.hasSum hs
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    have := le_hasSum hre 0 (fun j _ => (Real.exp_pos _).le)
    simp at this
    intro h0
    rw [h0] at this
    simp at this
    linarith
  unfold FF
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero h2 h3) h4)

lemma FF_ne_zero (τ : ℂ) (hτ : 0 < τ.im) : FF τ ≠ 0 := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve Fcusp
  have key : ∀ z : ℍ, c * ModularForm.discriminant z = FF z := by
    intro z
    have := congrArg (fun f : CuspForm 𝒮ℒ 12 => f z) hc
    have h2 : (Fcusp : ℍ → ℂ) z = FF z := rfl
    rw [← h2]
    simpa using this
  obtain ⟨τ₀, h0, hF0⟩ := FF_point
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := key ⟨τ₀, h0⟩
    simp at this
    exact hF0 this.symm
  have h3 : FF τ = c * ModularForm.discriminant ⟨τ, hτ⟩ := (key ⟨τ, hτ⟩).symm
  rw [h3]
  exact mul_ne_zero hc0 (discriminant_ne_zero _)

end thetaNonvanishing

lemma theta_ne_zero (τ : ℂ) (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  have h := FF_ne_zero τ hτ
  rw [jacobiTheta_eq_jacobiTheta₂]
  intro h0
  apply h
  simp [FF, t3, h0]

lemma thetaFun_ne_zero (z : ℍ) : thetaFun z ≠ 0 := by
  apply theta_ne_zero
  simpa using z.im_pos

section analytic
open Complex PowerSeries

def Rep (P : PowerSeries ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => coeff n P * q ^ n) (F q)

lemma Rep.congr {P : PowerSeries ℂ} {F F' : ℂ → ℂ} (h : Rep P F)
    (hF : ∀ q, ‖q‖ < 1 → F q = F' q) : Rep P F' := fun q hq => hF q hq ▸ h q hq

lemma Rep.radius {P : PowerSeries ℂ} {F : ℂ → ℂ} (h : Rep P F) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n P)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt (fun r hr => ?_)
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  have hs := (h ((r : ℝ) : ℂ) (by simpa using hr')).summable
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
  have := hs.tendsto_atTop_zero.norm
  simpa [FormalMultilinearSeries.ofScalars_norm] using this

lemma Rep.normsum {P : PowerSeries ℂ} {F : ℂ → ℂ} (h : Rep P F) (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖coeff n P * q ^ n‖) := by
  have hrad := h.radius
  have h1 : ‖q‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simpa using hq
  have hlt : ((‖q‖₊ : NNReal) : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n P)).radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr h1) hrad
  have := FormalMultilinearSeries.summable_norm_mul_pow _ hlt
  simpa [FormalMultilinearSeries.ofScalars_norm] using this

lemma Rep.mul {P Q : PowerSeries ℂ} {F G : ℂ → ℂ} (hP : Rep P F) (hQ : Rep Q G) :
    Rep (P * Q) (fun q => F q * G q) := by
  intro q hq
  have hf := hP.normsum q hq
  have hg := hQ.normsum q hq
  have e : ∀ n, coeff n (P * Q) * q ^ n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coeff kl.1 P * q ^ kl.1) * (coeff kl.2 Q * q ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [(hP q hq).tsum_eq, (hQ q hq).tsum_eq] at ht
  simp only [e]
  rw [ht]
  exact hs.of_norm.hasSum

lemma Rep.one : Rep 1 (fun _ => 1) := by
  intro q hq
  have := hasSum_single (f := fun n : ℕ => coeff n (1 : PowerSeries ℂ) * q ^ n) 0
    (fun n hn => by simp [coeff_one, hn])
  simpa using this

lemma Rep.pow {P : PowerSeries ℂ} {F : ℂ → ℂ} (hP : Rep P F) (k : ℕ) :
    Rep (P ^ k) (fun q => F q ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Rep.one.congr (fun q _ => (pow_zero _).symm)
  | succ k ih => rw [pow_succ]; exact (ih.mul hP).congr (fun q _ => (pow_succ _ _).symm)

lemma Rep.hasFPS {P : PowerSeries ℂ} {F : ℂ → ℂ} (h : Rep P F) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n P)) 0 1 where
  r_le := h.radius
  r_pos := one_pos
  hasSum := by
    intro y hy
    have hy' : ‖y‖ < 1 := by
      have : y ∈ Metric.ball (0 : ℂ) 1 := by
        rw [← Metric.eball_ofReal, ENNReal.ofReal_one]; exact hy
      exact mem_ball_zero_iff.mp this
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h y hy'

lemma Rep.uniq {P P' : PowerSeries ℂ} {F F' : ℂ → ℂ} (h : Rep P F) (h' : Rep P' F')
    (hF : ∀ q, ‖q‖ < 1 → F q = F' q) : P = P' := by
  have h2 : Rep P' F := h'.congr (fun q hq => (hF q hq).symm)
  have h3 := h.hasFPS.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPS.hasFPowerSeriesAt
  ext n
  have h4 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n fun _ => (1 : ℂ)) h3
  simpa [FormalMultilinearSeries.ofScalars] using h4

lemma Rep.diff {P : PowerSeries ℂ} {F : ℂ → ℂ} (h : Rep P F) :
    DifferentiableOn ℂ F (Metric.ball 0 1) := by
  have := h.hasFPS.differentiableOn
  rwa [← Metric.eball_ofReal, ENNReal.ofReal_one]

noncomputable def ThC : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) formalTheta
noncomputable def Gq (q : ℂ) : ℂ := ∑' n : ℕ, coeff n ThC * q ^ n

lemma coeff_ThC (n : ℕ) : coeff n ThC =
    if n = 0 then 1 else if Nat.sqrt n * Nat.sqrt n = n then 2 else 0 := by
  rw [ThC, coeff_map, formalTheta, coeff_mk]
  split_ifs <;> simp

lemma norm_coeff_ThC (n : ℕ) : ‖coeff n ThC‖ ≤ 2 := by
  rw [coeff_ThC]
  split_ifs <;> norm_num

lemma ThC_ne : ThC ≠ 0 := by
  intro h
  have := coeff_ThC 0
  rw [h] at this
  simp at this

lemma Rep_ThC : Rep ThC Gq := by
  intro q hq
  have hs : Summable (fun n : ℕ => ‖coeff n ThC * q ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_coeff_ThC n) (by positivity)
  exact hs.of_norm.hasSum

lemma norm_q (z : ℍ) : ‖cexp (2 * Real.pi * I * (z : ℂ))‖ < 1 := by
  rw [Complex.norm_exp]
  have : (2 * Real.pi * I * (z : ℂ)).re = -(2 * Real.pi * z.im) := by simp
  rw [this]
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by have := z.im_pos; have := Real.pi_pos; nlinarith)

lemma Gq_exp (z : ℍ) : Gq (cexp (2 * Real.pi * I * (z : ℂ))) = thetaFun z := by
  have hτ : 0 < (2 * (z : ℂ)).im := by simp; exact z.im_pos
  have h1 := hasSum_nat_jacobiTheta hτ
  have e1 : ∀ n : ℕ, cexp (Real.pi * I * ((n : ℂ) + 1) ^ 2 * (2 * z)) =
      cexp (2 * Real.pi * I * (z : ℂ)) ^ ((n + 1) ^ 2) := by
    intro n; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [e1] at h1
  have c1 : ∀ m : ℕ, coeff ((m + 1) ^ 2) ThC = 2 := by
    intro m
    rw [coeff_ThC, if_neg (by positivity), Nat.sqrt_eq', if_pos (by ring)]
  have h1' : HasSum (fun m : ℕ => coeff ((m + 1) ^ 2) ThC *
      cexp (2 * Real.pi * I * (z : ℂ)) ^ ((m + 1) ^ 2)) (jacobiTheta (2 * z) - 1) := by
    simp only [c1]
    have h1m := h1.mul_left 2
    have e2 : (2 : ℂ) * ((jacobiTheta (2 * z) - 1) / 2) = jacobiTheta (2 * z) - 1 := by ring
    rw [e2] at h1m
    exact h1m
  have hz0 : coeff (0 ^ 2) ThC * cexp (2 * Real.pi * I * (z : ℂ)) ^ 0 ^ 2 = 1 := by
    simp [coeff_ThC]
  have h2 : HasSum (fun m : ℕ => coeff (m ^ 2) ThC * cexp (2 * Real.pi * I * (z : ℂ)) ^ (m ^ 2))
      (jacobiTheta (2 * z)) := by
    refine (hasSum_nat_add_iff' (f := fun m : ℕ => coeff (m ^ 2) ThC *
      cexp (2 * Real.pi * I * (z : ℂ)) ^ (m ^ 2)) 1).mp ?_
    rw [Finset.sum_range_one, hz0]
    exact h1'
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective two_ne_zero
  have hf : ∀ n ∉ Set.range (fun m : ℕ => m ^ 2),
      coeff n ThC * cexp (2 * Real.pi * I * (z : ℂ)) ^ n = 0 := by
    intro n hn
    have hn0 : n ≠ 0 := fun h => hn ⟨0, by simp [h]⟩
    have hsq : ¬ Nat.sqrt n * Nat.sqrt n = n := fun h => hn ⟨Nat.sqrt n, by simp only; rw [sq, h]⟩
    rw [coeff_ThC, if_neg hn0, if_neg hsq, zero_mul]
  have h3 : HasSum (fun n : ℕ => coeff n ThC * cexp (2 * Real.pi * I * (z : ℂ)) ^ n)
      (jacobiTheta (2 * z)) := (hinj.hasSum_iff hf).mp h2
  exact h3.tsum_eq

lemma Gq_zero : Gq 0 = 1 := by
  have h := Rep_ThC 0 (by simp)
  have h2 := hasSum_single (f := fun n : ℕ => coeff n ThC * (0 : ℂ) ^ n) 0
    (fun n hn => by simp [hn])
  have := h.unique h2
  simpa [coeff_ThC] using this

lemma Gq_ne (q : ℂ) (hq : ‖q‖ < 1) : Gq q ≠ 0 := by
  by_cases hq0 : q = 0
  · rw [hq0, Gq_zero]; exact one_ne_zero
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
    have hinv := Function.Periodic.qParam_right_inv one_ne_zero hq0
    have e : cexp (2 * Real.pi * I * (Function.Periodic.invQParam 1 q)) = q := by
      have h : Function.Periodic.qParam 1 (Function.Periodic.invQParam 1 q) =
          cexp (2 * Real.pi * I * (Function.Periodic.invQParam 1 q)) := by
        simp [Function.Periodic.qParam]
      rw [← h]
      exact hinv
    have := Gq_exp ⟨Function.Periodic.invQParam 1 q, him⟩
    rw [UpperHalfPlane.coe_mk, e] at this
    rw [this]
    exact thetaFun_ne_zero _

lemma exists_log : ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 1) ∧
    ∀ q ∈ Metric.ball (0 : ℂ) 1, cexp (L q) = Gq q := by
  have hG := Rep_ThC.diff
  have hne : ∀ q ∈ Metric.ball (0 : ℂ) 1, Gq q ≠ 0 :=
    fun q hq => Gq_ne q (mem_ball_zero_iff.mp hq)
  have hg : DifferentiableOn ℂ (fun q => deriv Gq q / Gq q) (Metric.ball 0 1) :=
    (hG.deriv Metric.isOpen_ball).div hG hne
  obtain ⟨L, hL0, hL⟩ := (hg.isExactOn_ball).with_val_at 0 0
  refine ⟨L, hL0, fun q hq => (hL q hq).differentiableAt.differentiableWithinAt, ?_⟩
  have hH : ∀ q ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun q => cexp (-L q) * Gq q) 0 q := by
    intro q hq
    have h1 := ((hL q hq).neg.cexp).mul
      ((hG.differentiableAt (Metric.isOpen_ball.mem_nhds hq)).hasDerivAt)
    have := hne q hq
    have e0 : cexp ((-L) q) * -(deriv Gq q / Gq q) * Gq q + cexp ((-L) q) * deriv Gq q = 0 := by
      rw [mul_assoc, neg_mul, div_mul_cancel₀ _ this]
      ring
    rw [e0] at h1
    exact h1
  have hconst : ∀ q ∈ Metric.ball (0 : ℂ) 1, cexp (-L q) * Gq q = cexp (-L 0) * Gq 0 := by
    intro q hq
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
      (fun x hx => (hH x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hH x hx).deriv) hq (Metric.mem_ball_self one_pos)
  intro q hq
  have h := hconst q hq
  rw [hL0, neg_zero, Complex.exp_zero, Gq_zero, one_mul, Complex.exp_neg] at h
  have hne' := Complex.exp_ne_zero (L q)
  have : Gq q = cexp (L q) := by
    rw [← mul_one (cexp (L q)), ← h, ← mul_assoc, mul_inv_cancel₀ hne', one_mul]
  exact this.symm

lemma exists_F (r : ℚ) : ∃ F : ℂ → ℂ, F 0 = 1 ∧ DifferentiableOn ℂ F (Metric.ball 0 1) ∧
    ∀ q ∈ Metric.ball (0 : ℂ) 1, F q ^ (2 * r).den = Gq q ^ ((2 * r).num : ℤ) := by
  obtain ⟨L, hL0, hLd, hL⟩ := exists_log
  refine ⟨fun q => cexp (((2 * r : ℚ) : ℂ) * L q), by simp [hL0], ?_, ?_⟩
  · exact (hLd.const_mul _).cexp
  · intro q hq
    rw [← hL q hq, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    have h2 := congrArg (Rat.cast : ℚ → ℂ) (Rat.mul_den_eq_num (2 * r))
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h2
    linear_combination (L q) * h2

end analytic

open Complex PowerSeries in
lemma exists_f (r : ℚ) (B : PowerSeries ℚ) (hB : IsFormalThetaPow r B) :
    ∃ f : ℍ → ℂ,
      (∀ z : ℍ, HasSum (fun n : ℕ => ((PowerSeries.coeff n B : ℚ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * (z : ℂ))) (f z)) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ PowRel r f := by
  obtain ⟨F, hF0, hFd, hFpow⟩ := exists_F r
  set C : PowerSeries ℂ := PowerSeries.mk (fun n => iteratedDeriv n F 0 / (n.factorial : ℂ))
    with hC
  have hRC : Rep C F := by
    intro q hq
    have h := Complex.hasSum_taylorSeries_on_ball hFd (mem_ball_zero_iff.mpr hq)
    have e : (fun n : ℕ => coeff n C * q ^ n) =
        fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (q - 0) ^ n • iteratedDeriv n F 0 := by
      funext n
      rw [hC, coeff_mk]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [e]
    exact h
  have hC0 : constantCoeff C = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hC, coeff_mk]
    simp [hF0]
  set BC : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) B with hBC
  have hB0 : constantCoeff BC = 1 := by
    rw [hBC, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hB.1]
    simp
  have hd := (2 * r).den_nz
  have hCB : C = BC := by
    obtain ⟨hb0, hb⟩ := hB
    split_ifs at hb with h
    · have e1 : C ^ (2 * r).den = ThC ^ (2 * r).num.toNat := by
        refine (hRC.pow _).uniq (Rep_ThC.pow _) (fun q hq => ?_)
        show F q ^ (2 * r).den = Gq q ^ (2 * r).num.toNat
        rw [hFpow q (mem_ball_zero_iff.mpr hq)]
        conv_lhs => rw [← Int.toNat_of_nonneg h]
        rw [zpow_natCast]
      have e2 : BC ^ (2 * r).den = ThC ^ (2 * r).num.toNat := by
        rw [hBC, ThC, ← map_pow, hb, map_pow]
      exact root_unique C BC hC0 hB0 _ hd (e1.trans e2.symm)
    · have h2 : ((-(2 * r).num).toNat : ℤ) = -(2 * r).num := Int.toNat_of_nonneg (by omega)
      have e1 : C ^ (2 * r).den * ThC ^ (-(2 * r).num).toNat = 1 := by
        refine ((hRC.pow _).mul (Rep_ThC.pow _)).uniq Rep.one (fun q hq => ?_)
        show F q ^ (2 * r).den * Gq q ^ (-(2 * r).num).toNat = 1
        rw [hFpow q (mem_ball_zero_iff.mpr hq), ← zpow_natCast (Gq q), h2,
          ← zpow_add₀ (Gq_ne q hq)]
        simp
      have e2 : BC ^ (2 * r).den * ThC ^ (-(2 * r).num).toNat = 1 := by
        rw [hBC, ThC, ← map_pow, ← map_pow, ← map_mul, hb, map_one]
      have hT : ThC ^ (-(2 * r).num).toNat ≠ 0 := pow_ne_zero _ ThC_ne
      exact root_unique C BC hC0 hB0 _ hd (mul_right_cancel₀ hT (e1.trans e2.symm))
  have hRB : Rep BC F := hCB ▸ hRC
  refine ⟨fun z => F (cexp (2 * Real.pi * I * (z : ℂ))), ?_, ?_, ?_⟩
  · intro z
    have h := hRB _ (norm_q z)
    have e : (fun n : ℕ => ((PowerSeries.coeff n B : ℚ) : ℂ) *
        cexp (2 * Real.pi * I * n * (z : ℂ))) =
        fun n : ℕ => coeff n BC * cexp (2 * Real.pi * I * (z : ℂ)) ^ n := by
      funext n
      rw [hBC, coeff_map, eq_ratCast, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [e]
    exact h
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => F (cexp (2 * Real.pi * I * w)))
        {w | 0 < w.im} := by
      refine hFd.comp (by fun_prop) (fun w hw => ?_)
      rw [mem_ball_zero_iff]
      exact norm_q ⟨w, hw⟩
    refine hdiff.congr (fun w hw => ?_)
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  · intro z
    have h := hFpow _ (mem_ball_zero_iff.mpr (norm_q z))
    rw [Gq_exp] at h
    have hθ := thetaFun_ne_zero z
    split_ifs with h0
    · show F _ ^ _ = _
      rw [h]
      conv_lhs => rw [← Int.toNat_of_nonneg h0]
      rw [zpow_natCast]
    · have h2 : ((-(2 * r).num).toNat : ℤ) = -(2 * r).num := Int.toNat_of_nonneg (by omega)
      show F _ ^ _ * _ = 1
      rw [h, ← zpow_natCast (thetaFun z), h2, ← zpow_add₀ hθ]
      simp

lemma f_ne_zero (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (z : ℍ) : f z ≠ 0 := by
  have h := hp z
  have hd : (2 * r).den ≠ 0 := (2 * r).den_nz
  intro h0
  rw [h0, zero_pow hd] at h
  split_ifs at h
  · exact pow_ne_zero _ (thetaFun_ne_zero z) h.symm
  · simp at h

section gamma04

open Complex Real ModularForm
open UpperHalfPlane hiding I

noncomputable def Th4 (z : ℍ) : ℂ := thetaFun z ^ 4

lemma slash_iff (γ : SL(2, ℤ)) : Th4 ∣[(2 : ℤ)] γ = Th4 ↔
    ∀ z : ℍ, Th4 (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 2 * Th4 z := by
  have hE : ∀ z : ℍ, (Th4 ∣[(2 : ℤ)] γ) z =
      Th4 (γ • z) * ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ (-(2 : ℤ)) := by
    intro z; rw [SL_slash_apply, ModularGroup.denom_apply]
  have hD : ∀ z : ℍ, ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ≠ 0 := by
    intro z
    have := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    rwa [ModularGroup.denom_apply] at this
  have e2 : ∀ x : ℂ, x ^ (2 : ℤ) = x ^ 2 := fun x => by norm_cast
  constructor
  · intro h z
    have := congrFun h z
    rw [hE, zpow_neg, e2] at this
    rw [← this]
    have := hD z
    field_simp
  · intro h
    ext z
    rw [hE, h z, zpow_neg, e2]
    have := hD z
    field_simp

noncomputable def HH : Subgroup SL(2, ℤ) where
  carrier := {γ | Th4 ∣[(2 : ℤ)] γ = Th4}
  mul_mem' {a b} ha hb := by
    show Th4 ∣[(2 : ℤ)] (a * b) = Th4
    have ha' : Th4 ∣[(2 : ℤ)] a = Th4 := ha
    have hb' : Th4 ∣[(2 : ℤ)] b = Th4 := hb
    rw [SlashAction.slash_mul, ha', hb']
  one_mem' := SlashAction.slash_one _ _
  inv_mem' {a} ha := by
    show Th4 ∣[(2 : ℤ)] a⁻¹ = Th4
    have ha' : Th4 ∣[(2 : ℤ)] a = Th4 := ha
    conv_lhs => rw [← ha']
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

lemma mem_HH (γ : SL(2, ℤ)) : γ ∈ HH ↔
    ∀ z : ℍ, Th4 (γ • z) = ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 2 * Th4 z :=
  slash_iff γ

lemma theta_per (m : ℤ) (τ : ℂ) : jacobiTheta (τ + 2 * m) = jacobiTheta τ := by
  unfold jacobiTheta
  refine tsum_congr fun n => ?_
  rw [show (π : ℂ) * I * (n : ℂ) ^ 2 * (τ + 2 * m) =
    π * I * (n : ℂ) ^ 2 * τ + ((n ^ 2 * m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma coe_smul' (γ : SL(2, ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) =
    ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
  have hco := UpperHalfPlane.coe_specialLinearGroup_apply γ z
  simpa using hco

lemma det' (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

lemma c_zero_mem (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) : γ ∈ HH := by
  rw [mem_HH]
  intro z
  have hdet := det' γ
  rw [hc, mul_zero, sub_zero] at hdet
  have hco := coe_smul' γ z
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hco' : ((γ • z : ℍ) : ℂ) = z + (γ 0 1 : ℂ) := by
      rw [hco, hc, ha, hd]; push_cast; ring
    simp only [Th4, thetaFun, hco', hc, hd]
    rw [show 2 * ((z : ℂ) + (γ 0 1 : ℂ)) = 2 * z + 2 * ((γ 0 1 : ℤ) : ℂ) by ring, theta_per]
    push_cast; ring
  · have hco' : ((γ • z : ℍ) : ℂ) = z + ((-(γ 0 1) : ℤ) : ℂ) := by
      rw [hco, hc, ha, hd]; push_cast; ring
    simp only [Th4, thetaFun, hco', hc, hd]
    rw [show 2 * ((z : ℂ) + ((-(γ 0 1) : ℤ) : ℂ)) = 2 * z + 2 * ((-(γ 0 1) : ℤ) : ℂ) by ring,
      theta_per]
    push_cast; ring

def Tn (n : ℤ) : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩
def Um (m : ℤ) : SL(2, ℤ) := ⟨!![1, 0; 4 * m, 1], by simp [Matrix.det_fin_two]⟩

lemma s_pow4 (τ : ℂ) : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = -τ ^ 2 := by
  have h := Complex.cpow_nat_mul (-I * τ) 4 (1 / 2 : ℂ)
  rw [← h, show ((4 : ℕ) : ℂ) * (1 / 2) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    mul_pow, neg_sq, Complex.I_sq]
  ring

lemma Um_mem (m : ℤ) : Um m ∈ HH := by
  rw [mem_HH]
  intro z
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have e10 : ((Um m) 1 0 : ℤ) = 4 * m := by simp [Um]
  have e11 : ((Um m) 1 1 : ℤ) = 1 := by simp [Um]
  have e00 : ((Um m) 0 0 : ℤ) = 1 := by simp [Um]
  have e01 : ((Um m) 0 1 : ℤ) = 0 := by simp [Um]
  have hD : (((4 * m : ℤ) : ℂ) * (z : ℂ) + ((1 : ℤ) : ℂ)) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero ((Um m : SL(2, ℤ)) : GL (Fin 2) ℝ) z
    rwa [ModularGroup.denom_apply, e10, e11] at this
  have hco := coe_smul' (Um m) z
  rw [e00, e01, e10, e11] at hco
  push_cast at hD hco
  simp only [Th4, thetaFun, hco, e10, e11]
  push_cast
  set τ : ℂ := 2 * z with hτ
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact mul_ne_zero two_ne_zero hz
  set w : ℂ := -1 / τ + 2 * ((-m : ℤ) : ℂ) with hw
  have hwτ : w * τ = -(4 * m * z + 1) := by
    rw [hw, hτ]; push_cast; field_simp; ring
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hwτ
    exact hD (by linear_combination hwτ)
  have h1 : 2 * ((1 * (z : ℂ) + 0) / (4 * m * z + 1)) = -1 / w := by
    rw [eq_div_iff hw0]
    calc 2 * ((1 * (z : ℂ) + 0) / (4 * m * z + 1)) * w = (2 * z * w) / (4 * m * z + 1) := by ring
      _ = -1 := by rw [div_eq_iff hD]; linear_combination hwτ - w * hτ
  have h2 : t3 (-1 / w) = (-I * w) ^ (1 / 2 : ℂ) * ((-I * τ) ^ (1 / 2 : ℂ) * t3 τ) := by
    rw [t3_S hw0]
    congr 1
    rw [← t3_S hτ0, t3, t3, ← jacobiTheta_eq_jacobiTheta₂, ← jacobiTheta_eq_jacobiTheta₂, hw,
      theta_per]
  rw [h1, jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]
  change t3 (-1 / w) ^ 4 = _ * t3 τ ^ 4
  rw [h2, mul_pow, mul_pow, s_pow4, s_pow4]
  have : (4 * (m : ℂ) * z + 1) ^ 2 = (w * τ) ^ 2 := by rw [hwτ]; ring
  rw [this]; ring

lemma mulT (γ : SL(2, ℤ)) (n : ℤ) :
    (γ * Tn n) 1 0 = γ 1 0 ∧ (γ * Tn n) 1 1 = γ 1 0 * n + γ 1 1 := by
  refine ⟨?_, ?_⟩
  · show ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, n; 0, 1]) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · show ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, n; 0, 1]) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mulU (γ : SL(2, ℤ)) (m : ℤ) :
    (γ * Um m) 1 0 = γ 1 0 + γ 1 1 * (4 * m) ∧ (γ * Um m) 1 1 = γ 1 1 := by
  refine ⟨?_, ?_⟩
  · show ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 4 * m, 1]) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · show ((γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 4 * m, 1]) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma reduce (d c : ℤ) (hc : c ≠ 0) : ∃ n : ℤ, 2 * (d + n * c).natAbs ≤ c.natAbs := by
  have h1 : d % c + c * (d / c) = d := Int.emod_add_mul_ediv d c
  have h2 := Int.emod_nonneg d hc
  have h3 := Int.emod_lt_abs d hc
  rw [Int.abs_eq_natAbs] at h3
  by_cases h : 2 * (d % c) ≤ (c.natAbs : ℤ)
  · refine ⟨-(d / c), ?_⟩
    have : d + -(d / c) * c = d % c := by linarith
    rw [this]
    omega
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine ⟨-(d / c) + 1, ?_⟩
      have : d + (-(d / c) + 1) * c = d % c + c := by linarith
      rw [this]
      omega
    · refine ⟨-(d / c) - 1, ?_⟩
      have : d + (-(d / c) - 1) * c = d % c - c := by linarith
      rw [this]
      omega

lemma gamma04_mem (γ : SL(2, ℤ)) (h4 : (4 : ℤ) ∣ γ 1 0) : γ ∈ HH := by
  induction' hN : (γ 1 0).natAbs using Nat.strong_induction_on with N ih generalizing γ
  by_cases hc : γ 1 0 = 0
  · exact c_zero_mem γ hc
  · obtain ⟨n, hn⟩ := reduce (γ 1 1) (γ 1 0) hc
    obtain ⟨e1, e2⟩ := mulT γ n
    set γ' := γ * Tn n with hγ'
    have hdet := det' γ'
    have hd' : ¬ (2 : ℤ) ∣ γ' 1 1 := by
      rintro ⟨t, ht⟩
      obtain ⟨c0, hc0⟩ := h4
      rw [e1, hc0, ht] at hdet
      have : 2 * (γ' 0 0 * t - 2 * (γ' 0 1 * c0)) = 1 := by linarith
      omega
    have hd0 : γ' 1 1 ≠ 0 := by
      intro h0; rw [h0] at hd'; simp at hd'
    obtain ⟨m, hm⟩ := reduce (γ' 1 0) (4 * γ' 1 1) (by omega)
    obtain ⟨f1, f2⟩ := mulU γ' m
    set γ'' := γ' * Um m with hγ''
    have h4'' : (4 : ℤ) ∣ γ'' 1 0 := by
      rw [f1, e1]
      exact dvd_add h4 (Dvd.intro_left _ (by ring : γ' 1 1 * m * 4 = γ' 1 1 * (4 * m)))
    have hlt : (γ'' 1 0).natAbs < N := by
      have hn' : 2 * (γ' 1 1).natAbs ≤ (γ 1 0).natAbs := by
        rw [e2]; rw [show γ 1 0 * n + γ 1 1 = γ 1 1 + n * γ 1 0 by ring]; exact hn
      have hm' : 2 * (γ'' 1 0).natAbs ≤ 4 * (γ' 1 1).natAbs := by
        rw [f1, show γ' 1 0 + γ' 1 1 * (4 * m) = γ' 1 0 + m * (4 * γ' 1 1) by ring]
        have : (4 * γ' 1 1).natAbs = 4 * (γ' 1 1).natAbs := by
          rw [Int.natAbs_mul]; rfl
        omega
      omega
    have hmem := ih _ hlt γ'' h4'' rfl
    have : γ = γ'' * (Um m)⁻¹ * (Tn n)⁻¹ := by
      rw [hγ'', hγ']; group
    rw [this]
    exact HH.mul_mem (HH.mul_mem hmem (HH.inv_mem (Um_mem m)))
      (HH.inv_mem (c_zero_mem _ (by simp [Tn])))

end gamma04

lemma theta4_inv (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    thetaFun ((γ : SL(2, ℤ)) • z) ^ 4 =
      (((γ : SL(2, ℤ)) 1 0 : ℂ) * (z : ℂ) + ((γ : SL(2, ℤ)) 1 1 : ℂ)) ^ 2 * thetaFun z ^ 4 := by
  have h4 : (4 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 := by
    have := γ.2
    rw [CongruenceSubgroup.Gamma0_mem] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
  exact (mem_HH _).mp (gamma04_mem _ h4) z

section multiplier

lemma D_ne (γ : SL(2, ℤ)) (z : ℍ) : ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ≠ 0 := by
  have := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rwa [ModularGroup.denom_apply] at this

lemma aut_ne (r : ℚ) (γ : SL(2, ℤ)) (z : ℍ) : automorphyFactor r γ z ≠ 0 := by
  unfold automorphyFactor
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => D_ne γ z h.1

lemma rat_key (r : ℚ) : ∃ k : ℕ, r.den = (2 * r).den * k ∧ (2 * r).num * k = 2 * r.num := by
  have hd : ((2 * r).den : ℚ) ≠ 0 := by exact_mod_cast (2 * r).den_nz
  have hq : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have h1 := Rat.num_div_den (2 * r)
  have h2 := Rat.num_div_den r
  rw [div_eq_iff hd] at h1
  rw [div_eq_iff hq] at h2
  have E : (2 * r).num * (r.den : ℤ) = 2 * r.num * ((2 * r).den : ℤ) := by
    have : (((2 * r).num : ℤ) : ℚ) * (r.den : ℚ) = 2 * (r.num : ℚ) * ((2 * r).den : ℚ) := by
      rw [h1, h2]; ring
    exact_mod_cast this
  have En : (2 * r).num.natAbs * r.den = 2 * r.num.natAbs * (2 * r).den := by
    have := congrArg Int.natAbs E
    simpa [Int.natAbs_mul] using this
  have hdvd : (2 * r).den ∣ r.den :=
    Nat.Coprime.dvd_of_dvd_mul_right (2 * r).reduced.symm
      ⟨2 * r.num.natAbs, by rw [mul_comm, En]; ring⟩
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, hk, ?_⟩
  have hd' : ((2 * r).den : ℤ) ≠ 0 := by exact_mod_cast (2 * r).den_nz
  apply mul_left_cancel₀ hd'
  rw [hk] at E
  push_cast at E
  linarith

lemma powrelZ (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (z : ℍ) :
    f z ^ (2 * r).den = thetaFun z ^ ((2 * r).num : ℤ) := by
  have h := hp z
  split_ifs at h with h0
  · rw [h]
    have := Int.toNat_of_nonneg h0
    conv_rhs => rw [← this]
    rw [zpow_natCast]
  · have h2 : ((-(2 * r).num).toNat : ℤ) = -(2 * r).num := Int.toNat_of_nonneg (by omega)
    have h3 : ((2 * r).num : ℤ) = -((-(2 * r).num).toNat : ℤ) := by omega
    rw [h3, zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h

lemma powrelN (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (z : ℍ) :
    f z ^ (2 * r.den) = (thetaFun z ^ 4) ^ (r.num : ℤ) := by
  obtain ⟨k, hk1, hk2⟩ := rat_key r
  have h := powrelZ r f hp z
  rw [hk1, show 2 * ((2 * r).den * k) = (2 * r).den * (2 * k) by ring, pow_mul, h,
    ← zpow_natCast (thetaFun z ^ ((2 * r).num : ℤ)) (2 * k), ← zpow_mul,
    ← zpow_natCast (thetaFun z) 4, ← zpow_mul]
  congr 1
  push_cast
  linarith

lemma jN (r : ℚ) (D : ℂ) : (D ^ (r : ℂ)) ^ (2 * r.den) = D ^ ((2 * r.num : ℤ)) := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_intCast]
  congr 1
  have h2 : (r : ℂ) * (r.den : ℂ) = (r.num : ℂ) := by
    have := congrArg (Rat.cast : ℚ → ℂ) (Rat.mul_den_eq_num r)
    push_cast at this
    exact this
  push_cast
  linear_combination 2 * h2

noncomputable def RR (r : ℚ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  f (γ • z) / (automorphyFactor r γ z * f z)

lemma ratio_pow (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f)
    (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    RR r f (γ : SL(2, ℤ)) z ^ (2 * r.den) = 1 := by
  unfold RR
  rw [div_pow, mul_pow, powrelN r f hp, powrelN r f hp, theta4_inv γ z]
  unfold automorphyFactor
  rw [jN]
  have hD := D_ne (γ : SL(2, ℤ)) z
  have hθ := thetaFun_ne_zero z
  rw [mul_zpow, ← zpow_natCast _ 2, ← zpow_mul]
  have : ((2 : ℕ) : ℤ) * r.num = 2 * r.num := by norm_num
  rw [this]
  exact div_self (mul_ne_zero (zpow_ne_zero _ hD) (zpow_ne_zero _ (pow_ne_zero _ hθ)))

lemma ratio_cont (r : ℚ) (f : ℍ → ℂ) (hc : Continuous f) (hne : ∀ z, f z ≠ 0) (γ : SL(2, ℤ)) :
    Continuous (RR r f γ) := by
  have h1 : Continuous (fun z : ℍ => f (γ • z)) :=
    hc.comp (continuous_const_smul (γ : GL (Fin 2) ℝ))
  have h2 : Continuous (fun z : ℍ => automorphyFactor r γ z) := by
    unfold automorphyFactor
    by_cases hc0 : γ 1 0 = 0
    · simp only [hc0]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact continuous_const
    · refine Continuous.cpow (by fun_prop) continuous_const (fun z => ?_)
      rw [Complex.mem_slitPlane_iff]
      right
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero]
      exact mul_ne_zero (by exact_mod_cast hc0) z.im_ne_zero
  unfold RR
  exact h1.div (h2.mul hc) (fun z => mul_ne_zero (aut_ne r γ z) (hne z))

lemma ratio_const (r : ℚ) (f : ℍ → ℂ) (hc : Continuous f) (hne : ∀ z, f z ≠ 0) (hp : PowRel r f)
    (γ : CongruenceSubgroup.Gamma0 4) (z w : ℍ) :
    RR r f (γ : SL(2, ℤ)) z = RR r f (γ : SL(2, ℤ)) w := by
  have hN : 0 < 2 * r.den := by have := r.den_pos; omega
  have hmaps : Set.MapsTo (RR r f (γ : SL(2, ℤ))) Set.univ
      (↑(Polynomial.nthRootsFinset (2 * r.den) (1 : ℂ)) : Set ℂ) := by
    intro x _
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hN]
    exact ratio_pow r f hp γ x
  exact isPreconnected_univ.constant_of_mapsTo (Finset.finite_toSet _).isDiscrete
    (ratio_cont r f hc hne _).continuousOn hmaps
    (Set.mem_univ _) (Set.mem_univ _)

end multiplier

lemma exists_v (r : ℚ) (f : ℍ → ℂ) (hc : Continuous f) (hne : ∀ z, f z ≠ 0) (hp : PowRel r f) :
    ∃ v : CongruenceSubgroup.Gamma0 4 → ℂ,
      IsMultiplierSystem (CongruenceSubgroup.Gamma0 4) r v ∧
      (∀ (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ),
            f ((γ : SL(2, ℤ)) • z) =
              v γ * automorphyFactor r (γ : SL(2, ℤ)) z * f z) := by
  have ht : ∀ (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ),
      f ((γ : SL(2, ℤ)) • z) =
        RR r f (γ : SL(2, ℤ)) UpperHalfPlane.I * automorphyFactor r (γ : SL(2, ℤ)) z * f z := by
    intro γ z
    rw [← ratio_const r f hc hne hp γ z UpperHalfPlane.I]
    unfold RR
    have h1 := aut_ne r (γ : SL(2, ℤ)) z
    have h2 := hne z
    field_simp
  have hpow : ∀ γ : CongruenceSubgroup.Gamma0 4,
      RR r f (γ : SL(2, ℤ)) UpperHalfPlane.I ^ (2 * r.den) = 1 :=
    fun γ => ratio_pow r f hp γ _
  refine ⟨fun γ => RR r f (γ : SL(2, ℤ)) UpperHalfPlane.I, ⟨?_, hpow, ?_⟩, ht⟩
  · intro γ
    have := congrArg norm (hpow γ)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := r.den_pos; omega)).mp this
  · intro γ₁ γ₂ z
    have h12 := ht (γ₁ * γ₂) z
    have h1 := ht γ₁ ((γ₂ : SL(2, ℤ)) • z)
    have h2 := ht γ₂ z
    have e : ((γ₁ * γ₂ : CongruenceSubgroup.Gamma0 4) : SL(2, ℤ)) • z =
        (γ₁ : SL(2, ℤ)) • ((γ₂ : SL(2, ℤ)) • z) := by
      rw [Subgroup.coe_mul, mul_smul]
    rw [e, h1, h2] at h12
    apply mul_right_cancel₀ (hne z)
    simp only
    rw [← h12]
    ring

section cusps

open Complex Real ModularForm
open UpperHalfPlane hiding I

lemma t2_bound (τ : ℂ) (h1 : 1 ≤ τ.im) : ‖t2 τ‖ ≤ rexp (-(π * τ.im / 4)) * MM := by
  unfold t2
  rw [norm_mul, Complex.norm_exp]
  have : (↑π * I * τ / 4).re = -(π * τ.im / 4) := by simp; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left (Jb _ τ h1 ?_) (Real.exp_pos _).le
  have : (τ / 2).im = τ.im / 2 := by simp
  rw [this, abs_of_nonneg (by linarith)]

lemma zhelp (x y : ℝ) (p : ℤ) : (x ^ (2 * p))⁻¹ * y ^ p = (y * x ^ (-2 : ℤ)) ^ p := by
  rw [mul_zpow, ← zpow_mul, neg_mul, zpow_neg, mul_comm]

lemma normE (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (α : SL(2, ℤ)) (z : ℍ) :
    ‖(automorphyFactor r α z)⁻¹ * f (α • z)‖ ^ (2 * r.den) =
      ‖(Th4 ∣[(2 : ℤ)] α) z‖ ^ (r.num : ℤ) := by
  rw [norm_mul, norm_inv, mul_pow, inv_pow, ← norm_pow, ← norm_pow, powrelN r f hp]
  unfold automorphyFactor
  rw [jN, SL_slash_apply, ModularGroup.denom_apply, norm_zpow, norm_zpow, norm_mul, norm_zpow,
    zhelp]
  rfl

lemma Gs_ne (α : SL(2, ℤ)) (z : ℍ) : (Th4 ∣[(2 : ℤ)] α) z ≠ 0 := by
  rw [SL_slash_apply, ModularGroup.denom_apply]
  exact mul_ne_zero (pow_ne_zero 4 (thetaFun_ne_zero _)) (zpow_ne_zero _ (D_ne α z))

def A0 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

lemma G0_bound (z : ℍ) (hz : 1 ≤ 2 * z.im) :
    ‖(Th4 ∣[(2 : ℤ)] A0) z‖ ≤ MM ^ 4 * rexp (-(2 * π) * z.im) := by
  have e10 : (A0 1 0 : ℤ) = 2 := by simp [A0]
  have e11 : (A0 1 1 : ℤ) = 1 := by simp [A0]
  have e00 : (A0 0 0 : ℤ) = 1 := by simp [A0]
  have e01 : (A0 0 1 : ℤ) = 0 := by simp [A0]
  have hD := D_ne A0 z
  have hco := coe_smul' A0 z
  rw [e10, e11] at hD
  rw [e00, e01, e10, e11] at hco
  push_cast at hD hco
  rw [SL_slash_apply, ModularGroup.denom_apply, e10, e11]
  push_cast
  simp only [Th4, thetaFun, hco]
  have him : (2 * (z : ℂ) + 1).im = 2 * z.im := by simp
  have h1 : 2 * ((1 * (z : ℂ) + 0) / (2 * z + 1)) = -1 / (2 * z + 1) + 1 := by
    field_simp; ring
  rw [h1, jacobiTheta_eq_jacobiTheta₂]
  change ‖t3 (-1 / (2 * (z : ℂ) + 1) + 1) ^ 4 * (2 * (z : ℂ) + 1) ^ (-(2 : ℤ))‖ ≤ _
  rw [t3_T, t4_S hD, mul_pow, s_pow4, norm_mul, norm_mul, norm_neg, norm_zpow, norm_pow, norm_pow]
  have hτn : ‖2 * (z : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  have hb := t2_bound (2 * (z : ℂ) + 1) (by rw [him]; exact hz)
  have h2 : ‖2 * (z : ℂ) + 1‖ ^ 2 * ‖t2 (2 * (z : ℂ) + 1)‖ ^ 4 * ‖2 * (z : ℂ) + 1‖ ^ (-(2 : ℤ)) =
      ‖t2 (2 * (z : ℂ) + 1)‖ ^ 4 := by
    rw [zpow_neg]
    have : ‖2 * (z : ℂ) + 1‖ ^ (2 : ℤ) = ‖2 * (z : ℂ) + 1‖ ^ 2 := by norm_cast
    rw [this]
    field_simp
  rw [h2]
  calc ‖t2 (2 * (z : ℂ) + 1)‖ ^ 4 ≤ (rexp (-(π * (2 * (z : ℂ) + 1).im / 4)) * MM) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 4
    _ = MM ^ 4 * rexp (-(π * (2 * (z : ℂ) + 1).im / 4)) ^ 4 := by ring
    _ = _ := by rw [← Real.exp_nat_mul, him]; congr 2; push_cast; ring

lemma theta_bound4 (τ : ℂ) (hτ : 0 < τ.im) :
    ‖jacobiTheta τ‖ ^ 4 ≤ MM ^ 4 * (1 + 1 / τ.im ^ 2) := by
  have hMM : 0 ≤ MM := le_trans (norm_nonneg _) (Jb 0 (2 * I) (by simp) (by simp))
  have hs1 : Summable (fun n : ℤ => jacobiTheta₂_term n 0 τ) :=
    (summable_jacobiTheta₂_term_iff 0 τ).mpr hτ
  have hg : ∀ n : ℤ, ‖jacobiTheta₂_term n 0 τ‖ = rexp (-π * (n : ℝ) ^ 2 * τ.im) := by
    intro n; rw [norm_jacobiTheta₂_term]; simp
  have hsg : Summable (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * τ.im)) :=
    hs1.norm.congr hg
  have h1 : ‖jacobiTheta₂ 0 τ‖ ≤ ∑' n : ℤ, rexp (-π * (n : ℝ) ^ 2 * τ.im) := by
    calc ‖jacobiTheta₂ 0 τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n 0 τ‖ :=
          norm_tsum_le_tsum_norm hs1.norm
      _ = _ := tsum_congr hg
  have hyim : 0 < (I * (τ.im : ℂ)).im := by simpa using hτ
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n 0 (I * τ.im) =
      ((rexp (-π * (n : ℝ) ^ 2 * τ.im) : ℝ) : ℂ) := by
    intro n
    rw [jacobiTheta₂_term, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * n ^ 2 * τ.im : ℂ) * I_sq
  have hs2 := hasSum_jacobiTheta₂_term 0 hyim
  simp only [hterm] at hs2
  have hs3 := Complex.hasSum_ofReal.mpr hsg.hasSum
  have h2 : jacobiTheta₂ 0 (I * τ.im) =
      ((∑' n : ℤ, rexp (-π * (n : ℝ) ^ 2 * τ.im) : ℝ) : ℂ) := hs2.unique hs3
  have h3 : ‖jacobiTheta₂ 0 τ‖ ≤ ‖jacobiTheta₂ 0 (I * τ.im)‖ := by
    rw [h2, Complex.norm_of_nonneg (tsum_nonneg fun n => (Real.exp_pos _).le)]; exact h1
  have h4 : ‖jacobiTheta₂ 0 (I * τ.im)‖ ^ 4 ≤ MM ^ 4 * (1 + 1 / τ.im ^ 2) := by
    have hM4 := pow_nonneg hMM 4
    rcases le_or_gt 1 τ.im with h | h
    · have hb : ‖jacobiTheta₂ 0 (I * τ.im)‖ ≤ MM :=
        Jb 0 _ (by simpa using h) (by simp; linarith)
      have h5 : 0 ≤ 1 / τ.im ^ 2 := by positivity
      calc _ ≤ MM ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb 4
        _ ≤ _ := by nlinarith
    · have hy0 : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      have hne : I / (τ.im : ℂ) ≠ 0 := div_ne_zero I_ne_zero hy0
      have e : -1 / (I / (τ.im : ℂ)) = I * τ.im := by
        rw [div_div_eq_mul_div, div_eq_iff I_ne_zero]
        linear_combination -(τ.im : ℂ) * I_sq
      have hS := t3_S hne
      rw [e] at hS
      have him : (I / (τ.im : ℂ)).im = 1 / τ.im := by
        rw [show I / (τ.im : ℂ) = ((1 / τ.im : ℝ) : ℂ) * I by push_cast; ring]; simp
      have hone : 1 ≤ 1 / τ.im := (one_le_div hτ).mpr h.le
      have hb : ‖t3 (I / τ.im)‖ ≤ MM := Jb 0 _ (by rw [him]; exact hone)
        (by rw [him, Complex.zero_im, abs_zero]; positivity)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) hb 4
      change ‖t3 (I * τ.im)‖ ^ 4 ≤ _
      rw [hS, norm_mul, mul_pow, ← norm_pow, s_pow4, norm_neg, norm_pow, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, one_div_pow]
      calc 1 / τ.im ^ 2 * ‖t3 (I / τ.im)‖ ^ 4 ≤ 1 / τ.im ^ 2 * MM ^ 4 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := by rw [mul_add, mul_one, mul_comm]; linarith
  rw [jacobiTheta_eq_jacobiTheta₂]
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 4).trans h4

lemma Gs_per (α : SL(2, ℤ)) (k : ℤ) :
    (Th4 ∣[(2 : ℤ)] α) ∣[(2 : ℤ)] Tn (4 * k) = Th4 ∣[(2 : ℤ)] α := by
  have hent : (α * Tn (4 * k) * α⁻¹) 1 0 = 4 * (-(α 1 0) ^ 2 * k) := by
    show ((α : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 4 * k; 0, 1] *
      ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hγ : α * Tn (4 * k) * α⁻¹ ∈ HH := gamma04_mem _ (by rw [hent]; exact Dvd.intro _ rfl)
  have hγ' : Th4 ∣[(2 : ℤ)] (α * Tn (4 * k) * α⁻¹) = Th4 := hγ
  have e : α * Tn (4 * k) = (α * Tn (4 * k) * α⁻¹) * α := by group
  rw [← SlashAction.slash_mul, e, SlashAction.slash_mul, hγ']

lemma per_point (α : SL(2, ℤ)) (k : ℤ) (z : ℍ) :
    (Th4 ∣[(2 : ℤ)] α) (Tn (4 * k) • z) = (Th4 ∣[(2 : ℤ)] α) z := by
  have h := congrFun (Gs_per α k) z
  have e10 : (Tn (4 * k) 1 0 : ℤ) = 0 := by simp [Tn]
  have e11 : (Tn (4 * k) 1 1 : ℤ) = 1 := by simp [Tn]
  rw [SL_slash_apply (Th4 ∣[(2 : ℤ)] α) (Tn (4 * k)) z, ModularGroup.denom_apply, e10, e11] at h
  simpa using h

lemma Gs_est (α : SL(2, ℤ)) (z : ℍ) (hy : 1 ≤ z.im) (hx : |z.re| ≤ 2) :
    ‖(Th4 ∣[(2 : ℤ)] α) z‖ ≤ MM ^ 4 *
      (1 + ((2 * |(α 1 0 : ℝ)| + |(α 1 1 : ℝ)|) ^ 2 + (α 1 0 : ℝ) ^ 2)) := by
  have hMM : 0 ≤ MM := le_trans (norm_nonneg _) (Jb 0 (2 * I) (by simp) (by simp))
  have hM4 := pow_nonneg hMM 4
  set c : ℝ := (α 1 0 : ℝ) with hc
  set d : ℝ := (α 1 1 : ℝ) with hd
  set N : ℝ := (c * z.re + d) ^ 2 + (c * z.im) ^ 2 with hN
  set B : ℝ := (2 * |c| + |d|) ^ 2 + c ^ 2 with hB
  have hDn : ‖((α 1 0 : ℂ) * (z : ℂ) + (α 1 1 : ℂ))‖ ^ 2 = N := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [hN, hc, hd]
    ring
  have hN1 : 1 ≤ N := by
    by_cases h0 : α 1 0 = 0
    · have hdet := det' α
      rw [h0, mul_zero, sub_zero] at hdet
      have hc0 : c = 0 := by rw [hc, h0]; simp
      have hd1 : d ^ 2 = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h⟩ | ⟨_, h⟩ <;>
          rw [hd, h] <;> norm_num
      rw [hN, hc0]; simp [hd1]
    · have h1 : (1 : ℝ) ≤ |c| := by rw [hc]; exact_mod_cast Int.one_le_abs h0
      have h2 : 1 ≤ c ^ 2 := by rw [← sq_abs]; nlinarith
      have h3 : 1 ≤ z.im ^ 2 := by nlinarith
      have h4 : (c * z.im) ^ 2 = c ^ 2 * z.im ^ 2 := by ring
      nlinarith [sq_nonneg (c * z.re + d)]
  have hNB : N ≤ B * z.im ^ 2 := by
    have h1 : |c * z.re + d| ≤ 2 * |c| + |d| := by
      calc |c * z.re + d| ≤ |c * z.re| + |d| := abs_add_le _ _
        _ = |c| * |z.re| + |d| := by rw [abs_mul]
        _ ≤ _ := by nlinarith [abs_nonneg c]
    have h2 : (c * z.re + d) ^ 2 ≤ (2 * |c| + |d|) ^ 2 := by
      rw [← sq_abs (c * z.re + d)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : 1 ≤ z.im ^ 2 := by nlinarith
    have h4 : (c * z.im) ^ 2 = c ^ 2 * z.im ^ 2 := by ring
    have h5 : 0 ≤ (2 * |c| + |d|) ^ 2 := sq_nonneg _
    rw [hN, hB, h4]
    nlinarith
  have hNpos : 0 < N := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have him0 := ModularGroup.im_smul_eq_div_normSq α z
  rw [ModularGroup.denom_apply, Complex.normSq_eq_norm_sq, hDn] at him0
  have hτim : (2 * ((α • z : ℍ) : ℂ)).im = 2 * z.im / N := by
    have : (2 * ((α • z : ℍ) : ℂ)).im = 2 * (α • z).im := by simp
    rw [this, him0]; ring
  have hypos : 0 < z.im := z.im_pos
  have hθ := theta_bound4 (2 * ((α • z : ℍ) : ℂ)) (by rw [hτim]; positivity)
  rw [hτim] at hθ
  have e1 : 1 / (2 * z.im / N) ^ 2 = N ^ 2 / (4 * z.im ^ 2) := by field_simp; ring
  rw [e1] at hθ
  rw [SL_slash_apply, ModularGroup.denom_apply, norm_mul, norm_zpow]
  have hzp : ‖((α 1 0 : ℂ) * (z : ℂ) + (α 1 1 : ℂ))‖ ^ (-(2 : ℤ)) = N⁻¹ := by
    rw [zpow_neg]
    have : ‖((α 1 0 : ℂ) * (z : ℂ) + (α 1 1 : ℂ))‖ ^ (2 : ℤ) =
        ‖((α 1 0 : ℂ) * (z : ℂ) + (α 1 1 : ℂ))‖ ^ 2 := by norm_cast
    rw [this, hDn]
  rw [hzp]
  have hT : ‖Th4 (α • z)‖ = ‖jacobiTheta (2 * ((α • z : ℍ) : ℂ))‖ ^ 4 := by
    simp [Th4, thetaFun]
  rw [hT]
  have k1 := mul_le_mul_of_nonneg_right hθ (inv_nonneg.mpr hNpos.le)
  have k2 : (1 + N ^ 2 / (4 * z.im ^ 2)) * N⁻¹ = N⁻¹ + N / (4 * z.im ^ 2) := by
    field_simp
  have k3 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have k4 : N / (4 * z.im ^ 2) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg z.im]
  calc _ ≤ MM ^ 4 * (1 + N ^ 2 / (4 * z.im ^ 2)) * N⁻¹ := k1
    _ = MM ^ 4 * (N⁻¹ + N / (4 * z.im ^ 2)) := by rw [mul_assoc, k2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hM4

lemma Gs_bdd (α : SL(2, ℤ)) : ∃ C : ℝ, ∀ z : ℍ, 1 ≤ z.im → ‖(Th4 ∣[(2 : ℤ)] α) z‖ ≤ C := by
  refine ⟨MM ^ 4 * (1 + ((2 * |(α 1 0 : ℝ)| + |(α 1 1 : ℝ)|) ^ 2 + (α 1 0 : ℝ) ^ 2)),
    fun z hz => ?_⟩
  set k : ℤ := -round (z.re / 4) with hk
  have hco := coe_smul' (Tn (4 * k)) z
  have e10 : (Tn (4 * k) 1 0 : ℤ) = 0 := by simp [Tn]
  have e11 : (Tn (4 * k) 1 1 : ℤ) = 1 := by simp [Tn]
  have e00 : (Tn (4 * k) 0 0 : ℤ) = 1 := by simp [Tn]
  have e01 : (Tn (4 * k) 0 1 : ℤ) = 4 * k := by simp [Tn]
  rw [e00, e01, e10, e11] at hco
  push_cast at hco
  have hco' : ((Tn (4 * k) • z : ℍ) : ℂ) = z + 4 * k := by rw [hco]; ring
  have hre : (Tn (4 * k) • z).re = z.re + 4 * k := by
    have := congrArg Complex.re hco'
    simpa using this
  have him : (Tn (4 * k) • z).im = z.im := by
    have := congrArg Complex.im hco'
    simpa using this
  rw [← per_point α k z]
  refine Gs_est α _ (by rw [him]; exact hz) ?_
  rw [hre, hk]
  push_cast
  have := abs_sub_round (z.re / 4)
  rw [abs_le] at this ⊢
  constructor <;> linarith

end cusps

open ModularForm in
lemma cusp_pos (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (hr : 0 ≤ r) :
    IsBoundedAtAllCusps r f := by
  intro α
  obtain ⟨C, hC⟩ := Gs_bdd α
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hp0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = r.num := ⟨r.num.toNat, Int.toNat_of_nonneg hp0⟩
  refine ⟨(max C 1) ^ n, 1, fun z hz => ?_⟩
  show ‖(automorphyFactor r α z)⁻¹ * f (α • z)‖ ≤ _
  have hE := normE r f hp α z
  rw [← hn, zpow_natCast] at hE
  have hG := hC z hz
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hGn : ‖(Th4 ∣[(2 : ℤ)] α) z‖ ^ n ≤ (max C 1) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (hG.trans (le_max_left _ _)) n
  by_contra hcon
  rw [not_le] at hcon
  have h1 : 1 ≤ ‖(automorphyFactor r α z)⁻¹ * f (α • z)‖ := (one_le_pow₀ hC1).trans hcon.le
  have h2 : ‖(automorphyFactor r α z)⁻¹ * f (α • z)‖ ≤
      ‖(automorphyFactor r α z)⁻¹ * f (α • z)‖ ^ (2 * r.den) :=
    le_self_pow₀ h1 (by have := r.den_pos; omega)
  linarith

open ModularForm in
lemma cusp_neg (r : ℚ) (f : ℍ → ℂ) (hp : PowRel r f) (hr : r < 0) :
    ¬ IsBoundedAtAllCusps r f := by
  intro hb
  have hb0 := hb A0
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hb0
  obtain ⟨M, A, hMA⟩ := hb0
  have hpn : r.num < 0 := Rat.num_neg.mpr hr
  have hMM : 0 ≤ MM := le_trans (norm_nonneg _) (Jb 0 (2 * Complex.I) (by simp) (by simp))
  have hM2 : 0 ≤ M ^ (2 * r.den) := by rw [pow_mul]; positivity
  set u : ℝ := MM ^ 4 with hu
  have hu0 : 0 ≤ u := by positivity
  set K : ℝ := M ^ (2 * r.den) * u with hK
  have hK0 : 0 ≤ K := by positivity
  set y : ℝ := max A 1 + K + u + 1 with hy
  have hyA : A ≤ y := by have := le_max_left A 1; linarith
  have hy1 : 1 ≤ y := by have := le_max_right A 1; linarith
  have hyK : K + 1 ≤ y + 1 := by have := le_max_right A 1; linarith
  have hyu : u + 1 ≤ y + 1 := by have := le_max_right A 1; linarith
  have hzpos : 0 < (Complex.I * (y : ℂ)).im := by simp; linarith
  set z : ℍ := ⟨Complex.I * y, hzpos⟩ with hz
  have hzim : z.im = y := by
    show (Complex.I * (y : ℂ)).im = y
    simp
  have hE : ‖(automorphyFactor r A0 z)⁻¹ * f (A0 • z)‖ ≤ M := hMA z (by rw [hzim]; exact hyA)
  have hE2 := pow_le_pow_left₀ (norm_nonneg _) hE (2 * r.den)
  rw [normE r f hp] at hE2
  have hG := G0_bound z (by rw [hzim]; linarith)
  rw [hzim] at hG
  have hGpos : 0 < ‖(Th4 ∣[(2 : ℤ)] A0) z‖ := norm_pos_iff.mpr (Gs_ne A0 z)
  set G : ℝ := ‖(Th4 ∣[(2 : ℤ)] A0) z‖ with hGdef
  set e : ℝ := Real.exp (-(2 * Real.pi) * y) with he
  have he0 : 0 < e := Real.exp_pos _
  have hey : e * (y + 1) ≤ 1 := by
    have h1 := Real.add_one_le_exp (2 * Real.pi * y)
    have h2 : e * Real.exp (2 * Real.pi * y) = 1 := by
      rw [he, ← Real.exp_add, show -(2 * Real.pi) * y + 2 * Real.pi * y = 0 by ring,
        Real.exp_zero]
    have hpi := Real.pi_gt_three
    have h3 : y + 1 ≤ Real.exp (2 * Real.pi * y) := by nlinarith
    calc e * (y + 1) ≤ e * Real.exp (2 * Real.pi * y) := mul_le_mul_of_nonneg_left h3 he0.le
      _ = 1 := h2
  have heK : e * (K + 1) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hyK he0.le) hey
  have heu : e * (u + 1) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hyu he0.le) hey
  have hG1 : G ≤ 1 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -r.num := ⟨(-r.num).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn0 : n ≠ 0 := by omega
  have hprod : G ^ (r.num : ℤ) * G ^ n = 1 := by
    rw [← zpow_natCast G n, ← zpow_add₀ hGpos.ne', hn]
    simp
  have hGn : G ^ n ≤ G := pow_le_of_le_one hGpos.le hG1 hn0
  have hGn0 : 0 ≤ G ^ n := by positivity
  have h1 : (1 : ℝ) ≤ M ^ (2 * r.den) * G := by
    calc (1 : ℝ) = G ^ (r.num : ℤ) * G ^ n := hprod.symm
      _ ≤ M ^ (2 * r.den) * G ^ n := mul_le_mul_of_nonneg_right hE2 hGn0
      _ ≤ M ^ (2 * r.den) * G := mul_le_mul_of_nonneg_left hGn hM2
  have h2 : M ^ (2 * r.den) * G ≤ K * e := by
    rw [hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left hG hM2
  nlinarith

end OMA.P_mo_429681_c3

/-- formal root via the binomial series; θ is nonvanishing since (θ₂θ₃θ₄)^8 is a multiple of Δ;
the multiplier is the (locally constant) ratio; cusps via θ ≪ max(1, y^(-1/2)) and the cusp 1/2. -/
theorem OMA.solution : type_of% @OMA.S_mo_429681_c3.main := by
  intro r
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := OMA.P_mo_429681_c3.formal_exists r
    exact ⟨B, hB, fun C hC => OMA.P_mo_429681_c3.formal_unique r C B hC hB⟩
  · intro B hB
    obtain ⟨f, hs, hd, hp⟩ := OMA.P_mo_429681_c3.exists_f r B hB
    have hne := OMA.P_mo_429681_c3.f_ne_zero r f hp
    obtain ⟨v, hv, ht⟩ := OMA.P_mo_429681_c3.exists_v r f hd.continuous hne hp
    refine ⟨f, v, hs, hd, hne, hp, hv, ht, ?_⟩
    constructor
    · intro h
      by_contra hr
      exact OMA.P_mo_429681_c3.cusp_neg r f hp (not_le.mp hr) h
    · exact OMA.P_mo_429681_c3.cusp_pos r f hp
