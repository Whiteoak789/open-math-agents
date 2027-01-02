import OMAStatements.S_mo_371247_c2

open MeasureTheory

private theorem periodic_deriv_eq {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) (x : ℝ) :
    deriv f (x + T) = deriv f x := by
  have h1 : (fun t => f (t + T)) = f := funext hf
  have h2 : deriv (fun t => f (t + T)) x = deriv f (x + T) := deriv_comp_add_const f T x
  rw [h1] at h2
  exact h2.symm

theorem OMA.solution : type_of% @OMA.S_mo_371247_c2.main := by
  refine ⟨fun x y => (0, (x - y) * (2 * Real.pi - (x - y)) / (4 * Real.pi)), ?_, ?_⟩
  · intro y x _
    rfl
  · intro f eigenvalue hf hper heig hlap y
    set u : ℝ → ℝ := deriv f
    set u' : ℝ → ℝ := deriv u
    set b : ℝ → ℝ := fun x => (x - y) * (2 * Real.pi - (x - y)) / (4 * Real.pi)
    set b' : ℝ → ℝ := fun x => (1 / 2 : ℝ) - (x - y) / (2 * Real.pi)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have hf_infty : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hf.of_le (by simp)
    have hf_diff : Differentiable ℝ f := hf_infty.differentiable (by simp)
    have hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := (contDiff_infty_iff_deriv.mp hf_infty).2
    have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by simp)
    have hu'_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u' := (contDiff_infty_iff_deriv.mp hu_cd).2
    have hu'_diff : Differentiable ℝ u' := hu'_cd.differentiable (by simp)
    have hHb : ∀ x, HasDerivAt b (b' x) x := by
      intro x
      have h1 : HasDerivAt (fun t => t - y) 1 x := (hasDerivAt_id x).sub_const y
      have h2 : HasDerivAt (fun t => 2 * Real.pi - (t - y)) (-1) x := by
        simpa [Pi.sub_def] using (hasDerivAt_const x (2 * Real.pi)).sub h1
      have h3 : HasDerivAt (fun t => (t - y) * (2 * Real.pi - (t - y)))
          (1 * (2 * Real.pi - (x - y)) + (x - y) * (-1)) x := h1.mul h2
      have h4 : HasDerivAt b ((1 * (2 * Real.pi - (x - y)) + (x - y) * (-1)) / (4 * Real.pi)) x :=
        h3.div_const (4 * Real.pi)
      convert h4 using 1
      dsimp [b']
      field_simp [hpi_ne]
      ring
    have hHb' : ∀ x, HasDerivAt b' (-1 / (2 * Real.pi)) x := by
      intro x
      have h1 : HasDerivAt (fun t => (t - y) / (2 * Real.pi)) (1 / (2 * Real.pi)) x :=
        ((hasDerivAt_id x).sub_const y).div_const (2 * Real.pi)
      have h2 := (hasDerivAt_const x (1 / 2 : ℝ)).sub h1
      have h3 : (0 : ℝ) - 1 / (2 * Real.pi) = -1 / (2 * Real.pi) := by ring
      rwa [h3] at h2
    set H : ℝ → ℝ := fun x => b x * u' x - b' x * u x - f x / (2 * Real.pi)
    have hH : ∀ x, HasDerivAt H (b x * (-eigenvalue * u x)) x := by
      intro x
      have h_lap : HasDerivAt u' (-eigenvalue * u x) x := by
        have h := (hu'_diff x).hasDerivAt
        have hl := hlap x
        dsimp [OMA.S_mo_371247_c2.laplace] at hl
        have hdu : deriv u' x = -eigenvalue * u x := by linarith
        rwa [hdu] at h
      have hbu' : HasDerivAt (fun t => b t * u' t) (b' x * u' x + b x * (-eigenvalue * u x)) x :=
        (hHb x).mul h_lap
      have hb'u : HasDerivAt (fun t => b' t * u t) ((-1 / (2 * Real.pi)) * u x + b' x * u' x) x :=
        (hHb' x).mul (hu_diff x).hasDerivAt
      have hfpi : HasDerivAt (fun t => f t / (2 * Real.pi)) (u x / (2 * Real.pi)) x :=
        (hf_diff x).hasDerivAt.div_const (2 * Real.pi)
      have h4 := (hbu'.sub hb'u).sub hfpi
      have h5 : (b' x * u' x + b x * (-eigenvalue * u x)) -
          ((-1 / (2 * Real.pi)) * u x + b' x * u' x) - u x / (2 * Real.pi) =
          b x * (-eigenvalue * u x) := by ring
      rwa [h5] at h4
    have hcont : Continuous (fun x => b x * (-eigenvalue * u x)) := by
      have hb_cont : Continuous b := by fun_prop
      exact hb_cont.mul (continuous_const.mul hu_diff.continuous)
    have hint : ∫ x in y..(y + 2 * Real.pi), b x * (-eigenvalue * u x) = H (y + 2 * Real.pi) - H y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH x)
        (hcont.intervalIntegrable y (y + 2 * Real.pi))
    have hH_val : H (y + 2 * Real.pi) - H y = u y := by
      have hb_y : b y = 0 := by simp [b]
      have hb_y2 : b (y + 2 * Real.pi) = 0 := by simp [b]
      have hb'_y : b' y = 1 / 2 := by simp [b']
      have hb'_y2 : b' (y + 2 * Real.pi) = -1 / 2 := by
        simp [b']
        norm_num
      have hu_per : u (y + 2 * Real.pi) = u y := periodic_deriv_eq hper y
      have hf_per : f (y + 2 * Real.pi) = f y := hper y
      dsimp [H]
      rw [hb_y, hb_y2, hb'_y, hb'_y2, hu_per, hf_per]
      ring
    have h_apply : OMA.S_mo_371247_c2.applyKernel
        (fun x y => (0, (x - y) * (2 * Real.pi - (x - y)) / (4 * Real.pi))) u y =
        ∫ x in y..(y + 2 * Real.pi), -b x * u x := by
      dsimp [OMA.S_mo_371247_c2.applyKernel, OMA.S_mo_371247_c2.fiber]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (intervalIntegral.integral_of_le (by linarith)).symm
    rw [h_apply]
    have h_eig : eigenvalue * (∫ x in y..(y + 2 * Real.pi), -b x * u x) = u y := by
      rw [← intervalIntegral.integral_const_mul]
      have h_eq : (fun x => eigenvalue * (-b x * u x)) = (fun x => b x * (-eigenvalue * u x)) := by
        ext x; ring
      rw [h_eq, hint, hH_val]
    have heig_ne : eigenvalue ≠ 0 := heig.ne'
    calc
      ∫ x in y..(y + 2 * Real.pi), -b x * u x
          = eigenvalue⁻¹ * (eigenvalue * ∫ x in y..(y + 2 * Real.pi), -b x * u x) := by
            field_simp [heig_ne]
      _ = eigenvalue⁻¹ * u y := by rw [h_eig]
