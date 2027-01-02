import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
import Mathlib

/-
Problem: NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R2.H2
L2 kinetic energy bound for smooth 1-periodic solutions of the 3D unforced
incompressible Navier-Stokes equations on [0, T).

Proof: differentiate E(t) = \int_{[0,1]^3} ||v(x,t)||^2 dx on (0, T) using
dominated differentiation under the integral sign on compact subintervals.
Using 1-periodicity and Fubini + FTC along each coordinate axis, the integral of
any spatial partial derivative of a C^1 1-periodic scalar function over [0,1]^3
vanishes. Combined with incompressibility div v = 0, both the pressure and
advection integrals vanish while the Laplacian term equals - \int ||grad v||^2 <= 0.
Hence E'(t) <= 0 on (0, T), and continuity on [0, t] yields E(t) <= E(0).
-/

open NavierStokes MeasureTheory Set InnerProductSpace ContDiff EuclideanGeometry Filter
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
open scoped Laplacian Topology InnerProductSpace BigOperators

section NavierStokesEnergyH2

private abbrev unitCube : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private noncomputable abbrev eb (j : Fin 3) : ℝ³ := EuclideanSpace.single j (1 : ℝ)

private lemma vec_eq_sum_eb (w : ℝ³) : w = ∑ j : Fin 3, (w j) • eb j := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [eb, single_coord_eq]

private lemma isOnePeriodic_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ³ → E} (hg_diff : Differentiable ℝ g) (hg_per : IsOnePeriodic g) (v : ℝ³) :
    IsOnePeriodic (fun x => fderiv ℝ g x v) := by
  intro x k
  have hadd : HasFDerivAt (fun y : ℝ³ => y + eb k) (ContinuousLinearMap.id ℝ ℝ³) x :=
    (hasFDerivAt_id x).add_const (eb k)
  have h1 := (hg_diff (x + eb k)).hasFDerivAt.comp x hadd
  rw [ContinuousLinearMap.comp_id,
    show (g ∘ fun y : ℝ³ => y + eb k) = g from funext fun y => hg_per y k] at h1
  exact congrArg (fun L => L v) h1.fderiv.symm

private lemma integral_fderiv_unitCube_eq_zero {g : ℝ³ → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_per : IsOnePeriodic g) (j : Fin 3) :
    (∫ x in unitCube, fderiv ℝ g x (eb j)) = 0 := by
  let ψ₂ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  let ψ₁ : (Fin 3 → ℝ) ≃ᵐ ℝ³ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ³ := ψ₂.trans ψ₁
  have hψ₂ : MeasurePreserving ψ₂ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  have hψ₁ : MeasurePreserving ψ₁ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have he : MeasurePreserving e volume volume := hψ₁.comp hψ₂
  let Q₂ : Set (Fin 2 → ℝ) := {y | ∀ k : Fin 2, y k ∈ Icc (0 : ℝ) 1}
  have hpre : e ⁻¹' unitCube = Icc (0 : ℝ) 1 ×ˢ Q₂ := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, unitCube, Q₂, Set.mem_ofPred_eq, e, ψ₁, ψ₂,
      MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    constructor
    · intro h
      refine ⟨by simpa [Fin.insertNth_apply_same] using h j, fun k => ?_⟩
      simpa [Fin.insertNth_apply_succAbove] using h (j.succAbove k)
    · rintro ⟨ht, hy⟩
      refine j.succAboveCases ?_ ?_
      · simpa [Fin.insertNth_apply_same] using ht
      · intro k
        simpa [Fin.insertNth_apply_succAbove] using hy k
  have hstep : ∀ (y : Fin 2 → ℝ) (t : ℝ), e (t, y) = e (0, y) + t • eb j := by
    intro y t
    ext i
    simp only [e, ψ₁, ψ₂, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eb, single_coord_eq]
    revert i
    refine j.succAboveCases ?_ ?_
    · simp [Fin.insertNth_apply_same]
    · intro k
      have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
      simp [Fin.insertNth_apply_succAbove, hne]
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding (fun x => fderiv ℝ g x (eb j)) unitCube,
    hpre]
  have hfderiv_cont : Continuous (fun x => fderiv ℝ g x (eb j)) :=
    (hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have he_cont : Continuous e := by
    have h1 : Continuous ψ₁ := PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)
    have h2 : Continuous ψ₂ := by
      refine continuous_pi fun i => ?_
      revert i
      refine j.succAboveCases ?_ ?_
      · simpa [ψ₂, Fin.insertNth_apply_same] using continuous_fst
      · intro k
        simpa [ψ₂, Fin.insertNth_apply_succAbove, Function.comp_def] using
          (continuous_apply k).comp continuous_snd
    exact h1.comp h2
  have hQ₂_comp : IsCompact Q₂ := isCompact_pi_infinite fun _ => isCompact_Icc
  have hint : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ g (e p) (eb j))
      (Icc (0 : ℝ) 1 ×ˢ Q₂) :=
    (hfderiv_cont.comp he_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod hQ₂_comp)
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ g (e p) (eb j))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict Q₂)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_prod]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => g (e (s, y))) (fderiv ℝ g (e (t, y)) (eb j)) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ => e (s, y)) (eb j) t := by
      have hfn : (fun s : ℝ => e (s, y)) = fun s => e (0, y) + s • eb j := funext (hstep y)
      rw [hfn]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (eb j)).const_add (e (0, y))
    exact (hg_c1.differentiable one_ne_zero (e (t, y))).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_line : Continuous fun t : ℝ => fderiv ℝ g (e (t, y)) (eb j) :=
    hfderiv_cont.comp (he_cont.comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_line.intervalIntegrable 0 1)]
  rw [hstep y 1, one_smul, hg_per (e (0, y)) j, sub_self]

private lemma divergence_eq_sum (u : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ u x = ∑ j : Fin 3, (fderiv ℝ u x (eb j)) j := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [NavierStokes.divergence, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, b,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, eb]

private lemma inner_gradient_eq_sum (u : ℝ³ → ℝ³) (q : ℝ³ → ℝ) (x : ℝ³) :
    ⟪u x, gradient q x⟫_ℝ = ∑ j : Fin 3, (u x j) * fderiv ℝ q x (eb j) := by
  rw [real_inner_comm, gradient, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  conv_lhs => rw [vec_eq_sum_eb (u x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma inner_advection_eq_sum (u : ℝ³ → ℝ³) (x : ℝ³) :
    ⟪u x, fderiv ℝ u x (u x)⟫_ℝ = ∑ j : Fin 3, (u x j) * ⟪u x, fderiv ℝ u x (eb j)⟫_ℝ := by
  have hux : fderiv ℝ u x (u x) = ∑ j : Fin 3, (u x j) • fderiv ℝ u x (eb j) := by
    conv_lhs => rw [vec_eq_sum_eb (u x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [hux, inner_sum]
  refine Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _

private lemma inner_laplacian_eq_sum {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    ⟪u x, Δ u x⟫_ℝ = ∑ j : Fin 3, ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb j)⟫_ℝ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h11 : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) h11).differentiable one_ne_zero x
  have hclm : HasFDerivAt (fun y => fderiv ℝ u y (eb j))
      ((ContinuousLinearMap.apply ℝ ℝ³ (eb j)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ³ (eb j)).hasFDerivAt.comp x hfd.hasFDerivAt
  rw [hclm.fderiv]
  rfl

private lemma integral_inner_gradient_eq_zero {u : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (hu_per : IsOnePeriodic u) (hq_per : IsOnePeriodic q)
    (hdiv : ∀ x, ∇⬝ u x = 0) :
    (∫ x in unitCube, ⟪u x, gradient q x⟫_ℝ) = 0 := by
  have hpt : ∀ x, ⟪u x, gradient q x⟫_ℝ =
      ∑ j : Fin 3, fderiv ℝ (fun y => q y * u y j) x (eb j) := by
    intro x
    have hsum : (∑ j : Fin 3, fderiv ℝ (fun y => q y * u y j) x (eb j)) =
        (∑ j : Fin 3, fderiv ℝ q x (eb j) * u x j) +
        q x * (∑ j : Fin 3, (fderiv ℝ u x (eb j)) j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hqj : HasFDerivAt q (fderiv ℝ q x) x := (hq.differentiable (by simp) x).hasFDerivAt
      have huj : HasFDerivAt (fun y => u y j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ u x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
          (hu.differentiable (by simp) x).hasFDerivAt
      have hmul := hqj.fun_mul huj
      rw [hmul.fderiv]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      change q x * (fderiv ℝ u x (eb j)) j + u x j * fderiv ℝ q x (eb j) = _
      ring
    rw [hsum, ← divergence_eq_sum u x, hdiv x, mul_zero, add_zero, inner_gradient_eq_sum]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hc1 : ContDiff ℝ 1 (fun y => q y * u y j) :=
      (hq.of_le (by simp)).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hu.of_le (by simp)))
    have hper : IsOnePeriodic (fun y => q y * u y j) := fun x k => by
      simp only [hq_per x k, hu_per x k]
    exact integral_fderiv_unitCube_eq_zero hc1 hper j
  · intro j _
    have hc1 : ContDiff ℝ 1 (fun y => q y * u y j) :=
      (hq.of_le (by simp)).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hu.of_le (by simp)))
    exact ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      cube_compact

private lemma integral_inner_advection_eq_zero {u : ℝ³ → ℝ³}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsOnePeriodic u) (hdiv : ∀ x, ∇⬝ u x = 0) :
    (∫ x in unitCube, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) = 0 := by
  have hnorm_c1 : ContDiff ℝ 1 (fun y => (1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) :=
    contDiff_const.mul ((hu.of_le (by simp)).inner ℝ (hu.of_le (by simp)))
  have hpt : ∀ x, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ =
      ∑ j : Fin 3, fderiv ℝ (fun y => ((1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) * u y j) x (eb j) := by
    intro x
    have hu_d : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
    have hsum : (∑ j : Fin 3, fderiv ℝ (fun y => ((1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) * u y j) x (eb j)) =
        (∑ j : Fin 3, u x j * ⟪u x, fderiv ℝ u x (eb j)⟫_ℝ) +
        ((1 / 2 : ℝ) * ⟪u x, u x⟫_ℝ) * (∑ j : Fin 3, (fderiv ℝ u x (eb j)) j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hhalf : HasFDerivAt (fun y => (1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ)
          (fderiv ℝ (fun y => (1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) x) x :=
        (hnorm_c1.differentiable one_ne_zero x).hasFDerivAt
      have hhalf_val : fderiv ℝ (fun y => (1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) x (eb j) =
          ⟪u x, fderiv ℝ u x (eb j)⟫_ℝ := by
        have h1 := (hu_d.inner ℝ hu_d).const_mul (1 / 2 : ℝ)
        rw [h1.fderiv]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
        rw [real_inner_comm (fderiv ℝ u x (eb j)) (u x)]
        ring
      have huj : HasFDerivAt (fun y => u y j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ u x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hu_d
      have hmul := hhalf.fun_mul huj
      rw [hmul.fderiv]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hhalf_val]
      change ((1 / 2 : ℝ) * ⟪u x, u x⟫_ℝ) * (fderiv ℝ u x (eb j)) j +
        u x j * ⟪u x, fderiv ℝ u x (eb j)⟫_ℝ = _
      ring
    rw [hsum, ← divergence_eq_sum u x, hdiv x, mul_zero, add_zero, inner_advection_eq_sum]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hc1 : ContDiff ℝ 1 (fun y => ((1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) * u y j) :=
      hnorm_c1.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hu.of_le (by simp)))
    have hper : IsOnePeriodic (fun y => ((1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) * u y j) := fun x k => by
      simp only [hu_per x k]
    exact integral_fderiv_unitCube_eq_zero hc1 hper j
  · intro j _
    have hc1 : ContDiff ℝ 1 (fun y => ((1 / 2 : ℝ) * ⟪u y, u y⟫_ℝ) * u y j) :=
      hnorm_c1.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hu.of_le (by simp)))
    exact ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      cube_compact

private lemma integral_inner_laplacian_nonpos {u : ℝ³ → ℝ³}
    (hu : ContDiff ℝ ∞ u) (hu_per : IsOnePeriodic u) :
    (∫ x in unitCube, ⟪u x, Δ u x⟫_ℝ) ≤ 0 := by
  have h11 : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hdj_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => fderiv ℝ u y (eb j)) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ³ (eb j)).contDiff).comp (hu.fderiv_right (m := 1) h11)
  have hpt : ∀ x, ⟪u x, Δ u x⟫_ℝ =
      (∑ j : Fin 3, fderiv ℝ (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) x (eb j)) -
      (∑ j : Fin 3, ‖fderiv ℝ u x (eb j)‖ ^ 2) := by
    intro x
    rw [inner_laplacian_eq_sum hu x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu_d : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
    have hdj_d : HasFDerivAt (fun y => fderiv ℝ u y (eb j))
        (fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x) x :=
      ((hdj_c1 j).differentiable one_ne_zero x).hasFDerivAt
    have hinn := hu_d.inner ℝ hdj_d
    rw [hinn.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    rw [real_inner_self_eq_norm_sq]
    ring
  simp_rw [hpt]
  have hint1 : IntegrableOn
      (fun x => ∑ j : Fin 3, fderiv ℝ (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) x (eb j)) unitCube := by
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    have hc1 : ContDiff ℝ 1 (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) :=
      (hu.of_le (by simp)).inner ℝ (hdj_c1 j)
    exact ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      cube_compact
  have hint2 : IntegrableOn (fun x => ∑ j : Fin 3, ‖fderiv ℝ u x (eb j)‖ ^ 2) unitCube := by
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    exact (((hdj_c1 j).continuous.norm).pow 2).continuousOn.integrableOn_compact cube_compact
  rw [MeasureTheory.integral_sub hint1 hint2]
  have hzero : (∫ x in unitCube,
      ∑ j : Fin 3, fderiv ℝ (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) x (eb j)) = 0 := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hc1 : ContDiff ℝ 1 (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) :=
        (hu.of_le (by simp)).inner ℝ (hdj_c1 j)
      have hper : IsOnePeriodic (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) := fun x k => by
        dsimp only
        have hf : fderiv ℝ u (x + EuclideanSpace.single k 1) (eb j) = fderiv ℝ u x (eb j) :=
          isOnePeriodic_fderiv (hu.differentiable (by simp)) hu_per (eb j) x k
        rw [hu_per x k, hf]
      exact integral_fderiv_unitCube_eq_zero hc1 hper j
    · intro j _
      have hc1 : ContDiff ℝ 1 (fun y => ⟪u y, fderiv ℝ u y (eb j)⟫_ℝ) :=
        (hu.of_le (by simp)).inner ℝ (hdj_c1 j)
      exact ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
        cube_compact
  rw [hzero, zero_sub, neg_nonpos]
  exact MeasureTheory.setIntegral_nonneg cube_compact.measurableSet fun x _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma energy_continuousOn_Icc {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContinuousOn (fun s => ∫ x in unitCube, ‖v x s‖ ^ 2) (Icc 0 t) := by
  have hsub_t : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont_on : ContinuousOn (fun z : ℝ³ × ℝ => ‖v z.1 z.2‖ ^ 2) (unitCube ×ˢ Icc 0 t) :=
    ((hv_smooth.continuousOn.mono (prod_mono (subset_univ _) hsub_t)).norm).pow 2
  obtain ⟨M₀, hM₀⟩ := (cube_compact.prod isCompact_Icc).exists_bound_of_continuousOn hcont_on
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ³ => M₀) ?_ ?_ ?_ ?_
  · intro s hs
    exact (((slice_x_Ico hv_smooth (hsub_t hs)).continuous.norm).pow 2).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem cube_compact.measurableSet] with x hx
    exact hM₀ (x, s) ⟨hx, hs⟩
  · exact continuousOn_const.integrableOn_compact cube_compact
  · filter_upwards [ae_restrict_mem cube_compact.measurableSet] with x _
    exact ((hv_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs => ⟨mem_univ x, hsub_t hs⟩).norm).pow 2

private lemma energy_hasDerivAt_open {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ x in unitCube, ‖v x τ‖ ^ 2)
      (∫ x in unitCube, 2 * ⟪v x s, derivWithin (v x ·) (Ici 0) s⟫_ℝ) s := by
  have hopen : IsOpen (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hsmooth_open : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T) :=
    hv_smooth.mono (prod_mono subset_rfl Ioo_subset_Ico_self)
  let δ : ℝ := min s (T - s) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < s := hs.1
    have h2 : 0 < T - s := sub_pos.mpr hs.2
    positivity
  have hball_sub : Metric.ball s δ ⊆ Icc (s - δ) (s + δ) := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    exact ⟨by linarith, by linarith⟩
  have hIcc_sub : Icc (s - δ) (s + δ) ⊆ Ioo 0 T := fun r hr => by
    have h1 : δ ≤ s / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (T - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hF'_cont : ContinuousOn
      (fun z : ℝ³ × ℝ => 2 * ⟪v z.1 z.2, fderiv ℝ (↿v) z (0, 1)⟫_ℝ)
      (unitCube ×ˢ Icc (s - δ) (s + δ)) := by
    have hsub_prod : unitCube ×ˢ Icc (s - δ) (s + δ) ⊆ univ ×ˢ Ioo 0 T :=
      prod_mono (subset_univ _) hIcc_sub
    have hfd_cont : ContinuousOn (fderiv ℝ (↿v)) (univ ×ˢ Ioo 0 T) := by
      have h1 : ContinuousOn (fderivWithin ℝ (↿v) (univ ×ˢ Ioo 0 T)) (univ ×ˢ Ioo 0 T) :=
        hsmooth_open.continuousOn_fderivWithin hopen.uniqueDiffOn (by simp)
      refine h1.congr fun z hz => (fderivWithin_of_isOpen hopen hz).symm
    have hpair : ContinuousOn (fun z : ℝ³ × ℝ => fderiv ℝ (↿v) z (0, 1))
        (unitCube ×ˢ Icc (s - δ) (s + δ)) :=
      (hfd_cont.mono hsub_prod).clm_apply continuousOn_const
    exact continuousOn_const.mul ((hsmooth_open.continuousOn.mono hsub_prod).inner hpair)
  obtain ⟨M, hM⟩ := (cube_compact.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hdiff_at : ∀ x : ℝ³, ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun τ => v x τ) (fderiv ℝ (↿v) (x, r) (0, 1)) r := by
    intro x r hr
    have hcd : ContDiffAt ℝ ∞ (↿v) (x, r) :=
      hsmooth_open.contDiffAt (hopen.mem_nhds ⟨mem_univ x, hr⟩)
    have hline : HasDerivAt (fun τ : ℝ => (x, τ)) ((0 : ℝ³), (1 : ℝ)) r :=
      (hasDerivAt_const r x).prodMk (hasDerivAt_id r)
    exact (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hline
  have hdiff_sq : ∀ x : ℝ³, ∀ r ∈ Metric.ball s δ,
      HasDerivAt (fun τ => ‖v x τ‖ ^ 2) (2 * ⟪v x r, fderiv ℝ (↿v) (x, r) (0, 1)⟫_ℝ) r := by
    intro x r hr
    have hd := hdiff_at x r (hIcc_sub (hball_sub hr))
    have hsq := hd.inner ℝ hd
    have heq_fn : (fun τ => ‖v x τ‖ ^ 2) = fun τ => ⟪v x τ, v x τ⟫_ℝ :=
      funext fun τ => (real_inner_self_eq_norm_sq (v x τ)).symm
    have hval : ⟪v x r, fderiv ℝ (↿v) (x, r) (0, 1)⟫_ℝ +
        ⟪fderiv ℝ (↿v) (x, r) (0, 1), v x r⟫_ℝ =
        2 * ⟪v x r, fderiv ℝ (↿v) (x, r) (0, 1)⟫_ℝ := by
      rw [real_inner_comm (fderiv ℝ (↿v) (x, r) (0, 1)) (v x r)]
      ring
    rw [heq_fn, ← hval]
    exact hsq
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x => ‖v x τ‖ ^ 2)
    (F' := fun τ x => 2 * ⟪v x τ, fderiv ℝ (↿v) (x, τ) (0, 1)⟫_ℝ)
    (bound := fun _ : ℝ³ => M)
    (μ := volume.restrict unitCube)
    (Metric.ball_mem_nhds s hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ) fun r hr =>
      (((slice_x_Ico hv_smooth (Ioo_subset_Ico_self (hIcc_sub (hball_sub hr)))).continuous.norm).pow
        2).aestronglyMeasurable)
    ((((slice_x_Ico hv_smooth (Ioo_subset_Ico_self hs)).continuous.norm).pow
      2).continuousOn.integrableOn_compact cube_compact)
    ((hF'_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨hx, hball_sub (Metric.mem_ball_self hδ)⟩).aestronglyMeasurable cube_compact.measurableSet)
    (by
      filter_upwards [ae_restrict_mem cube_compact.measurableSet] with x hx r hr
      exact hM (x, r) ⟨hx, hball_sub hr⟩)
    (continuousOn_const.integrableOn_compact cube_compact)
    (Filter.Eventually.of_forall fun x r hr => hdiff_sq x r hr)).2
  have heq_int : (∫ x in unitCube, 2 * ⟪v x s, fderiv ℝ (↿v) (x, s) (0, 1)⟫_ℝ) =
      ∫ x in unitCube, 2 * ⟪v x s, derivWithin (v x ·) (Ici 0) s⟫_ℝ := by
    refine MeasureTheory.setIntegral_congr_fun cube_compact.measurableSet fun x _ => ?_
    have hd := hdiff_at x s hs
    have hdw : derivWithin (v x ·) (Ici 0) s = deriv (v x ·) s :=
      derivWithin_of_mem_nhds (Ici_mem_nhds hs.1)
    rw [hdw, hd.deriv]
  rwa [heq_int] at hmain

private lemma energy_deriv_integral_nonpos {T : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hp_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
    {s : ℝ} (hs_ico : s ∈ Ico 0 T) :
    (∫ x in unitCube, 2 * ⟪v x s, derivWithin (v x ·) (Ici 0) s⟫_ℝ) ≤ 0 := by
  let u : ℝ³ → ℝ³ := (v · s)
  let q : ℝ³ → ℝ := (p · s)
  have hu_sm : ContDiff ℝ ∞ u := slice_x_Ico hv_smooth hs_ico
  have hq_sm : ContDiff ℝ ∞ q := by
    have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿p) (x, s)) univ :=
      hp_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, hs_ico⟩
    exact contDiffOn_univ.mp this
  have hu_per : IsOnePeriodic u := hv_per s hs_ico
  have hq_per : IsOnePeriodic q := hp_per s hs_ico
  have hu_div : ∀ x, ∇⬝ u x = 0 := fun x => hdiv x s hs_ico
  have hpde_pt : ∀ x, ⟪u x, derivWithin (v x ·) (Ici 0) s⟫_ℝ =
      ⟪u x, Δ u x⟫_ℝ - ⟪u x, gradient q x⟫_ℝ - ⟪u x, fderiv ℝ u x (u x)⟫_ℝ := by
    intro x
    have h2 : derivWithin (v x ·) (Ici 0) s = Δ u x - gradient q x - fderiv ℝ u x (u x) :=
      eq_sub_of_add_eq (hpde x s hs_ico)
    rw [h2, inner_sub_right, inner_sub_right]
  have hlap_cont : Continuous (fun x => ⟪u x, Δ u x⟫_ℝ) := by
    have hΔ : Continuous (Δ u) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine continuous_finsetSum Finset.univ fun j _ => ?_
      simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h11 : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      exact (((hu_sm.fderiv_right (m := 1) h11).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const
    exact hu_sm.continuous.inner hΔ
  have hgrad_cont : Continuous (fun x => ⟪u x, gradient q x⟫_ℝ) := by
    have hg : Continuous (gradient q) :=
      (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (hq_sm.continuous_fderiv (by simp))
    exact hu_sm.continuous.inner hg
  have hadv_cont : Continuous (fun x => ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) :=
    hu_sm.continuous.inner ((hu_sm.continuous_fderiv (by simp)).clm_apply hu_sm.continuous)
  have hint_lap : IntegrableOn (fun x => ⟪u x, Δ u x⟫_ℝ) unitCube :=
    hlap_cont.continuousOn.integrableOn_compact cube_compact
  have hint_grad : IntegrableOn (fun x => ⟪u x, gradient q x⟫_ℝ) unitCube :=
    hgrad_cont.continuousOn.integrableOn_compact cube_compact
  have hint_adv : IntegrableOn (fun x => ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) unitCube :=
    hadv_cont.continuousOn.integrableOn_compact cube_compact
  rw [MeasureTheory.integral_const_mul]
  have heq_int : (∫ x in unitCube, ⟪v x s, derivWithin (v x ·) (Ici 0) s⟫_ℝ) =
      (∫ x in unitCube, ⟪u x, Δ u x⟫_ℝ) - (∫ x in unitCube, ⟪u x, gradient q x⟫_ℝ) -
      (∫ x in unitCube, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) := by
    calc
      (∫ x in unitCube, ⟪v x s, derivWithin (v x ·) (Ici 0) s⟫_ℝ)
          = ∫ x in unitCube, (⟪u x, Δ u x⟫_ℝ - ⟪u x, gradient q x⟫_ℝ) -
              ⟪u x, fderiv ℝ u x (u x)⟫_ℝ :=
            MeasureTheory.setIntegral_congr_fun cube_compact.measurableSet fun x _ => hpde_pt x
      _ = (∫ x in unitCube, ⟪u x, Δ u x⟫_ℝ - ⟪u x, gradient q x⟫_ℝ) -
            (∫ x in unitCube, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) :=
          MeasureTheory.integral_sub (hint_lap.sub hint_grad) hint_adv
      _ = (∫ x in unitCube, ⟪u x, Δ u x⟫_ℝ) - (∫ x in unitCube, ⟪u x, gradient q x⟫_ℝ) -
            (∫ x in unitCube, ⟪u x, fderiv ℝ u x (u x)⟫_ℝ) := by
          rw [MeasureTheory.integral_sub hint_lap hint_grad]
  rw [heq_int, integral_inner_gradient_eq_zero hu_sm hq_sm hu_per hq_per hu_div,
    integral_inner_advection_eq_zero hu_sm hu_per hu_div, sub_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_inner_laplacian_nonpos hu_sm hu_per)

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2.H2 := by
  intro u₀ _ T _ v p ⟨hpde, hdiv, _, hv_smooth, hp_smooth, hv_per, hp_per⟩
  let E : ℝ → ℝ := fun t => ∫ x in unitCube, ‖v x t‖ ^ 2
  refine ⟨E 0, MeasureTheory.setIntegral_nonneg cube_compact.measurableSet fun x _ => sq_nonneg _,
    fun t ht => ?_⟩
  have hanti : AntitoneOn E (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (energy_continuousOn_Icc hv_smooth ht) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      exact ((energy_hasDerivAt_open hv_smooth ⟨hs.1, lt_trans hs.2 ht.2⟩).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs_open : s ∈ Ioo 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
      rw [(energy_hasDerivAt_open hv_smooth hs_open).deriv]
      exact energy_deriv_integral_nonpos hpde hdiv hv_smooth hp_smooth hv_per hp_per
        (Ioo_subset_Ico_self hs_open)
  exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

end NavierStokesEnergyH2
