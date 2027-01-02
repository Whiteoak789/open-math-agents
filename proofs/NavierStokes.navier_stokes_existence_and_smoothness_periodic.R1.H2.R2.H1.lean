import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
import Mathlib

/-
Problem: NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R2.H1
Geometric projection lower bound on the unit cube [0,1]^3:
there exists c > 0 (here c = 1/8) such that for all x, a in R^3,
  c * ||a|| <= \int_{[0,1]^3} |<a, y - x>| dy.

Proof: pick a coordinate j maximizing |a_j|, so ||a|| <= 2 * |a_j|.
Factor the unit cube along coordinate j via Fubini into [0,1] x [0,1]^2.
On each 1D fiber [0,1], split into [0,1/2] and [1/2,1], shift the second half
by -1/2, and apply the triangle inequality |<a, y-x>| + |<a, y+(1/2)e_j-x>| >= |a_j|/2.
Integrating over [0,1/2] x [0,1]^2 gives (1/4)|a_j| >= (1/8)||a||.
-/

open NavierStokes MeasureTheory Set InnerProductSpace EuclideanGeometry
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
open scoped InnerProductSpace BigOperators

section NavierStokesProjH1

private abbrev unitCubeH1 : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private noncomputable abbrev ebH1 (j : Fin 3) : ℝ³ := EuclideanSpace.single j (1 : ℝ)

private lemma norm_le_two_mul_max_coord (a : ℝ³) :
    ∃ j : Fin 3, ‖a‖ ≤ 2 * |a j| := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => |a i|) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hsq : ‖a‖ ^ 2 ≤ (2 * |a j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin 3, ‖a i‖ ^ 2) ≤ ∑ _ : Fin 3, |a j| ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj i (Finset.mem_univ i)) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    nlinarith [sq_nonneg |a j|]
  nlinarith [norm_nonneg a, abs_nonneg (a j)]

private lemma inner_ebH1 (a : ℝ³) (j : Fin 3) : ⟪a, ebH1 j⟫_ℝ = a j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, ebH1, single_coord_eq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i => a i)]
  simp

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2.H1 := by
  refine ⟨(1 : ℝ) / 8, by norm_num, fun x a => ?_⟩
  obtain ⟨j, hnorm⟩ := norm_le_two_mul_max_coord a
  let ψ₂ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  let ψ₁ : (Fin 3 → ℝ) ≃ᵐ ℝ³ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ³ := ψ₂.trans ψ₁
  have hψ₂ : MeasurePreserving ψ₂ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  have hψ₁ : MeasurePreserving ψ₁ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have he : MeasurePreserving e volume volume := hψ₁.comp hψ₂
  let Q₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Icc (0 : ℝ) 1
  have hpre : e ⁻¹' unitCubeH1 = Icc (0 : ℝ) 1 ×ˢ Q₂ := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, unitCubeH1, Q₂, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies, e, ψ₁, ψ₂, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply]
    constructor
    · intro h
      refine ⟨by simpa [Fin.insertNth_apply_same] using h j, fun k => ?_⟩
      simpa [Fin.insertNth_apply_succAbove] using h (j.succAbove k)
    · rintro ⟨ht, hy⟩
      refine j.succAboveCases ?_ ?_
      · simpa [Fin.insertNth_apply_same] using ht
      · intro k
        simpa [Fin.insertNth_apply_succAbove] using hy k
  have hstep : ∀ (y : Fin 2 → ℝ) (t : ℝ), e (t, y) = e (0, y) + t • ebH1 j := by
    intro y t
    ext i
    simp only [e, ψ₁, ψ₂, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ebH1, single_coord_eq]
    revert i
    refine j.succAboveCases ?_ ?_
    · simp [Fin.insertNth_apply_same]
    · intro k
      have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
      simp [Fin.insertNth_apply_succAbove, hne]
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
  have hQ₂_comp : IsCompact Q₂ := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_f : Continuous (fun y : ℝ³ => |⟪a, y - x⟫_ℝ|) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).abs
  have hint : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => |⟪a, e p - x⟫_ℝ|) (Icc (0 : ℝ) 1 ×ˢ Q₂) :=
    (hcont_f.comp he_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod hQ₂_comp)
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => |⟪a, e p - x⟫_ℝ|)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict Q₂)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding (fun y => |⟪a, y - x⟫_ℝ|) unitCubeH1,
    hpre, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_prod]
  have hfiber : ∀ z : Fin 2 → ℝ,
      (1 : ℝ) / 4 * |a j| ≤ ∫ t in Icc (0 : ℝ) 1, |⟪a, e (t, z) - x⟫_ℝ| := by
    intro z
    let g : ℝ → ℝ := fun t => |⟪a, e (t, z) - x⟫_ℝ|
    have hg_cont : Continuous g :=
      hcont_f.comp (he_cont.comp (continuous_id.prodMk continuous_const))
    have hg_shift_cont : Continuous fun t : ℝ => g (t + 1 / 2) :=
      hg_cont.comp (continuous_id.add continuous_const)
    have hsplit : (∫ t in Icc (0 : ℝ) 1, g t) =
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (g t + g (t + 1 / 2))) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1)]
      have hshift : (∫ t in (1 / 2 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g (t + 1 / 2) := by
        have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) g (1 / 2 : ℝ)
        rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
        exact h.symm
      rw [hshift, ← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 (1 / 2))
        (hg_shift_cont.intervalIntegrable 0 (1 / 2))]
    rw [show (∫ t in Icc (0 : ℝ) 1, |⟪a, e (t, z) - x⟫_ℝ|) = ∫ t in Icc (0 : ℝ) 1, g t from rfl,
      hsplit]
    have hpt : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (1 : ℝ) / 2 * |a j| ≤ g t + g (t + 1 / 2) := by
      intro t _
      have hdiff : e (t + 1 / 2, z) - x = (e (t, z) - x) + ((1 : ℝ) / 2) • ebH1 j := by
        rw [hstep z (t + 1 / 2), hstep z t, add_smul]
        abel
      have hinn_diff : ⟪a, e (t + 1 / 2, z) - x⟫_ℝ - ⟪a, e (t, z) - x⟫_ℝ = (1 / 2 : ℝ) * a j := by
        rw [hdiff, inner_add_right, real_inner_smul_right, inner_ebH1]
        ring
      have htri : |⟪a, e (t + 1 / 2, z) - x⟫_ℝ - ⟪a, e (t, z) - x⟫_ℝ| ≤
          |⟪a, e (t, z) - x⟫_ℝ| + |⟪a, e (t + 1 / 2, z) - x⟫_ℝ| := by
        have h := abs_add_le ⟪a, e (t + 1 / 2, z) - x⟫_ℝ (-⟪a, e (t, z) - x⟫_ℝ)
        rw [abs_neg, ← sub_eq_add_neg] at h
        linarith
      rw [hinn_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      exact htri
    have hsum_cont : Continuous fun t : ℝ => g t + g (t + 1 / 2) := hg_cont.add hg_shift_cont
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_const (μ := volume)) (hsum_cont.intervalIntegrable 0 (1 / 2)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have houter_int : IntegrableOn (fun z : Fin 2 → ℝ => ∫ t in Icc (0 : ℝ) 1, |⟪a, e (t, z) - x⟫_ℝ|) Q₂ :=
    hint_prod.integral_prod_right
  have hmono_outer : (∫ _ in Q₂, ((1 : ℝ) / 4 * |a j|)) ≤
      ∫ z in Q₂, ∫ t in Icc (0 : ℝ) 1, |⟪a, e (t, z) - x⟫_ℝ| :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact hQ₂_comp) houter_int
      hQ₂_comp.measurableSet fun z _ => hfiber z
  have hvol : volume.real Q₂ = 1 := by
    rw [Measure.real, show volume Q₂ = 1 by
      simp only [Q₂, volume_pi, Measure.pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
        Finset.prod_const_one]]
    simp
  rw [setIntegral_const, hvol, one_smul] at hmono_outer
  linarith

end NavierStokesProjH1
