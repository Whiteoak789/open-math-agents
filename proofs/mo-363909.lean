import OMAStatements.S_mo_363909
import Mathlib
open Submodule ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_363909.main := by
  intro H _ _ _ T v hv
  set P := (ℂ ∙ v).starProjection
  have hPx x : P x = (inner ℂ v x) • v := starProjection_unit_singleton ℂ hv x
  have hr : LinearMap.range ((T * P - P * T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ span ℂ {T v, v} := by
    rintro _ ⟨x, rfl⟩
    change (T * P - P * T) x ∈ _
    rw [sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hPx, hPx, map_smul]
    exact sub_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
  have hfin : FiniteDimensional ℂ (span ℂ ({T v, v} : Set H)) := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  refine ⟨fun h0 => ?_, ((isCompactOperator_id_iff_finiteDimensional.2 (inferInstance : FiniteDimensional ℂ (ℂ ∙ v))).comp_clm
    (ℂ ∙ v).orthogonalProjection).clm_comp (ℂ ∙ v).subtypeL, finiteDimensional_of_le hr, (finrank_mono hr).trans ?_⟩
  · have := hPx v; rw [h0, zero_apply, inner_self_eq_norm_sq_to_K, hv] at this
    exact (by rintro rfl; simp at hv : v ≠ 0) (by simpa using this.symm)
  · classical
    have := finrank_span_finset_le_card (R := ℂ) ({T v, v} : Finset H)
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
