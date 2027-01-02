import OMAStatements.S_mo_339867_c2

-- Problem: mo-339867-c2
-- Upstream: open-math-agents statements/mo-339867-c2.lean (declaration OMA.S_mo_339867_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We expand `(∑ i ∈ s, e i w)^2` into a double sum, pull both finite sums outside the Bochner
integral using pairwise integrability, eliminate off-diagonal terms by orthogonality to get
the `L²(μ)` Pythagorean identity, and sum the per-term bounds for the clock error inequality.
-/

namespace OMA.P1

open OMA.S_mo_339867_c2

open MeasureTheory

theorem sol_aux :
    ∀ {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (s : Finset J) (e Δ : J → Ω → ℝ) (C : ℝ),
      (∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => e i w * e j w) μ) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ w, e i w * e j w ∂μ = 0) →
      (∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ = ∑ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ) ∧
      ((∀ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ ≤ C * ∫ w, (Δ i w) ^ 4 ∂μ) →
        ∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ ≤ C * ∑ i ∈ s, ∫ w, (Δ i w) ^ 4 ∂μ) := by
  intro Ω J _ μ s e Δ C hint horth
  have hpyth : ∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ = ∑ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ := by
    have hsq : (fun w => (∑ i ∈ s, e i w) ^ 2) =
        fun w => ∑ i ∈ s, ∑ j ∈ s, e i w * e j w := by
      ext w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum s (fun j => e j w) (e i w)
    rw [hsq, integral_finset_sum s (fun i hi => integrable_finset_sum s (fun j hj => hint i hi j hj))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finset_sum s (fun j hj => hint i hi j hj)]
    rw [Finset.sum_eq_single i]
    · simp_rw [sq]
    · intro j hj hji
      exact horth i hi j hj (Ne.symm hji)
    · intro hni
      exact (hni hi).elim
  refine ⟨hpyth, fun hbound => ?_⟩
  rw [hpyth, Finset.mul_sum]
  exact Finset.sum_le_sum hbound


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_339867_c2.main := OMA.P1.sol_aux
