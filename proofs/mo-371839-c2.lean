import OMAStatements.S_mo_371839_c2
import Mathlib

namespace CircleCrit
open Real

private lemma curve_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => (cos s, sin s)) (-sin t, cos t) t :=
  (hasDerivAt_cos t).prodMk (hasDerivAt_sin t)

end CircleCrit

open Real CircleCrit in
theorem OMA.solution : type_of% @OMA.S_mo_371839_c2.main := by
  intro f hf
  let g : ℝ → ℝ := fun s => f (cos s, sin s)
  have hg : ∀ t, HasDerivAt g (fderiv ℝ f (cos t, sin t) (-sin t, cos t)) t := fun t =>
    (hf (cos t, sin t)).hasFDerivAt.comp_hasDerivAt t (curve_deriv t)
  have hcont : ContinuousOn g (Set.Icc 0 (2 * π)) :=
    (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).continuousOn
  have hends : g 0 = g (2 * π) := by simp [g]
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero (by positivity) hcont hends fun t _ => hg t
  exact ⟨(cos c, sin c), by simp [cos_sq_add_sin_sq], hc⟩
