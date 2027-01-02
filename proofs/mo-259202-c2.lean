import OMAStatements.S_mo_259202_c2
import Mathlib

/-!
Proof: with `s u : x ↦ x - 2yu - au², y ↦ y + au`, the maps `s Δ` and `s (-Δ)` are inverse
(checked on `x`, `y` by `ring`). Setting `x = 0`, the image of `y` under `s Δ` is `y + a y²`,
whose coefficient of `y²` is `a`, while it is `0` for an affine or triangular image of `y`.
-/

open MvPolynomial OMA.S_mo_259202_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_259202_c2.main := by
  intro D _ a
  let s (u : MvPolynomial (Fin 2) D) : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D :=
    aeval ![X 0 - 2 * X 1 * u - C a * u ^ 2, X 1 + C a * u]
  let φ := AlgEquiv.ofAlgHom (s (Δ a)) (s (-Δ a))
    (MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [s, Δ, map_ofNat] <;> ring)
    (MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [s, Δ, map_ofNat] <;> ring)
  have h1 : ∀ p, φ p = s (Δ a) p := fun _ => rfl
  have h2 : ∀ p, φ.symm p = s (-Δ a) p := fun _ => rfl
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, fun ha =>
    ⟨fun ⟨_, _, _, _, _, _, _, h⟩ => ?_, fun ⟨_, _, _, _, _, h⟩ => ?_⟩⟩
  iterate 5 simp [h1, h2, s, Δ] <;> ring
  all_goals
    replace h := congrArg (fun q => (aeval ![0, Polynomial.X (R := D)] q).coeff 2) h
    simp [h1, s, Δ, Polynomial.coeff_X, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.coeff_zero_eq_aeval_zero', ha] at h
