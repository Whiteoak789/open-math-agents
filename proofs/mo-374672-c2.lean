import OMAStatements.S_mo_374672_c2
import Mathlib

namespace W11Curv

lemma inv_bound (A : Type) [NormedRing A] [CompleteSpace A] [NormOneClass A] (x : A)
    (hx : ‖x - 1‖ ≤ 1 / 2) :
    ∃ u : Aˣ, (u : A) = x ∧ ‖(↑u⁻¹ : A)‖ ≤ 2 := by
  have ht : ‖1 - x‖ < 1 := by rw [norm_sub_rev]; linarith
  refine ⟨Units.oneSub (1 - x) ht, by simp, ?_⟩
  have h1 := tsum_geometric_le_of_norm_lt_one (1 - x) ht
  have h2 : (↑(Units.oneSub (1 - x) ht)⁻¹ : A) = ∑' n : ℕ, (1 - x) ^ n := rfl
  rw [h2]
  refine h1.trans ?_
  rw [norm_one, sub_self, zero_add, norm_sub_rev]
  have : 1 / 2 ≤ 1 - ‖x - 1‖ := by linarith
  calc (1 - ‖x - 1‖)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) this
    _ = 2 := by norm_num

lemma part1 (A : Type) [NormedRing A] [CompleteSpace A] [NormOneClass A] (x : A)
    (hx : ‖x - 1‖ ≤ 1 / 2) :
    IsUnit x ∧ ‖Ring.inverse x‖ ≤ 2 ∧ ‖Ring.inverse x - 1‖ ≤ 2 * ‖x - 1‖ := by
  obtain ⟨u, rfl, hu⟩ := inv_bound A x hx
  rw [Ring.inverse_unit]
  refine ⟨u.isUnit, hu, ?_⟩
  have : (↑u⁻¹ : A) - 1 = ↑u⁻¹ * (1 - ↑u) := by
    rw [mul_sub, mul_one, Units.inv_mul]
  rw [this]
  calc ‖(↑u⁻¹ : A) * (1 - ↑u)‖ ≤ ‖(↑u⁻¹ : A)‖ * ‖1 - (↑u : A)‖ := norm_mul_le _ _
    _ ≤ 2 * ‖(↑u : A) - 1‖ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

lemma part2 (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
    (m : ℕ) (g : EuclideanSpace ℝ (Fin m) → A) (p : EuclideanSpace ℝ (Fin m))
    (hg : DifferentiableAt ℝ g p) (hp : ‖g p - 1‖ ≤ 1 / 2) :
    ‖fderiv ℝ (fun y => Ring.inverse (g y)) p‖ ≤ 4 * ‖fderiv ℝ g p‖ := by
  obtain ⟨u, hu, hub⟩ := inv_bound A (g p) hp
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hinv
  have hd := hinv.comp p hg.hasFDerivAt
  rw [show (fun y => Ring.inverse (g y)) = Ring.inverse ∘ g from rfl, hd.fderiv]
  calc ‖(-ContinuousLinearMap.mulLeftRight ℝ A ↑u⁻¹ ↑u⁻¹).comp (fderiv ℝ g p)‖
      ≤ ‖-ContinuousLinearMap.mulLeftRight ℝ A ↑u⁻¹ ↑u⁻¹‖ * ‖fderiv ℝ g p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖(↑u⁻¹ : A)‖ * ‖(↑u⁻¹ : A)‖) * ‖fderiv ℝ g p‖ := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ A _ _) (norm_nonneg _)
    _ ≤ 4 * ‖fderiv ℝ g p‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [norm_nonneg (↑u⁻¹ : A)]

lemma part3 (R a M : ℝ) (hR : 0 < R) (ha : 0 < a) (hM : 0 ≤ M) (hMR : M / R ≤ 1 / 2)
    (h : |a - 1| ≤ M / R) : |1 / (R ^ 2 * a) - 1 / R ^ 2| ≤ 2 * M / R ^ 3 := by
  have hR2 : 0 < R ^ 2 := by positivity
  have e : 1 / (R ^ 2 * a) - 1 / R ^ 2 = (1 - a) / (R ^ 2 * a) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show 0 < R ^ 2 * a by positivity), abs_sub_comm]
  have ha2 : 1 / 2 ≤ a := by
    have := (abs_le.1 h).1
    linarith
  rw [div_le_iff₀ (by positivity)]
  have h' : |a - 1| * R ≤ M := by
    rwa [le_div_iff₀ hR] at h
  have : 2 * M / R ^ 3 * (R ^ 2 * a) = 2 * M * a / R := by
    field_simp
  rw [this, le_div_iff₀ hR]
  nlinarith [abs_nonneg (a - 1)]

end W11Curv

theorem OMA.solution : type_of% @OMA.S_mo_374672_c2.main :=
  ⟨fun A _ _ _ _ => ⟨W11Curv.part1 A, W11Curv.part2 A⟩, W11Curv.part3⟩
