import OMAStatements.S_oeis_a178520

private lemma el {R : Type} [CommRing R] (b c u P I D : R) (h1 : D * P = u) (hI : P * I = 1) (h3 : b * u + c * P = 0) : b * D + c = 0 := by grobner

private lemma id1 {R : Type} [CommRing R] (X G : R) (h : (G + X ^ 2) * (1 - X * G) = 1) :
    (X + X ^ 2 + X ^ 3 - 82 * X ^ 4 + 10 * X ^ 5 + 42 * X ^ 6 + X ^ 7 + 5 * X ^ 8 + 21 * X ^ 9) * (-2 * X + G ^ 2 + 3 * X ^ 2 * G) +
      ((1 + 3 * X + 11 * X ^ 2 - 43 * X ^ 3 - 5 * X ^ 4 - 21 * X ^ 5 - 2 * X ^ 6 - 10 * X ^ 7 - 42 * X ^ 8) * G -
        (1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7)) * (1 - 2 * X * G - X ^ 3) = 0 := by grobner

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a178520.main := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1
  have h1' : d⁄dX ℚ G * (1 - 2 * X * G - X ^ 3) = -2 * X + G ^ 2 + 3 * X ^ 2 * G := by linear_combination h1
  let D := d⁄dX ℚ (X * G)
  have key : D + 2 * X * G + X * D + 10 * X ^ 2 * G + X ^ 2 * D + 39 * X ^ 3 * G - 82 * X ^ 3 * D -
      15 * X ^ 4 * G + 10 * X ^ 4 * D - 63 * X ^ 5 * G + 42 * X ^ 5 * D - 3 * X ^ 6 * G + X ^ 6 * D -
      15 * X ^ 7 * G + 5 * X ^ 7 * D - 63 * X ^ 8 * G + 21 * X ^ 8 * D =
      1 + 5 * X + 18 * X ^ 2 - 10 * X ^ 3 - 38 * X ^ 4 + 102 * X ^ 5 - 15 * X ^ 6 - 63 * X ^ 7 := by
    simp only [D, Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination el _ _ _ _ _ _ h1' (PowerSeries.mul_inv_cancel _ (by simp [c0, ← map_ofNat (C (R := ℚ))] <;> norm_num)) (id1 X G hG)
  have := congrArg (coeff (m + 8)) key
  simp [D, ← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X, coeff_X_pow_mul', -Derivation.leibniz, mul_assoc] at this
  push_cast at this ⊢; linear_combination this
