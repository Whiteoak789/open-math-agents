import OMAStatements.S_mo_389640_c2

open OMA.S_mo_389640_c2

theorem OMA.solution : type_of% @OMA.S_mo_389640_c2.main := by
  intro p q
  let d : ℤ := Int.gcd p q
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left p q
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right p q
  have bez : d = p * Int.gcdA p q + q * Int.gcdB p q := Int.gcd_eq_gcd_ab p q
  change p = d * u at hu
  change q = d * v at hv
  constructor
  · by_cases hd : d = 0
    · have hp : p = 0 := by simpa [hd] using hu
      have hq : q = 0 := by simpa [hd] using hv
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> simp [hp, hq, ← show d = (Int.gcd p q : ℤ) from rfl, hd,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · let A : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA p q, Int.gcdB p q; -v, u]
      have hdet : A.det = 1 := by
        have hprod : d * (Int.gcdA p q * u + Int.gcdB p q * v - 1) = 0 := by
          linear_combination -bez - Int.gcdA p q * hu - Int.gcdB p q * hv
        have hzero := (mul_eq_zero.mp hprod).resolve_left hd
        rw [Matrix.det_fin_two]
        change Int.gcdA p q * u - Int.gcdB p q * -v = 1
        linarith
      refine ⟨⟨A, hdet⟩, ?_⟩
      change A.mulVec ![p, q] = ![d, 0]
      ext i
      fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change Int.gcdA p q * p + Int.gcdB p q * q = d
        linear_combination -bez
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -v * hu + u * hv
  · intro M g hg e
    let A : Matrix (Fin 2) (Fin 2) ℤ := M
    have det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact M.property
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    change A 0 0 * p + A 0 1 * q = g at e0
    change A 1 0 * p + A 1 1 * q = 0 at e1
    have hp : p = A 1 1 * g := by
      linear_combination A 1 1 * e0 - A 0 1 * e1 - p * det
    have hq : q = -(A 1 0) * g := by
      linear_combination -(A 1 0) * e0 + A 0 0 * e1 - q * det
    have hdg : d ∣ g := by
      refine ⟨A 0 0 * u + A 0 1 * v, ?_⟩
      linear_combination -e0 + A 0 0 * hu + A 0 1 * hv
    have hgd : g ∣ d := by
      refine ⟨A 1 1 * Int.gcdA p q - A 1 0 * Int.gcdB p q, ?_⟩
      linear_combination bez + Int.gcdA p q * hp + Int.gcdB p q * hq
    exact Int.dvd_antisymm hg (Int.natCast_nonneg _) hgd hdg
