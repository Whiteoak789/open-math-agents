import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3

open SierpinskiEgyptianFractionConjecture

theorem OMA.solution :
    OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3.H2 := by
  constructor
  · intro n hn hle
    interval_cases n
    · exact ⟨1, 1, 2, by omega, by omega, by omega, by norm_num⟩
    · exact ⟨1, 2, 6, by omega, by omega, by omega, by norm_num⟩
    · exact ⟨1, 5, 20, by omega, by omega, by omega, by norm_num⟩
    · exact ⟨2, 3, 6, by omega, by omega, by omega, by norm_num⟩
  · intro n x y z hn hx hy hz heq
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    have hz0 : z ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hprod : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx0 hy0) hz0
    have heqN : 5 * (x * y * z) = n * (y * z + x * z + x * y) := by
      simpa [mul_assoc] using heq
    have heqQ :
        (5 : ℚ) * ((x * y * z : ℕ) : ℚ) =
          (n : ℚ) * ((y * z + x * z + x * y : ℕ) : ℚ) := by
      exact_mod_cast heqN
    have hquot :
        (5 : ℚ) / (n : ℚ) =
          ((y * z + x * z + x * y : ℕ) : ℚ) / ((x * y * z : ℕ) : ℚ) := by
      rw [div_eq_div_iff (by exact_mod_cast hn0) (by exact_mod_cast hprod)]
      simpa [mul_comm, mul_left_comm, mul_assoc] using heqQ
    have hrec :
        (1 : ℚ) / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) =
          ((y * z + x * z + x * y : ℕ) : ℚ) / ((x * y * z : ℕ) : ℚ) := by
      field_simp
      push_cast
      ring
    exact hquot.trans hrec.symm
