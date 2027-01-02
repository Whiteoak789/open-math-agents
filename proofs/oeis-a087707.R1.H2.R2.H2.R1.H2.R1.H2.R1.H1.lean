import OMAReductions.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a087707.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: the band 301 < n <= 602.
-- Source: https://oeis.org/A087707
open OMA.S_oeis_a087707

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _hnot
  have hlt : n < 729 := by omega
  have heq : n % 729 = n := Nat.mod_eq_of_lt hlt
  rw [heq] at hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
  rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · have h : f^[15] (314 : ℚ) = (669790 : ℚ) := by
      simp only [Function.iterate_succ, Function.iterate_zero]
      unfold f
      norm_num
    have hden : ((669790 : ℕ) : ℚ).den = 1 := by simp
    have hlt2 : (314 : ℚ) < (669790 : ℚ) := by norm_num
    exact ⟨15, by simpa [h] using hden, by simpa [h] using hlt2⟩
  · have h : f^[12] (353 : ℚ) = (162520 : ℚ) := by
      simp only [Function.iterate_succ, Function.iterate_zero]
      unfold f
      norm_num
    have hden : ((162520 : ℕ) : ℚ).den = 1 := by simp
    have hlt2 : (353 : ℚ) < (162520 : ℚ) := by norm_num
    exact ⟨12, by simpa [h] using hden, by simpa [h] using hlt2⟩
  · have h : f^[10] (389 : ℚ) = (64465 : ℚ) := by
      simp only [Function.iterate_succ, Function.iterate_zero]
      unfold f
      norm_num
    have hden : ((64465 : ℕ) : ℚ).den = 1 := by simp
    have hlt2 : (389 : ℚ) < (64465 : ℚ) := by norm_num
    exact ⟨10, by simpa [h] using hden, by simpa [h] using hlt2⟩
