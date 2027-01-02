import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro s t w d z hs hz N
  constructor
  · intro hEq
    rw [hz]
    rw [show 4 * s * (s ^ 3 - N) = 4 * s ^ 4 - s * (4 * N) by ring]
    rw [hEq]
    ring
  · intro hEq
    rw [hz] at hEq
    have hs0 : s ≠ 0 := by omega
    have h1 : 4 * s * N = 4 * s ^ 4 - 3 * ((s ^ 2 - w ^ 2) * (s ^ 2 - d ^ 2) - (s * t + w * d) ^ 2) := by
      linear_combination hEq
    have h2 : 4 * s ^ 4 - 3 * ((s ^ 2 - w ^ 2) * (s ^ 2 - d ^ 2) - (s * t + w * d) ^ 2) =
        s * (s ^ 3 + 3 * s * (t ^ 2 + w ^ 2 + d ^ 2) + 6 * t * w * d) := by
      ring
    have hD : 4 * s * N = s * (s ^ 3 + 3 * s * (t ^ 2 + w ^ 2 + d ^ 2) + 6 * t * w * d) := by
      rw [h1, h2]
    have hmul : s * (4 * N) = s * (s ^ 3 + 3 * s * (t ^ 2 + w ^ 2 + d ^ 2) + 6 * t * w * d) := by
      have hs4 : s * (4 * N) = 4 * s * N := by ring
      rw [hs4]
      exact hD
    exact (mul_right_inj' hs0).mp hmul
