import OMAReductions.R_oeis_a351538_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a351538_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 h3 h4
  exfalso
  have key : ∀ i < 600, (601 + i) % 4 = 2 → OMA.S_oeis_a351538.sigma (601 + i) % 4 = 2 →
      ((601 + i) / 2).primeFactors.card < 3 := by
    decide +kernel
  have h := key (k - 601) (by omega)
  rw [show 601 + (k - 601) = k by omega] at h
  have := h h3.1 h3.2.1
  omega
