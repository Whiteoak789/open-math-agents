import OMAReductions.R_oeis_a254639_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset
open OMA.S_oeis_a254639

/- An exact representation meets every modulus between 8n and 16n. -/
theorem OMA.solution :
    OMA.R_oeis_a254639_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  let Q := Icc (8 * n) (16 * n)
  have hQ : Q.card = 8 * n + 1 := by
    rw [Nat.card_Icc]
    omega
  let S := (Icc 1 (9 * n ^ 2)).filter fun m => r m = n
  have key : ∀ m ∈ S, (Q.filter fun q => r m % q = n % q).card = Q.card := by
    intro m hm
    have hr : r m = n := (mem_filter.mp hm).2
    have hfilt : Q.filter (fun q => r m % q = n % q) = Q := by
      ext q
      simp [hr]
    simp [hfilt]
  calc
    (8 * n + 1) * S.card = ∑ m ∈ S, (8 * n + 1) := by
      rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ m ∈ S, (Q.filter fun q => r m % q = n % q).card := by
      apply sum_congr rfl
      intro m hm
      rw [key m hm, hQ]
    _ ≤ ∑ m ∈ Icc 1 (9 * n ^ 2), (Q.filter fun q => r m % q = n % q).card := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro m hm hnot
      exact Nat.zero_le _
