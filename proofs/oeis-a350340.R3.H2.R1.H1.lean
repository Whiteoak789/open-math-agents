import OMAReductions.R_oeis_a350340_R3_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a350340

theorem OMA.solution : OMA.R_oeis_a350340_R3_H2_R1.H1 := by
  change Nat.minFac (a 1) ≤ Nat.minFac (a 2)
  have htwo : Good 1 2 := by
    refine ⟨Nat.prime_two.prime.squarefree, ?_, ?_⟩ <;> decide +kernel
  have h35 : Good 2 35 := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.squarefree_iff_nodup_primeFactorsList (by decide : (35 : ℕ) ≠ 0)).mpr (by decide +kernel)
    · decide +kernel
    · decide +kernel
  have h1 : Good 1 (a 1) := Nat.sInf_mem (s := {k : ℕ | Good 1 k}) ⟨2, htwo⟩
  have h2 : Good 2 (a 2) := Nat.sInf_mem (s := {k : ℕ | Good 2 k}) ⟨35, h35⟩
  have upper : a 1 ≤ 2 := Nat.sInf_le (s := {k : ℕ | Good 1 k}) htwo
  have hne : a 1 ≠ 1 := by
    intro h
    simp [h, Good] at h1
  have hne' : a 2 ≠ 1 := by
    intro h
    simp [h, Good] at h2
  have hpos := h1.1.ne_zero
  rw [show a 1 = 2 by omega, Nat.prime_two.minFac_eq]
  exact (Nat.minFac_prime hne').two_le
