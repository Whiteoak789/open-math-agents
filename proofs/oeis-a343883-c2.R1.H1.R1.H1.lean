import OMAReductions.R_oeis_a343883_c2_R1_H1_R1

-- Source: https://oeis.org/A343883. Check all indices up to the last listed
-- term. This also tests both inputs for which the sum of remainders is zero.
open OMA.S_oeis_a343883_c2

set_option maxHeartbeats 2000000 in
private lemma initial_segment : ∀ k : Fin 55, 1 ≤ k.val →
    (remainderSum k.val ∣ totativeSum k.val ↔
      k.val ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343883_c2_R1_H1_R1.H1 := by
  intro k _ hpos hle
  exact initial_segment ⟨k, Nat.lt_succ_of_le hle⟩ hpos
