import OMAReductions.R_oeis_a330026_c2_R1_H2_R1
import Mathlib

-- Proof of oeis-a330026-c2.R1.H2.R1.H1: base case n = 3 (pr 3 = 5, pr 4 = 7, a 3 = 2, witnesses 7 and 9).

namespace OMA.P_oeis_a330026_c2_R1_H2_R1_H1

open OMA.S_oeis_a330026_c2

lemma pr_one : pr 1 = 2 := by simp [pr, Nat.nth_prime_zero_eq_two]
lemma pr_two : pr 2 = 3 := by simp [pr, Nat.nth_prime_one_eq_three]
lemma pr_three : pr 3 = 5 := by simp [pr, Nat.nth_prime_two_eq_five]
lemma pr_four : pr 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime 7) = 7 := Nat.nth_count (by norm_num)
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rwa [hc] at h

lemma good_three_seven : Good 3 7 := by
  intro i hi1 hi3
  have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl <;>
    simp [diffRow, pr_one, pr_two, pr_three, List.range_succ]

lemma good_three_nine : Good 3 9 := by
  intro i hi1 hi3
  have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl <;>
    simp [diffRow, pr_one, pr_two, pr_three, List.range_succ]

lemma good_three_bound {k : ℕ} (hk : 5 < k) (hg : Good 3 k) : k = 7 ∨ k = 9 := by
  have h3 := hg 3 (by decide) (by decide)
  simp [diffRow, pr_one, pr_two, pr_three, List.range_succ] at h3
  rw [abs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 5 by omega)] at h3
  have hstep1 : |(k : ℤ) - 5 - 2| - 1 = 1 ∨ |(k : ℤ) - 5 - 2| - 1 = -1 := by
    exact eq_or_eq_neg_of_abs_eq h3
  rcases hstep1 with hs | hs
  · have h2 : |(k : ℤ) - 7| = 2 := by
      have : (k : ℤ) - 7 = (k : ℤ) - 5 - 2 := by ring
      rw [this]; omega
    rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> omega
  · have h0 : |(k : ℤ) - 7| = 0 := by
      have : (k : ℤ) - 7 = (k : ℤ) - 5 - 2 := by ring
      rw [this]; omega
    have h7 : (k : ℤ) - 7 = 0 := abs_eq_zero.mp h0
    omega

end OMA.P_oeis_a330026_c2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a330026_c2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_oeis_a330026_c2_R1_H2_R1.H1]
  rw [OMA.P_oeis_a330026_c2_R1_H2_R1_H1.pr_three, OMA.P_oeis_a330026_c2_R1_H2_R1_H1.pr_four]
  have hset : {k : ℕ | OMA.S_oeis_a330026_c2.pr 3 < k ∧ OMA.S_oeis_a330026_c2.Good 3 k} = {7, 9} := by
    ext k
    rw [OMA.P_oeis_a330026_c2_R1_H2_R1_H1.pr_three]
    constructor
    · rintro ⟨hk, hg⟩
      simpa using OMA.P_oeis_a330026_c2_R1_H2_R1_H1.good_three_bound hk hg
    · rintro (rfl | rfl)
      · exact ⟨by decide, OMA.P_oeis_a330026_c2_R1_H2_R1_H1.good_three_seven⟩
      · exact ⟨by decide, OMA.P_oeis_a330026_c2_R1_H2_R1_H1.good_three_nine⟩
  have ha3 : OMA.S_oeis_a330026_c2.a 3 = 2 := by
    rw [OMA.S_oeis_a330026_c2.a, hset, Set.ncard_pair (by decide : (7 : ℕ) ≠ 9)]
  rw [ha3]
  decide
