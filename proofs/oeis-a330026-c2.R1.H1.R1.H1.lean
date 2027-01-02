import OMAReductions.R_oeis_a330026_c2_R1_H1_R1
import Mathlib

-- Proof of oeis-a330026-c2.R1.H1.R1.H1: base case n = 2 (pr 2 = 3, pr 3 = 5, a 2 = 1).

namespace OMA.P_oeis_a330026_c2_R1_H1_R1_H1

open OMA.S_oeis_a330026_c2

lemma pr_one : pr 1 = 2 := by
  simp [pr, Nat.nth_prime_zero_eq_two]

lemma pr_two : pr 2 = 3 := by
  simp [pr, Nat.nth_prime_one_eq_three]

lemma pr_three : pr 3 = 5 := by
  simp [pr, Nat.nth_prime_two_eq_five]

lemma good_two_five : Good 2 5 := by
  intro i hi1 hi2
  have hi : i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl <;>
    simp [diffRow, pr_one, pr_two, List.range_succ]

lemma good_two_bound {k : ℕ} (hk : 3 < k) (hg : Good 2 k) : k = 5 := by
  have h2 := hg 2 (by decide) (by decide)
  simp [diffRow, pr_one, pr_two, List.range_succ] at h2
  rw [abs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 3 by omega),
      abs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 3 - 1 by omega)] at h2
  omega

end OMA.P_oeis_a330026_c2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a330026_c2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_oeis_a330026_c2_R1_H1_R1.H1]
  rw [OMA.P_oeis_a330026_c2_R1_H1_R1_H1.pr_two, OMA.P_oeis_a330026_c2_R1_H1_R1_H1.pr_three]
  have hset : {k : ℕ | OMA.S_oeis_a330026_c2.pr 2 < k ∧ OMA.S_oeis_a330026_c2.Good 2 k} = {5} := by
    ext k
    rw [OMA.P_oeis_a330026_c2_R1_H1_R1_H1.pr_two]
    constructor
    · rintro ⟨hk, hg⟩
      exact OMA.P_oeis_a330026_c2_R1_H1_R1_H1.good_two_bound hk hg
    · rintro rfl
      exact ⟨by decide, OMA.P_oeis_a330026_c2_R1_H1_R1_H1.good_two_five⟩
  have ha2 : OMA.S_oeis_a330026_c2.a 2 = 1 := by
    simp [OMA.S_oeis_a330026_c2.a, hset]
  rw [ha2]
  decide
