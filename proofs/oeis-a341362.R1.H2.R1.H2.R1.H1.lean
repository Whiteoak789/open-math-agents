import OMAReductions.R_oeis_a341362_R1_H2_R1_H2_R1

-- Step oeis-a341362.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of the Collatz conjecture on 1300 < n ≤ 2600.
-- Each orbit is followed until it drops below its start; strong induction finishes.
-- See https://en.wikipedia.org/wiki/Collatz_conjecture

namespace A341362Collatz

open OMA.S_oeis_a341362

/-- Does the orbit of `x` reach a positive value below `n` within `f` steps? -/
def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ x < n)
  | f + 1, x => if 0 < x ∧ x < n then true else drops n f (collatz x)

lemma drops_sound (n : ℕ) : ∀ f x : ℕ, drops n f x = true →
    ∃ t : ℕ, 0 < collatz^[t] x ∧ collatz^[t] x < n
  | 0, x, h => ⟨0, by simpa [drops] using h⟩
  | f + 1, x, h => by
    unfold drops at h
    split_ifs at h with hc
    · exact ⟨0, hc⟩
    · obtain ⟨t, ht⟩ := drops_sound n f (collatz x) h
      exact ⟨t + 1, ht⟩

/-- Every start in `[s, s + c)` drops below itself. -/
def block : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, s => drops s 140 (collatz s) && block c (s + 1)

lemma block_sound : ∀ c s : ℕ, block c s = true → ∀ n, s ≤ n → n < s + c →
    ∃ t : ℕ, 0 < collatz^[t] n ∧ collatz^[t] n < n
  | 0, s, _, n, h1, h2 => by omega
  | c + 1, s, h, n, h1, h2 => by
    simp only [block, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · obtain ⟨t, ht⟩ := drops_sound s 140 _ h.1
      exact ⟨t + 1, ht⟩
    · exact block_sound c (s + 1) h.2 n h1 (by omega)

set_option maxRecDepth 100000 in
theorem blk0 : block 200 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk1 : block 200 202 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk2 : block 200 402 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk3 : block 200 602 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk4 : block 200 802 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk5 : block 200 1002 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk6 : block 200 1202 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk7 : block 200 1402 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk8 : block 200 1602 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk9 : block 200 1802 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk10 : block 200 2002 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk11 : block 200 2202 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk12 : block 200 2402 = true := by decide +kernel

lemma all_drop (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 2600) :
    ∃ t : ℕ, 0 < collatz^[t] n ∧ collatz^[t] n < n := by
  by_cases c0 : n < 202
  · exact block_sound _ _ blk0 n (by omega) c0
  by_cases c1 : n < 402
  · exact block_sound _ _ blk1 n (by omega) c1
  by_cases c2 : n < 602
  · exact block_sound _ _ blk2 n (by omega) c2
  by_cases c3 : n < 802
  · exact block_sound _ _ blk3 n (by omega) c3
  by_cases c4 : n < 1002
  · exact block_sound _ _ blk4 n (by omega) c4
  by_cases c5 : n < 1202
  · exact block_sound _ _ blk5 n (by omega) c5
  by_cases c6 : n < 1402
  · exact block_sound _ _ blk6 n (by omega) c6
  by_cases c7 : n < 1602
  · exact block_sound _ _ blk7 n (by omega) c7
  by_cases c8 : n < 1802
  · exact block_sound _ _ blk8 n (by omega) c8
  by_cases c9 : n < 2002
  · exact block_sound _ _ blk9 n (by omega) c9
  by_cases c10 : n < 2202
  · exact block_sound _ _ blk10 n (by omega) c10
  by_cases c11 : n < 2402
  · exact block_sound _ _ blk11 n (by omega) c11
  exact block_sound _ _ blk12 n (by omega) (by omega)

lemma reaches (n : ℕ) : 0 < n → n ≤ 2600 → ∃ t : ℕ, collatz^[t] n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 h1
    by_cases hn : n = 1
    · exact ⟨0, hn⟩
    · obtain ⟨t, ht0, ht1⟩ := all_drop n (by omega) h1
      obtain ⟨u, hu⟩ := ih _ ht1 ht0 (by omega)
      exact ⟨u + t, by rw [Function.iterate_add_apply]; exact hu⟩

end A341362Collatz

theorem OMA.solution : OMA.R_oeis_a341362_R1_H2_R1_H2_R1.H1 :=
  fun n h0 h1 => A341362Collatz.reaches n (by omega) h1
