import OMAReductions.R_oeis_a401145_R1_H1_R1_H1_R1_H2_R1

private lemma pair_witness (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsum : a + b = n) (hprime : Nat.Prime (n + a * b)) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  refine ⟨{a, b}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.sum_pair hab]
    exact hsum
  · rw [Finset.prod_pair hab]
    exact hprime

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a401145_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 _h3 h4
  have hk : ∃ k : ℕ, k < 76 ∧ n = 305 + 4 * k := by
    refine ⟨(n - 305) / 4, ?_, ?_⟩ <;> omega
  rcases hk with ⟨k, hk, rfl⟩
  interval_cases k
  · exact pair_witness _ 2 303 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 308 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 309 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 315 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 320 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 323 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 327 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 328 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 336 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 339 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 343 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 344 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 9 344 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 16 341 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 357 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 363 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 367 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 370 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 374 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 380 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 384 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 387 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 389 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 395 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 396 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 404 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 407 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 9 404 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 413 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 419 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 6 419 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 428 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 430 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 435 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 440 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 6 439 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 446 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 448 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 455 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 456 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 464 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 468 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 9 464 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 476 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 479 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 483 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 488 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 8 485 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 495 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 499 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 504 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 507 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 509 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 516 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 519 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 524 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 527 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 8 525 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 535 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 539 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 6 539 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 548 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 550 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 555 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 557 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 564 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 566 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 568 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 576 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 576 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 4 581 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 3 586 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 5 588 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 596 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 1 600 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact pair_witness _ 2 603 (by decide) (by decide) (by decide) (by decide) (by norm_num)