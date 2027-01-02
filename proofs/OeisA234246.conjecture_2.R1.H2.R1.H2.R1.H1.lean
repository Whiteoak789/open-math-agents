import OMAReductions.R_OeisA234246_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

-- Two strict square witnesses for each n with 300 < n and n <= 600.
-- Each witness is a k in 1 .. n - 1 with k * phi(n - k) + 1 a square,
-- so the OEIS count is at least 2 and cannot equal 1.

private def pairs : List (ℕ × ℕ) := [
  (1, 2), (34, 41), (23, 31), (10, 22), (15, 25), (2, 7), (28, 30), (21, 35),
  (1, 3), (15, 37), (1, 3), (7, 12), (3, 12), (20, 55), (2, 3), (8, 10),
  (2, 7), (4, 8), (19, 29), (4, 33), (20, 21), (3, 9), (12, 44), (1, 6),
  (6, 7), (4, 21), (35, 51), (20, 39), (4, 23), (20, 30), (1, 22), (7, 18),
  (20, 37), (6, 18), (10, 23), (14, 17), (2, 8), (33, 47), (3, 29), (1, 13),
  (14, 31), (4, 5), (15, 25), (45, 74), (1, 27), (9, 10), (14, 34), (3, 61),
  (5, 8), (2, 26), (1, 16), (15, 17), (3, 33), (10, 32), (11, 24), (18, 34),
  (7, 96), (3, 6), (3, 10), (30, 52), (6, 25), (5, 18), (3, 15), (2, 13),
  (2, 4), (1, 2), (1, 15), (26, 55), (3, 24), (10, 20), (3, 31), (2, 17),
  (1, 2), (8, 30), (3, 27), (7, 38), (29, 65), (40, 60), (7, 10), (6, 8),
  (31, 42), (2, 5), (10, 23), (30, 59), (21, 25), (9, 14), (8, 11), (12, 13),
  (4, 15), (8, 19), (5, 20), (7, 15), (1, 3), (55, 71), (10, 26), (57, 73),
  (1, 2), (117, 126), (3, 12), (10, 56), (20, 21), (10, 33), (7, 10), (1, 8),
  (28, 34), (4, 6), (1, 6), (1, 22), (99, 161), (14, 18), (5, 26), (3, 13),
  (14, 23), (19, 42), (4, 15), (6, 10), (11, 13), (4, 6), (14, 55), (2, 11),
  (5, 14), (30, 85), (2, 3), (18, 49), (4, 8), (4, 23), (3, 30), (1, 3),
  (22, 34), (8, 10), (1, 8), (6, 66), (4, 12), (2, 22), (5, 20), (1, 2),
  (49, 88), (12, 22), (10, 31), (2, 7), (11, 14), (48, 89), (23, 62), (50, 59),
  (25, 64), (2, 6), (5, 30), (18, 34), (13, 22), (14, 21), (1, 38), (53, 110),
  (1, 3), (30, 55), (15, 26), (1, 104), (6, 7), (2, 8), (21, 66), (1, 3),
  (8, 20), (28, 33), (1, 3), (6, 14), (1, 3), (19, 126), (4, 24), (76, 114),
  (4, 7), (2, 8), (41, 99), (7, 77), (2, 35), (60, 79), (2, 10), (1, 14),
  (4, 21), (4, 44), (2, 18), (9, 14), (5, 11), (12, 20), (165, 183), (24, 26),
  (2, 12), (2, 4), (15, 34), (7, 59), (7, 14), (7, 19), (1, 20), (4, 10),
  (31, 37), (42, 91), (5, 7), (11, 19), (20, 22), (6, 10), (2, 4), (4, 10),
  (4, 11), (7, 52), (7, 21), (42, 79), (10, 34), (2, 10), (13, 15), (2, 14),
  (2, 12), (101, 126), (6, 20), (12, 38), (13, 30), (21, 26), (33, 45), (9, 21),
  (1, 21), (3, 7), (46, 55), (12, 30), (5, 26), (26, 75), (1, 47), (59, 72),
  (5, 21), (5, 10), (5, 11), (20, 33), (2, 4), (70, 71), (13, 39), (5, 7),
  (3, 4), (6, 10), (2, 10), (72, 134), (3, 80), (2, 5), (35, 114), (13, 18),
  (2, 10), (2, 22), (4, 7), (1, 104), (13, 90), (13, 14), (53, 59), (2, 24),
  (49, 55), (1, 67), (12, 26), (4, 7), (17, 32), (33, 59), (3, 56), (1, 61),
  (6, 14), (24, 33), (6, 42), (2, 30), (10, 21), (8, 12), (13, 14), (3, 8),
  (3, 5), (23, 30), (21, 39), (6, 112), (10, 38), (62, 113), (3, 22), (2, 23),
  (55, 108), (6, 91), (11, 35), (1, 4), (4, 37), (4, 56), (7, 17), (18, 95),
  (1, 5), (4, 10), (32, 37), (10, 30), (1, 17), (1, 18), (5, 39), (5, 64),
  (1, 48), (11, 31), (21, 32), (76, 198), (1, 5), (165, 196), (12, 14), (2, 104),
  (35, 45), (10, 22), (11, 49), (2, 26)
]

private def W (n : ℕ) : ℕ × ℕ := pairs.getD (n - 301) (0, 0)

private def okPair (n : ℕ) : Bool :=
  let p := W n
  let m1 := p.1 * (n - p.1).totient + 1
  let m2 := p.2 * (n - p.2).totient + 1
  decide (0 < p.1) && decide (p.1 < n) && decide (0 < p.2) && decide (p.2 < n) &&
    decide (p.1 ≠ p.2) && decide (Nat.sqrt m1 * Nat.sqrt m1 = m1) &&
    decide (Nat.sqrt m2 * Nat.sqrt m2 = m2)

private lemma band301 : ∀ i < 50, okPair (301 + i) = true := by decide +kernel
private lemma band351 : ∀ i < 50, okPair (351 + i) = true := by decide +kernel
private lemma band401 : ∀ i < 50, okPair (401 + i) = true := by decide +kernel
private lemma band451 : ∀ i < 50, okPair (451 + i) = true := by decide +kernel
private lemma band501 : ∀ i < 50, okPair (501 + i) = true := by decide +kernel
private lemma band551 : ∀ i < 50, okPair (551 + i) = true := by decide +kernel

private lemma ok_of_band (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 600) : okPair n := by
  by_cases h0 : n < 351
  · have := band301 (n - 301) (by omega)
    rwa [show 301 + (n - 301) = n by omega] at this
  · by_cases h1 : n < 401
    · have := band351 (n - 351) (by omega)
      rwa [show 351 + (n - 351) = n by omega] at this
    · by_cases h2 : n < 451
      · have := band401 (n - 401) (by omega)
        rwa [show 401 + (n - 401) = n by omega] at this
      · by_cases h3 : n < 501
        · have := band451 (n - 451) (by omega)
          rwa [show 451 + (n - 451) = n by omega] at this
        · by_cases h4 : n < 551
          · have := band501 (n - 501) (by omega)
            rwa [show 501 + (n - 501) = n by omega] at this
          · have := band551 (n - 551) (by omega)
            rwa [show 551 + (n - 551) = n by omega] at this

set_option maxRecDepth 1000000 in
private lemma count_two {n : ℕ} (h : okPair n = true) : 2 ≤ OeisA234246.a n := by
  unfold okPair at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hs2⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hs1⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hne⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hlt2⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, hp2⟩ := h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp1, hlt1⟩ := h
  have hp1 : 0 < (W n).1 := of_decide_eq_true hp1
  have hlt1 : (W n).1 < n := of_decide_eq_true hlt1
  have hp2 : 0 < (W n).2 := of_decide_eq_true hp2
  have hlt2 : (W n).2 < n := of_decide_eq_true hlt2
  have hne : (W n).1 ≠ (W n).2 := of_decide_eq_true hne
  have hs1 : Nat.sqrt ((W n).1 * (n - (W n).1).totient + 1) *
      Nat.sqrt ((W n).1 * (n - (W n).1).totient + 1) =
      (W n).1 * (n - (W n).1).totient + 1 := of_decide_eq_true hs1
  have hs2 : Nat.sqrt ((W n).2 * (n - (W n).2).totient + 1) *
      Nat.sqrt ((W n).2 * (n - (W n).2).totient + 1) =
      (W n).2 * (n - (W n).2).totient + 1 := of_decide_eq_true hs2
  set p := W n
  set m1 := p.1 * (n - p.1).totient + 1
  set m2 := p.2 * (n - p.2).totient + 1
  let f : ℕ → ℕ := fun k =>
    let m := k * (n - k).totient + 1
    if ∃ r ≤ m, r * r = m then 1 else 0
  have hf1 : f p.1 = 1 := by
    change (if ∃ r ≤ m1, r * r = m1 then 1 else 0) = 1
    exact if_pos ⟨Nat.sqrt m1, Nat.sqrt_le_self m1, hs1⟩
  have hf2 : f p.2 = 1 := by
    change (if ∃ r ≤ m2, r * r = m2 then 1 else 0) = 1
    exact if_pos ⟨Nat.sqrt m2, Nat.sqrt_le_self m2, hs2⟩
  have hmem1 : p.1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hp1, hlt1⟩
  have hmem2 : p.2 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hp2, hlt2⟩
  have hsplit := Finset.add_sum_erase (f := f) (s := Finset.Ico 1 n) hmem1
  rw [hf1] at hsplit
  have htail : f p.2 ≤ ∑ k ∈ (Finset.Ico 1 n).erase p.1, f k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩)
  rw [hf2] at htail
  have hsum : 2 ≤ ∑ k ∈ Finset.Ico 1 n, f k := by omega
  simpa [OeisA234246.a, f] using hsum

theorem OMA.solution : OMA.R_OeisA234246_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heq
  have h2 := count_two (ok_of_band n hlo hhi)
  omega
