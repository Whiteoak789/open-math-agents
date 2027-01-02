import OMAReductions.R_oeis_a354575_R1_H1_R1
import Mathlib

/-
The four listed indices are fixed points of the coprime-neighbour sequence.
Each next term is the least positive integer avoiding the values and signed
differences already used. Credit for the reduction: @thread3d.
-/

open OMA.S_oeis_a354575

lemma sInf_eq_of_min {s : Set ℕ} {m : ℕ} (hm : m ∈ s)
    (hlt : ∀ k, k < m → k ∉ s) : sInf s = m := by
  have hne : s.Nonempty := ⟨m, hm⟩
  have hmem : sInf s ∈ s := Nat.sInf_mem hne
  have hle : sInf s ≤ m := Nat.sInf_le hm
  by_contra hdiff
  have hltm : sInf s < m := by omega
  exact hlt _ hltm hmem

lemma next_eq (L : List ℕ) (m : ℕ)
    (hm : 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧
      ((m : ℤ) - L.headD 0) ∉ diffs L)
    (hlt : ∀ k, k < m → ¬ (0 < k ∧ k ∉ L ∧ Nat.Coprime k (L.headD 0) ∧
      ((k : ℤ) - L.headD 0) ∉ diffs L)) :
    next L = m := by
  unfold next
  exact sInf_eq_of_min hm hlt

theorem OMA.solution : OMA.R_oeis_a354575_R1_H1_R1.H2 := by
  have ht0 : terms 0 = [1] := rfl
  have hn0 : next [1] = 2 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht1 : terms 1 = [2, 1] := by
    show next (terms 0) :: terms 0 = [2, 1]
    rw [ht0, hn0]
  have hn1 : next [2, 1] = 5 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht2 : terms 2 = [5, 2, 1] := by
    show next (terms 1) :: terms 1 = [5, 2, 1]
    rw [ht1, hn1]
  have hn2 : next [5, 2, 1] = 3 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht3 : terms 3 = [3, 5, 2, 1] := by
    show next (terms 2) :: terms 2 = [3, 5, 2, 1]
    rw [ht2, hn2]
  have hn3 : next [3, 5, 2, 1] = 7 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht4 : terms 4 = [7, 3, 5, 2, 1] := by
    show next (terms 3) :: terms 3 = [7, 3, 5, 2, 1]
    rw [ht3, hn3]
  have hn4 : next [7, 3, 5, 2, 1] = 4 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht5 : terms 5 = [4, 7, 3, 5, 2, 1] := by
    show next (terms 4) :: terms 4 = [4, 7, 3, 5, 2, 1]
    rw [ht4, hn4]
  have hn5 : next [4, 7, 3, 5, 2, 1] = 9 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht6 : terms 6 = [9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 5) :: terms 5 = [9, 4, 7, 3, 5, 2, 1]
    rw [ht5, hn5]
  have hn6 : next [9, 4, 7, 3, 5, 2, 1] = 8 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht7 : terms 7 = [8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 6) :: terms 6 = [8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht6, hn6]
  have hn7 : next [8, 9, 4, 7, 3, 5, 2, 1] = 15 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht8 : terms 8 = [15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 7) :: terms 7 = [15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht7, hn7]
  have hn8 : next [15, 8, 9, 4, 7, 3, 5, 2, 1] = 11 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht9 : terms 9 = [11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 8) :: terms 8 = [11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht8, hn8]
  have hn9 : next [11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 6 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht10 : terms 10 = [6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 9) :: terms 9 = [6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht9, hn9]
  have hn10 : next [6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 17 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht11 : terms 11 = [17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 10) :: terms 10 = [17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht10, hn10]
  have hn11 : next [17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 10 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht12 : terms 12 = [10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 11) :: terms 11 = [10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht11, hn11]
  have hn12 : next [10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 19 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht13 : terms 13 = [19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 12) :: terms 12 = [19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht12, hn12]
  have hn13 : next [19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 13 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht14 : terms 14 = [13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 13) :: terms 13 = [13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht13, hn13]
  have hn14 : next [13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 21 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht15 : terms 15 = [21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 14) :: terms 14 = [21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht14, hn14]
  have hn15 : next [21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 23 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht16 : terms 16 = [23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 15) :: terms 15 = [23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht15, hn15]
  have hn16 : next [23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 12 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht17 : terms 17 = [12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 16) :: terms 16 = [12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht16, hn16]
  have hn17 : next [12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 25 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht18 : terms 18 = [25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 17) :: terms 17 = [25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht17, hn17]
  have hn18 : next [25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 16 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht19 : terms 19 = [16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 18) :: terms 18 = [16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht18, hn18]
  have hn19 : next [16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 31 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht20 : terms 20 = [31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 19) :: terms 19 = [31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht19, hn19]
  have hn20 : next [31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 14 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht21 : terms 21 = [14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 20) :: terms 20 = [14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht20, hn20]
  have hn21 : next [14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 33 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht22 : terms 22 = [33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 21) :: terms 21 = [33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht21, hn21]
  have hn22 : next [33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 20 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht23 : terms 23 = [20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 22) :: terms 22 = [20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht22, hn22]
  have hn23 : next [20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 37 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht24 : terms 24 = [37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 23) :: terms 23 = [37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht23, hn23]
  have hn24 : next [37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 18 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht25 : terms 25 = [18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 24) :: terms 24 = [18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht24, hn24]
  have hn25 : next [18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 41 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht26 : terms 26 = [41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 25) :: terms 25 = [41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht25, hn25]
  have hn26 : next [41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 26 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht27 : terms 27 = [26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 26) :: terms 26 = [26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht26, hn26]
  have hn27 : next [26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 47 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht28 : terms 28 = [47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 27) :: terms 27 = [47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht27, hn27]
  have hn28 : next [47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 22 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht29 : terms 29 = [22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 28) :: terms 28 = [22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht28, hn28]
  have hn29 : next [22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 49 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht30 : terms 30 = [49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 29) :: terms 29 = [49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht29, hn29]
  have hn30 : next [49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 27 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht31 : terms 31 = [27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 30) :: terms 30 = [27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht30, hn30]
  have hn31 : next [27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 43 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht32 : terms 32 = [43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 31) :: terms 31 = [43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht31, hn31]
  have hn32 : next [43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 29 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht33 : terms 33 = [29, 43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 32) :: terms 32 = [29, 43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht32, hn32]
  have hn33 : next [29, 43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] = 35 := by
    apply next_eq
    · decide
    · intro k hk
      interval_cases k <;> decide
  have ht34 : terms 34 = [35, 29, 43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1] := by
    show next (terms 33) :: terms 33 = [35, 29, 43, 27, 49, 22, 47, 26, 41, 18, 37, 20, 33, 14, 31, 16, 25, 12, 23, 21, 13, 19, 10, 17, 6, 11, 15, 8, 9, 4, 7, 3, 5, 2, 1]
    rw [ht33, hn33]
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · refine ⟨by decide, ?_⟩
    unfold a
    rw [show (1 - 1) = 0 by decide, ht0]
    rfl
  · refine ⟨by decide, ?_⟩
    unfold a
    rw [show (2 - 1) = 1 by decide, ht1]
    rfl
  · refine ⟨by decide, ?_⟩
    unfold a
    rw [show (8 - 1) = 7 by decide, ht7]
    rfl
  · refine ⟨by decide, ?_⟩
    unfold a
    rw [show (35 - 1) = 34 by decide, ht34]
    rfl
