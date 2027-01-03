import OMAStatements.S_oeis_a347272_c2

/-!
# Reduction R1 for OEIS A347272

Proves unconditionally:
1. Forward invariance of `{1, 2, 4}` under `collatz`.
2. The finite ranges `n < 110` (values in the 23-element set) and `110 ≤ n ≤ 254`
   (values in `{1, 2, 4}`, i.e. `m = n + 1 ∈ [111, 255]`).
3. Terras time-adjusted descent for all 237 dropping residue classes modulo `256`
   (92.58% of all natural numbers): every `m ≥ 256` in those 237 classes satisfies
   `∃ k, 1 ≤ k ∧ 111 ≤ collatz^[k] m ∧ collatz^[k] m + k ≤ m` within at most 13 steps.

This reduces `OMA.S_oeis_a347272_c2.main` by strong induction to time-adjusted descent
on the 19 surviving residue classes modulo `256`, partitioned by their residues modulo
16 and 32 into three disjoint hypotheses:
* `H1`: 8 classes with `m % 16 ∈ {7, 11}` (`{27, 71, 91, 103, 155, 167, 231, 251}`).
* `H2`: 4 classes with `m % 32 = 15` (`{47, 111, 207, 239}`).
* `H3`: 7 classes with `m % 32 = 31` (`{31, 63, 127, 159, 191, 223, 255}`).
-/

namespace OMA.R_oeis_a347272_c2_R1

private theorem collatz_even {j : ℕ} (h : j % 2 = 0) :
    OMA.S_oeis_a347272_c2.collatz j = j / 2 := by
  unfold OMA.S_oeis_a347272_c2.collatz
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem collatz_odd {j : ℕ} (h : j % 2 = 1) :
    OMA.S_oeis_a347272_c2.collatz j = 3 * j + 1 := by
  unfold OMA.S_oeis_a347272_c2.collatz
  rw [if_neg (by rw [Nat.even_iff]; omega)]

private theorem step_even {x y : ℕ} (h : x % 2 = 0) (hy : x / 2 = y) :
    OMA.S_oeis_a347272_c2.collatz x = y := by
  rw [collatz_even h, hy]

private theorem step_odd {x y : ℕ} (h : x % 2 = 1) (hy : 3 * x + 1 = y) :
    OMA.S_oeis_a347272_c2.collatz x = y := by
  rw [collatz_odd h, hy]

private theorem iter_step {k x y z : ℕ}
    (h1 : OMA.S_oeis_a347272_c2.collatz x = y)
    (h2 : OMA.S_oeis_a347272_c2.collatz^[k] y = z) :
    OMA.S_oeis_a347272_c2.collatz^[k + 1] x = z := by
  rw [Function.iterate_succ_apply, h1, h2]

private theorem mem_124_step {x : ℕ} (h : x ∈ ({1, 2, 4} : Finset ℕ)) :
    OMA.S_oeis_a347272_c2.collatz x ∈ ({1, 2, 4} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> decide

private theorem mem_124_iter {k x : ℕ} (h : x ∈ ({1, 2, 4} : Finset ℕ)) :
    OMA.S_oeis_a347272_c2.collatz^[k] x ∈ ({1, 2, 4} : Finset ℕ) := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (mem_124_step h)

private theorem mem_124_of_le {k n x : ℕ} (hkn : k ≤ n)
    (hx : OMA.S_oeis_a347272_c2.collatz^[k] x ∈ ({1, 2, 4} : Finset ℕ)) :
    OMA.S_oeis_a347272_c2.collatz^[n] x ∈ ({1, 2, 4} : Finset ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact mem_124_iter hx

private theorem mem_124_sub_S23 {x : ℕ} (h : x ∈ ({1, 2, 4} : Finset ℕ)) :
    x ∈ ({1, 2, 4, 5, 8, 10, 16, 26, 52, 53, 106, 155, 395, 425, 488, 668, 850,
      866, 1732, 2308, 2429, 3644, 4858} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp

private theorem surviving_cover (r : Fin 256)
    (h0 : r.val % 2 ≠ 0)
    (h1 : r.val % 4 ≠ 1)
    (h2 : r.val % 16 ≠ 3)
    (h3 : r.val % 32 ≠ 11)
    (h4 : r.val % 32 ≠ 23)
    (h5 : r.val % 128 ≠ 7)
    (h6 : r.val % 128 ≠ 15)
    (h7 : r.val % 128 ≠ 59)
    (h8 : r.val % 256 ≠ 39)
    (h9 : r.val % 256 ≠ 79)
    (h10 : r.val % 256 ≠ 95)
    (h11 : r.val % 256 ≠ 123)
    (h12 : r.val % 256 ≠ 175)
    (h13 : r.val % 256 ≠ 199)
    (h14 : r.val % 256 ≠ 219)
    : r.val ∈ ({27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255} : Finset ℕ) := by
  revert r
  decide +kernel

private theorem terras_descent {m : ℕ} (hm : 256 ≤ m)
    (hns : m % 256 ∉ ({27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255} : Finset ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ 111 ≤ OMA.S_oeis_a347272_c2.collatz^[k] m ∧
      OMA.S_oeis_a347272_c2.collatz^[k] m + k ≤ m := by
  by_cases h_2_0 : m % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 0 := ⟨m / 2, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[1] (2 * q + 0) = 1 * q + 0 := by
      rw [Function.iterate_one]
      exact step_even (y := 1 * q + 0) (by omega) (by omega)
    exact ⟨1, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_4_1 : m % 4 = 1
  · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[3] (4 * q + 1) = 3 * q + 1 := by
      apply iter_step (step_odd (y := 12 * q + 4) (by omega) (by omega))
      apply iter_step (step_even (y := 6 * q + 2) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 3 * q + 1) (by omega) (by omega)
    exact ⟨3, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_16_3 : m % 16 = 3
  · obtain ⟨q, rfl⟩ : ∃ q, m = 16 * q + 3 := ⟨m / 16, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[6] (16 * q + 3) = 9 * q + 2 := by
      apply iter_step (step_odd (y := 48 * q + 10) (by omega) (by omega))
      apply iter_step (step_even (y := 24 * q + 5) (by omega) (by omega))
      apply iter_step (step_odd (y := 72 * q + 16) (by omega) (by omega))
      apply iter_step (step_even (y := 36 * q + 8) (by omega) (by omega))
      apply iter_step (step_even (y := 18 * q + 4) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 9 * q + 2) (by omega) (by omega)
    exact ⟨6, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_32_11 : m % 32 = 11
  · obtain ⟨q, rfl⟩ : ∃ q, m = 32 * q + 11 := ⟨m / 32, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[8] (32 * q + 11) = 27 * q + 10 := by
      apply iter_step (step_odd (y := 96 * q + 34) (by omega) (by omega))
      apply iter_step (step_even (y := 48 * q + 17) (by omega) (by omega))
      apply iter_step (step_odd (y := 144 * q + 52) (by omega) (by omega))
      apply iter_step (step_even (y := 72 * q + 26) (by omega) (by omega))
      apply iter_step (step_even (y := 36 * q + 13) (by omega) (by omega))
      apply iter_step (step_odd (y := 108 * q + 40) (by omega) (by omega))
      apply iter_step (step_even (y := 54 * q + 20) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 27 * q + 10) (by omega) (by omega)
    exact ⟨8, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_32_23 : m % 32 = 23
  · obtain ⟨q, rfl⟩ : ∃ q, m = 32 * q + 23 := ⟨m / 32, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[8] (32 * q + 23) = 27 * q + 20 := by
      apply iter_step (step_odd (y := 96 * q + 70) (by omega) (by omega))
      apply iter_step (step_even (y := 48 * q + 35) (by omega) (by omega))
      apply iter_step (step_odd (y := 144 * q + 106) (by omega) (by omega))
      apply iter_step (step_even (y := 72 * q + 53) (by omega) (by omega))
      apply iter_step (step_odd (y := 216 * q + 160) (by omega) (by omega))
      apply iter_step (step_even (y := 108 * q + 80) (by omega) (by omega))
      apply iter_step (step_even (y := 54 * q + 40) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 27 * q + 20) (by omega) (by omega)
    exact ⟨8, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_128_7 : m % 128 = 7
  · obtain ⟨q, rfl⟩ : ∃ q, m = 128 * q + 7 := ⟨m / 128, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[11] (128 * q + 7) = 81 * q + 5 := by
      apply iter_step (step_odd (y := 384 * q + 22) (by omega) (by omega))
      apply iter_step (step_even (y := 192 * q + 11) (by omega) (by omega))
      apply iter_step (step_odd (y := 576 * q + 34) (by omega) (by omega))
      apply iter_step (step_even (y := 288 * q + 17) (by omega) (by omega))
      apply iter_step (step_odd (y := 864 * q + 52) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 26) (by omega) (by omega))
      apply iter_step (step_even (y := 216 * q + 13) (by omega) (by omega))
      apply iter_step (step_odd (y := 648 * q + 40) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 20) (by omega) (by omega))
      apply iter_step (step_even (y := 162 * q + 10) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 81 * q + 5) (by omega) (by omega)
    exact ⟨11, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_128_15 : m % 128 = 15
  · obtain ⟨q, rfl⟩ : ∃ q, m = 128 * q + 15 := ⟨m / 128, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[11] (128 * q + 15) = 81 * q + 10 := by
      apply iter_step (step_odd (y := 384 * q + 46) (by omega) (by omega))
      apply iter_step (step_even (y := 192 * q + 23) (by omega) (by omega))
      apply iter_step (step_odd (y := 576 * q + 70) (by omega) (by omega))
      apply iter_step (step_even (y := 288 * q + 35) (by omega) (by omega))
      apply iter_step (step_odd (y := 864 * q + 106) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 53) (by omega) (by omega))
      apply iter_step (step_odd (y := 1296 * q + 160) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 80) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 40) (by omega) (by omega))
      apply iter_step (step_even (y := 162 * q + 20) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 81 * q + 10) (by omega) (by omega)
    exact ⟨11, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_128_59 : m % 128 = 59
  · obtain ⟨q, rfl⟩ : ∃ q, m = 128 * q + 59 := ⟨m / 128, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[11] (128 * q + 59) = 81 * q + 38 := by
      apply iter_step (step_odd (y := 384 * q + 178) (by omega) (by omega))
      apply iter_step (step_even (y := 192 * q + 89) (by omega) (by omega))
      apply iter_step (step_odd (y := 576 * q + 268) (by omega) (by omega))
      apply iter_step (step_even (y := 288 * q + 134) (by omega) (by omega))
      apply iter_step (step_even (y := 144 * q + 67) (by omega) (by omega))
      apply iter_step (step_odd (y := 432 * q + 202) (by omega) (by omega))
      apply iter_step (step_even (y := 216 * q + 101) (by omega) (by omega))
      apply iter_step (step_odd (y := 648 * q + 304) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 152) (by omega) (by omega))
      apply iter_step (step_even (y := 162 * q + 76) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 81 * q + 38) (by omega) (by omega)
    exact ⟨11, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_39 : m % 256 = 39
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 39 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 39) = 243 * q + 38 := by
      apply iter_step (step_odd (y := 768 * q + 118) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 59) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 178) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 89) (by omega) (by omega))
      apply iter_step (step_odd (y := 1728 * q + 268) (by omega) (by omega))
      apply iter_step (step_even (y := 864 * q + 134) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 67) (by omega) (by omega))
      apply iter_step (step_odd (y := 1296 * q + 202) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 101) (by omega) (by omega))
      apply iter_step (step_odd (y := 1944 * q + 304) (by omega) (by omega))
      apply iter_step (step_even (y := 972 * q + 152) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 76) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 38) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_79 : m % 256 = 79
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 79 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 79) = 243 * q + 76 := by
      apply iter_step (step_odd (y := 768 * q + 238) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 119) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 358) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 179) (by omega) (by omega))
      apply iter_step (step_odd (y := 1728 * q + 538) (by omega) (by omega))
      apply iter_step (step_even (y := 864 * q + 269) (by omega) (by omega))
      apply iter_step (step_odd (y := 2592 * q + 808) (by omega) (by omega))
      apply iter_step (step_even (y := 1296 * q + 404) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 202) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 101) (by omega) (by omega))
      apply iter_step (step_odd (y := 972 * q + 304) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 152) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 76) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_95 : m % 256 = 95
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 95 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 95) = 243 * q + 91 := by
      apply iter_step (step_odd (y := 768 * q + 286) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 143) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 430) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 215) (by omega) (by omega))
      apply iter_step (step_odd (y := 1728 * q + 646) (by omega) (by omega))
      apply iter_step (step_even (y := 864 * q + 323) (by omega) (by omega))
      apply iter_step (step_odd (y := 2592 * q + 970) (by omega) (by omega))
      apply iter_step (step_even (y := 1296 * q + 485) (by omega) (by omega))
      apply iter_step (step_odd (y := 3888 * q + 1456) (by omega) (by omega))
      apply iter_step (step_even (y := 1944 * q + 728) (by omega) (by omega))
      apply iter_step (step_even (y := 972 * q + 364) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 182) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 91) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_123 : m % 256 = 123
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 123 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 123) = 243 * q + 118 := by
      apply iter_step (step_odd (y := 768 * q + 370) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 185) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 556) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 278) (by omega) (by omega))
      apply iter_step (step_even (y := 288 * q + 139) (by omega) (by omega))
      apply iter_step (step_odd (y := 864 * q + 418) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 209) (by omega) (by omega))
      apply iter_step (step_odd (y := 1296 * q + 628) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 314) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 157) (by omega) (by omega))
      apply iter_step (step_odd (y := 972 * q + 472) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 236) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 118) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_175 : m % 256 = 175
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 175 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 175) = 243 * q + 167 := by
      apply iter_step (step_odd (y := 768 * q + 526) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 263) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 790) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 395) (by omega) (by omega))
      apply iter_step (step_odd (y := 1728 * q + 1186) (by omega) (by omega))
      apply iter_step (step_even (y := 864 * q + 593) (by omega) (by omega))
      apply iter_step (step_odd (y := 2592 * q + 1780) (by omega) (by omega))
      apply iter_step (step_even (y := 1296 * q + 890) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 445) (by omega) (by omega))
      apply iter_step (step_odd (y := 1944 * q + 1336) (by omega) (by omega))
      apply iter_step (step_even (y := 972 * q + 668) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 334) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 167) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_199 : m % 256 = 199
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 199 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 199) = 243 * q + 190 := by
      apply iter_step (step_odd (y := 768 * q + 598) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 299) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 898) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 449) (by omega) (by omega))
      apply iter_step (step_odd (y := 1728 * q + 1348) (by omega) (by omega))
      apply iter_step (step_even (y := 864 * q + 674) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 337) (by omega) (by omega))
      apply iter_step (step_odd (y := 1296 * q + 1012) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 506) (by omega) (by omega))
      apply iter_step (step_even (y := 324 * q + 253) (by omega) (by omega))
      apply iter_step (step_odd (y := 972 * q + 760) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 380) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 190) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  by_cases h_256_219 : m % 256 = 219
  · obtain ⟨q, rfl⟩ : ∃ q, m = 256 * q + 219 := ⟨m / 256, by omega⟩
    have hval : OMA.S_oeis_a347272_c2.collatz^[13] (256 * q + 219) = 243 * q + 209 := by
      apply iter_step (step_odd (y := 768 * q + 658) (by omega) (by omega))
      apply iter_step (step_even (y := 384 * q + 329) (by omega) (by omega))
      apply iter_step (step_odd (y := 1152 * q + 988) (by omega) (by omega))
      apply iter_step (step_even (y := 576 * q + 494) (by omega) (by omega))
      apply iter_step (step_even (y := 288 * q + 247) (by omega) (by omega))
      apply iter_step (step_odd (y := 864 * q + 742) (by omega) (by omega))
      apply iter_step (step_even (y := 432 * q + 371) (by omega) (by omega))
      apply iter_step (step_odd (y := 1296 * q + 1114) (by omega) (by omega))
      apply iter_step (step_even (y := 648 * q + 557) (by omega) (by omega))
      apply iter_step (step_odd (y := 1944 * q + 1672) (by omega) (by omega))
      apply iter_step (step_even (y := 972 * q + 836) (by omega) (by omega))
      apply iter_step (step_even (y := 486 * q + 418) (by omega) (by omega))
      rw [Function.iterate_one]
      exact step_even (y := 243 * q + 209) (by omega) (by omega)
    exact ⟨13, by omega, by rw [hval]; omega, by rw [hval]; omega⟩
  · exfalso
    exact hns (surviving_cover ⟨m % 256, Nat.mod_lt _ (by omega)⟩
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 2 ∣ 256)]; exact h_2_0)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 4 ∣ 256)]; exact h_4_1)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 16 ∣ 256)]; exact h_16_3)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 32 ∣ 256)]; exact h_32_11)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 32 ∣ 256)]; exact h_32_23)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 128 ∣ 256)]; exact h_128_7)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 128 ∣ 256)]; exact h_128_15)
      (by dsimp only; rw [Nat.mod_mod_of_dvd m (by decide : 128 ∣ 256)]; exact h_128_59)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_39)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_79)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_95)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_123)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_175)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_199)
      (by dsimp only; rw [Nat.mod_mod]; exact h_256_219))

private theorem collatz_eq_mod (j : ℕ) :
    OMA.S_oeis_a347272_c2.collatz j = if j % 2 = 0 then j / 2 else 3 * j + 1 := by
  unfold OMA.S_oeis_a347272_c2.collatz
  by_cases h : j % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h]
  · rw [if_neg (by rw [Nat.even_iff]; exact h), if_neg h]

private theorem iter_eq_mod (k x : ℕ) :
    OMA.S_oeis_a347272_c2.collatz^[k] x =
      (fun j : ℕ => if j % 2 = 0 then j / 2 else 3 * j + 1)^[k] x := by
  have hfn : OMA.S_oeis_a347272_c2.collatz = fun j : ℕ => if j % 2 = 0 then j / 2 else 3 * j + 1 :=
    funext collatz_eq_mod
  rw [hfn]

private theorem prefix_110 (n : ℕ) (hn : n < 110) :
    OMA.S_oeis_a347272_c2.collatz^[n] (n + 1) ∈
      ({1, 2, 4, 5, 8, 10, 16, 26, 52, 53, 106, 155, 395, 425, 488, 668, 850,
        866, 1732, 2308, 2429, 3644, 4858} : Finset ℕ) := by
  rw [iter_eq_mod]
  have hcheck : ∀ i : Fin 110,
      (fun j : ℕ => if j % 2 = 0 then j / 2 else 3 * j + 1)^[i.val] (i.val + 1) ∈
        ({1, 2, 4, 5, 8, 10, 16, 26, 52, 53, 106, 155, 395, 425, 488, 668, 850,
          866, 1732, 2308, 2429, 3644, 4858} : Finset ℕ) := by
    decide +kernel
  exact hcheck ⟨n, hn⟩

private theorem prefix_255 (m : ℕ) (h1 : 111 ≤ m) (h2 : m ≤ 255) :
    OMA.S_oeis_a347272_c2.collatz^[m - 1] m ∈ ({1, 2, 4} : Finset ℕ) := by
  rw [iter_eq_mod]
  have hcheck : ∀ i : Fin 145,
      (fun j : ℕ => if j % 2 = 0 then j / 2 else 3 * j + 1)^[i.val + 110] (i.val + 111) ∈
        ({1, 2, 4} : Finset ℕ) := by
    decide +kernel
  have := hcheck ⟨m - 111, by omega⟩
  simpa [show m - 111 + 110 = m - 1 by omega, show m - 111 + 111 = m by omega] using this

def H1 : Prop :=
  ∀ m : ℕ, 256 ≤ m →
    m % 256 ∈ ({27, 71, 91, 103, 155, 167, 231, 251} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ 111 ≤ OMA.S_oeis_a347272_c2.collatz^[k] m ∧
      OMA.S_oeis_a347272_c2.collatz^[k] m + k ≤ m

def H2 : Prop :=
  ∀ m : ℕ, 256 ≤ m →
    m % 256 ∈ ({47, 111, 207, 239} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ 111 ≤ OMA.S_oeis_a347272_c2.collatz^[k] m ∧
      OMA.S_oeis_a347272_c2.collatz^[k] m + k ≤ m

def H3 : Prop :=
  ∀ m : ℕ, 256 ≤ m →
    m % 256 ∈ ({31, 63, 127, 159, 191, 223, 255} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ 111 ≤ OMA.S_oeis_a347272_c2.collatz^[k] m ∧
      OMA.S_oeis_a347272_c2.collatz^[k] m + k ≤ m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347272_c2.main := by
  intro h1 h2 h3
  have hall : ∀ m : ℕ, 111 ≤ m →
      OMA.S_oeis_a347272_c2.collatz^[m - 1] m ∈ ({1, 2, 4} : Finset ℕ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hle : m ≤ 255
      · exact prefix_255 m hm hle
      · have hm256 : 256 ≤ m := by omega
        have hdesc : ∃ k : ℕ, 1 ≤ k ∧ 111 ≤ OMA.S_oeis_a347272_c2.collatz^[k] m ∧
            OMA.S_oeis_a347272_c2.collatz^[k] m + k ≤ m := by
          by_cases hc1 : m % 256 ∈ ({27, 71, 91, 103, 155, 167, 231, 251} : Finset ℕ)
          · exact h1 m hm256 hc1
          · by_cases hc2 : m % 256 ∈ ({47, 111, 207, 239} : Finset ℕ)
            · exact h2 m hm256 hc2
            · by_cases hc3 : m % 256 ∈ ({31, 63, 127, 159, 191, 223, 255} : Finset ℕ)
              · exact h3 m hm256 hc3
              · exact terras_descent hm256 (by
                  intro hmem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2 hc3 hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all)
        rcases hdesc with ⟨k, hk1, hlow, hsum⟩
        have hlt : OMA.S_oeis_a347272_c2.collatz^[k] m < m := by omega
        have hsub := ih (OMA.S_oeis_a347272_c2.collatz^[k] m) hlt hlow
        have hcomp : OMA.S_oeis_a347272_c2.collatz^[k + (OMA.S_oeis_a347272_c2.collatz^[k] m - 1)] m ∈
            ({1, 2, 4} : Finset ℕ) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
          exact hsub
        exact mem_124_of_le (by omega) hcomp
  have h2nd : ∀ n : ℕ, 110 ≤ n → OMA.S_oeis_a347272_c2.a n ∈ ({1, 2, 4} : Finset ℕ) := by
    intro n hn
    unfold OMA.S_oeis_a347272_c2.a
    have := hall (n + 1) (by omega)
    simpa using this
  refine ⟨?_, h2nd⟩
  intro n
  by_cases hn : n < 110
  · unfold OMA.S_oeis_a347272_c2.a
    exact prefix_110 n hn
  · exact mem_124_sub_S23 (h2nd n (by omega))

end OMA.R_oeis_a347272_c2_R1
