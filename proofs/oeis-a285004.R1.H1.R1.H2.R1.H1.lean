import OMAReductions.R_oeis_a285004_R1_H1_R1_H2_R1

-- Step oeis-a285004.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of Claudia Spiro's conjecture recorded in https://oeis.org/A285004 (Amiram Eldar) for 300 < n <= 600.

namespace A285004Range
open OMA.S_oeis_a285004

-- number of divisors of m in [1, f]
def cnt (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | f + 1 => (if m % (f + 1) = 0 then 1 else 0) + cnt m f

theorem cnt_eq (m : ℕ) : ∀ f, cnt m f = ((Finset.Icc 1 f).filter (fun i => i ∣ m)).card
  | 0 => by simp [cnt]
  | f + 1 => by
    rw [cnt, cnt_eq m f, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
    by_cases h : f + 1 ∣ m
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg (fun e => h (Nat.dvd_of_mod_eq_zero e)), if_neg h]
      omega

def dd (m : ℕ) : ℕ := cnt m m

theorem dd_eq (m : ℕ) : dd m = d m := by
  rw [dd, cnt_eq, d]
  congr 1

def step2 (x : ℕ) : ℕ := x + dd x - dd (x + dd x)

def iter2 : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iter2 t (step2 x)

theorem iter2_eq : ∀ t n k, k % 2 = 0 → iter2 t (s n k) = s n (k + 2 * t)
  | 0, n, k, _ => rfl
  | t + 1, n, k, hk => by
    have e1 : s n (k + 1) = s n k + d (s n k) := by rw [s, if_pos hk]
    have e2 : s n (k + 2) = step2 (s n k) := by
      rw [s, if_neg (by omega), e1, step2, dd_eq, dd_eq]
    rw [iter2, ← e2, iter2_eq t n (k + 2) (by omega)]
    congr 1; omega

theorem per (n N p : ℕ) (hp : p % 2 = 0) (h : s n (N + p) = s n N) :
    ∀ k, N ≤ k → s n (k + p) = s n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rw [show k + 1 + p = (k + p) + 1 by omega]
    simp only [s]
    rw [ih, show (k + p) % 2 = k % 2 by omega]

theorem cyc (n t u : ℕ) (hu : 0 < u)
    (h : iter2 u (iter2 t n) = iter2 t n) :
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k := by
  have e1 : iter2 t n = s n (2 * t) := by
    simpa [s] using iter2_eq t n 0 rfl
  rw [e1, iter2_eq u n (2 * t) (by omega)] at h
  exact ⟨2 * t, 2 * u, by omega, per n _ _ (by omega) h⟩

def cases : List ℕ := [303, 309, 325, 327, 343, 345, 351, 355, 375, 393, 415, 417, 425, 427, 435, 445, 453, 455, 459, 483, 505, 513, 517, 519, 537, 543, 553, 555, 559, 561, 565, 567, 573, 583, 589, 597]

def excl (n : ℕ) : Bool := cases.contains n || decide (dd n ≤ 2) || decide (dd (n + dd n) ≠ 2)

theorem excl_ok (n : ℕ) (h : excl n = true) (h1 : 2 < d n) (h2 : d (n + d n) = 2) : n ∈ cases := by
  simp only [excl, dd_eq, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact h
  · omega
  · exact absurd h2 h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e301 : (List.range 50).all (fun i => excl (301 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e351 : (List.range 50).all (fun i => excl (351 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e401 : (List.range 50).all (fun i => excl (401 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e451 : (List.range 50).all (fun i => excl (451 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e501 : (List.range 50).all (fun i => excl (501 + i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem e551 : (List.range 50).all (fun i => excl (551 + i)) = true := by decide +kernel

theorem in_cases (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) (h1 : 2 < d n) (h2 : d (n + d n) = 2) : n ∈ cases := by
  apply excl_ok n _ h1 h2
  by_cases c301 : n < 351
  · have := List.all_eq_true.mp e301 (n - 301) (List.mem_range.mpr (by omega))
    simpa [show 301 + (n - 301) = n by omega] using this
  by_cases c351 : n < 401
  · have := List.all_eq_true.mp e351 (n - 351) (List.mem_range.mpr (by omega))
    simpa [show 351 + (n - 351) = n by omega] using this
  by_cases c401 : n < 451
  · have := List.all_eq_true.mp e401 (n - 401) (List.mem_range.mpr (by omega))
    simpa [show 401 + (n - 401) = n by omega] using this
  by_cases c451 : n < 501
  · have := List.all_eq_true.mp e451 (n - 451) (List.mem_range.mpr (by omega))
    simpa [show 451 + (n - 451) = n by omega] using this
  by_cases c501 : n < 551
  · have := List.all_eq_true.mp e501 (n - 501) (List.mem_range.mpr (by omega))
    simpa [show 501 + (n - 501) = n by omega] using this
  have := List.all_eq_true.mp e551 (n - 551) (List.mem_range.mpr (by omega))
  simpa [show 551 + (n - 551) = n by omega] using this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c303 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 303 (k + p) = s 303 k :=
  cyc 303 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c309 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 309 (k + p) = s 309 k :=
  cyc 309 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c325 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 325 (k + p) = s 325 k :=
  cyc 325 1 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c327 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 327 (k + p) = s 327 k :=
  cyc 327 0 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c343 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 343 (k + p) = s 343 k :=
  cyc 343 5 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c345 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 345 (k + p) = s 345 k :=
  cyc 345 4 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c351 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 351 (k + p) = s 351 k :=
  cyc 351 3 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c355 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 355 (k + p) = s 355 k :=
  cyc 355 3 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c375 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 375 (k + p) = s 375 k :=
  cyc 375 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c393 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 393 (k + p) = s 393 k :=
  cyc 393 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c415 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 415 (k + p) = s 415 k :=
  cyc 415 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c417 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 417 (k + p) = s 417 k :=
  cyc 417 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c425 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 425 (k + p) = s 425 k :=
  cyc 425 1 3 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c427 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 427 (k + p) = s 427 k :=
  cyc 427 0 3 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c435 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 435 (k + p) = s 435 k :=
  cyc 435 2 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c445 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 445 (k + p) = s 445 k :=
  cyc 445 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c453 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 453 (k + p) = s 453 k :=
  cyc 453 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c455 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 455 (k + p) = s 455 k :=
  cyc 455 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c459 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 459 (k + p) = s 459 k :=
  cyc 459 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c483 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 483 (k + p) = s 483 k :=
  cyc 483 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c505 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 505 (k + p) = s 505 k :=
  cyc 505 0 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c513 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 513 (k + p) = s 513 k :=
  cyc 513 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c517 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 517 (k + p) = s 517 k :=
  cyc 517 2 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c519 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 519 (k + p) = s 519 k :=
  cyc 519 1 1 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c537 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 537 (k + p) = s 537 k :=
  cyc 537 1 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c543 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 543 (k + p) = s 543 k :=
  cyc 543 0 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c553 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 553 (k + p) = s 553 k :=
  cyc 553 4 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c555 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 555 (k + p) = s 555 k :=
  cyc 555 3 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c559 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 559 (k + p) = s 559 k :=
  cyc 559 3 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c561 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 561 (k + p) = s 561 k :=
  cyc 561 2 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c565 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 565 (k + p) = s 565 k :=
  cyc 565 2 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c567 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 567 (k + p) = s 567 k :=
  cyc 567 1 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c573 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 573 (k + p) = s 573 k :=
  cyc 573 1 2 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c583 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 583 (k + p) = s 583 k :=
  cyc 583 1 3 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c589 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 589 (k + p) = s 589 k :=
  cyc 589 2 3 (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem c597 : ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s 597 (k + p) = s 597 k :=
  cyc 597 1 1 (by decide) (by decide +kernel)

end A285004Range

open A285004Range in
theorem OMA.solution : OMA.R_oeis_a285004_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi h1 h2
  have hc := in_cases n lo hi h1 h2
  simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c303
  · exact c309
  · exact c325
  · exact c327
  · exact c343
  · exact c345
  · exact c351
  · exact c355
  · exact c375
  · exact c393
  · exact c415
  · exact c417
  · exact c425
  · exact c427
  · exact c435
  · exact c445
  · exact c453
  · exact c455
  · exact c459
  · exact c483
  · exact c505
  · exact c513
  · exact c517
  · exact c519
  · exact c537
  · exact c543
  · exact c553
  · exact c555
  · exact c559
  · exact c561
  · exact c565
  · exact c567
  · exact c573
  · exact c583
  · exact c589
  · exact c597
