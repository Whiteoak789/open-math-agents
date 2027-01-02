import OMAReductions.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1

-- Step oeis-a050412.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification that no odd n = 1 mod 6 with 300 < n <= 600 is a Riesel number, https://oeis.org/A050412.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a233204.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356567)
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.

namespace A050412Range

def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

def small (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 16384) &&
    (List.range 126).all fun i => decide (i+2 < n → ¬ i+2 ∣ n)

lemma small_ok (n : ℕ) (h : small n = true) : n.Prime := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, fun d hd hs => ?_⟩
  have hlt := Nat.sqrt_lt_self h.1.1
  have hmax : Nat.sqrt n < 128 := Nat.sqrt_lt.mpr (by omega)
  simpa only [Nat.sub_add_cancel hd] using h.2 (d - 2) (by omega) (by omega)

inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^48) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 48 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 48 ((n-1)/f.1) % n ≠ 1)

theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 48 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 48 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he



theorem answer (n j p : ℕ) (he : n * (4 ^ j * 2) - 1 = p) (hp : p.Prime) :
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1) := by
  subst he
  exact ⟨j, hp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases50 (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 59) :
    ∃ j : ℕ, Nat.Prime ((6 * i + 1) * (4 ^ j * 2) - 1) := by
  interval_cases i
  · exact answer 301 0 601 (by decide +kernel) (check_ok 16 601 s (by decide +kernel))
  · exact answer 307 0 613 (by decide +kernel) (check_ok 16 613 s (by decide +kernel))
  · exact answer 313 1 2503 (by decide +kernel) (check_ok 16 2503 s (by decide +kernel))
  · exact answer 319 1 2551 (by decide +kernel) (check_ok 16 2551 s (by decide +kernel))
  · exact answer 325 2 10399 (by decide +kernel) (check_ok 16 10399 s (by decide +kernel))
  · exact answer 331 0 661 (by decide +kernel) (check_ok 16 661 s (by decide +kernel))
  · exact answer 337 0 673 (by decide +kernel) (check_ok 16 673 s (by decide +kernel))
  · exact answer 343 11 2877292543 (by decide +kernel) (check_ok 16 2877292543 (c 5 [(2, 1, s), (3, 1, s), (467, 1, s), (643, 1, s), (1597, 1, s)]) (by decide +kernel))
  · exact answer 349 1 2791 (by decide +kernel) (check_ok 16 2791 s (by decide +kernel))
  · exact answer 355 0 709 (by decide +kernel) (check_ok 16 709 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases60 (i : ℕ) (lo : 60 ≤ i) (hi : i ≤ 69) :
    ∃ j : ℕ, Nat.Prime ((6 * i + 1) * (4 ^ j * 2) - 1) := by
  interval_cases i
  · exact answer 361 1 2887 (by decide +kernel) (check_ok 16 2887 s (by decide +kernel))
  · exact answer 367 0 733 (by decide +kernel) (check_ok 16 733 s (by decide +kernel))
  · exact answer 373 3 47743 (by decide +kernel) (check_ok 16 47743 (c 3 [(2, 1, s), (3, 1, s), (73, 1, s), (109, 1, s)]) (by decide +kernel))
  · exact answer 379 0 757 (by decide +kernel) (check_ok 16 757 s (by decide +kernel))
  · exact answer 385 0 769 (by decide +kernel) (check_ok 16 769 s (by decide +kernel))
  · exact answer 391 2 12511 (by decide +kernel) (check_ok 16 12511 s (by decide +kernel))
  · exact answer 397 2 12703 (by decide +kernel) (check_ok 16 12703 s (by decide +kernel))
  · exact answer 403 5 825343 (by decide +kernel) (check_ok 16 825343 (c 6 [(2, 1, s), (3, 1, s), (7, 1, s), (43, 1, s), (457, 1, s)]) (by decide +kernel))
  · exact answer 409 1 3271 (by decide +kernel) (check_ok 16 3271 s (by decide +kernel))
  · exact answer 415 0 829 (by decide +kernel) (check_ok 16 829 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases70 (i : ℕ) (lo : 70 ≤ i) (hi : i ≤ 79) :
    ∃ j : ℕ, Nat.Prime ((6 * i + 1) * (4 ^ j * 2) - 1) := by
  interval_cases i
  · exact answer 421 3 53887 (by decide +kernel) (check_ok 16 53887 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (1283, 1, s)]) (by decide +kernel))
  · exact answer 427 0 853 (by decide +kernel) (check_ok 16 853 s (by decide +kernel))
  · exact answer 433 1 3463 (by decide +kernel) (check_ok 16 3463 s (by decide +kernel))
  · exact answer 439 0 877 (by decide +kernel) (check_ok 16 877 s (by decide +kernel))
  · exact answer 445 1 3559 (by decide +kernel) (check_ok 16 3559 s (by decide +kernel))
  · exact answer 451 1 3607 (by decide +kernel) (check_ok 16 3607 s (by decide +kernel))
  · exact answer 457 4 233983 (by decide +kernel) (check_ok 16 233983 (c 3 [(2, 1, s), (3, 3, s), (7, 1, s), (619, 1, s)]) (by decide +kernel))
  · exact answer 463 3 59263 (by decide +kernel) (check_ok 16 59263 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (17, 1, s), (83, 1, s)]) (by decide +kernel))
  · exact answer 469 0 937 (by decide +kernel) (check_ok 16 937 s (by decide +kernel))
  · exact answer 475 2 15199 (by decide +kernel) (check_ok 16 15199 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases80 (i : ℕ) (lo : 80 ≤ i) (hi : i ≤ 89) :
    ∃ j : ℕ, Nat.Prime ((6 * i + 1) * (4 ^ j * 2) - 1) := by
  interval_cases i
  · exact answer 481 1 3847 (by decide +kernel) (check_ok 16 3847 s (by decide +kernel))
  · exact answer 487 2 15583 (by decide +kernel) (check_ok 16 15583 s (by decide +kernel))
  · exact answer 493 1 3943 (by decide +kernel) (check_ok 16 3943 s (by decide +kernel))
  · exact answer 499 0 997 (by decide +kernel) (check_ok 16 997 s (by decide +kernel))
  · exact answer 505 0 1009 (by decide +kernel) (check_ok 16 1009 s (by decide +kernel))
  · exact answer 511 0 1021 (by decide +kernel) (check_ok 16 1021 s (by decide +kernel))
  · exact answer 517 0 1033 (by decide +kernel) (check_ok 16 1033 s (by decide +kernel))
  · exact answer 523 3 66943 (by decide +kernel) (check_ok 16 66943 (c 3 [(2, 1, s), (3, 2, s), (3719, 1, s)]) (by decide +kernel))
  · exact answer 529 1 4231 (by decide +kernel) (check_ok 16 4231 s (by decide +kernel))
  · exact answer 535 0 1069 (by decide +kernel) (check_ok 16 1069 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases90 (i : ℕ) (lo : 90 ≤ i) (hi : i ≤ 99) :
    ∃ j : ℕ, Nat.Prime ((6 * i + 1) * (4 ^ j * 2) - 1) := by
  interval_cases i
  · exact answer 541 1 4327 (by decide +kernel) (check_ok 16 4327 s (by decide +kernel))
  · exact answer 547 0 1093 (by decide +kernel) (check_ok 16 1093 s (by decide +kernel))
  · exact answer 553 1 4423 (by decide +kernel) (check_ok 16 4423 s (by decide +kernel))
  · exact answer 559 0 1117 (by decide +kernel) (check_ok 16 1117 s (by decide +kernel))
  · exact answer 565 0 1129 (by decide +kernel) (check_ok 16 1129 s (by decide +kernel))
  · exact answer 571 1 4567 (by decide +kernel) (check_ok 16 4567 s (by decide +kernel))
  · exact answer 577 0 1153 (by decide +kernel) (check_ok 16 1153 s (by decide +kernel))
  · exact answer 583 1 4663 (by decide +kernel) (check_ok 16 4663 s (by decide +kernel))
  · exact answer 589 3 75391 (by decide +kernel) (check_ok 16 75391 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (359, 1, s)]) (by decide +kernel))
  · exact answer 595 1 4759 (by decide +kernel) (check_ok 16 4759 s (by decide +kernel))

end A050412Range

open A050412Range in
theorem OMA.solution : OMA.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hodd hmod _
  obtain ⟨i, rfl⟩ : ∃ i, n = 6 * i + 1 := ⟨n / 6, by rw [Nat.odd_iff] at hodd; omega⟩
  by_cases hb50 : i ≤ 59
  · exact cases50 i (by omega) hb50
  by_cases hb60 : i ≤ 69
  · exact cases60 i (by omega) hb60
  by_cases hb70 : i ≤ 79
  · exact cases70 i (by omega) hb70
  by_cases hb80 : i ≤ 89
  · exact cases80 i (by omega) hb80
  exact cases90 i (by omega) (by omega)
