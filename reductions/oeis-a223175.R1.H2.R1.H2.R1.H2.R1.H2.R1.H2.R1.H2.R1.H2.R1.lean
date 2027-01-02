import OMAReductions.R_oeis_a223175_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting the tail of `oeis-a223175.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` at 120526

Credit: @Nocitule
AI-generated with Claude Code (claude-opus-5-5).

The range `100526 < m ≤ 120526` is a finite kernel computation: a Boolean search `chk` finds the
witnesses, using the odd-trial-division prime checker of `reductions/oeis-a007917.R1.H1.R1.H2.R1.lean`
(copied here with its soundness proof, credit to its authors), and `chk_sound` turns a successful
search into the statement. This is `H1_holds`. The tail `m > 120526` is the open part `H2`.
-/

namespace OMA.R_oeis_a223175_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 (Nat.sqrt n))

private lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    exact noOddDivUp_sound n (Nat.sqrt n) 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private def chk (m : ℕ) : Bool :=
  m % 2 == 0 || (List.range' 2 (m / 8)).any (fun q => isPrimeFast q && isPrimeFast (m - 8 * q))

private lemma chk_sound {m : ℕ} (h : chk m = true) :
    Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  intro ho _ _ _
  rw [chk, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨q, _, hq⟩
  · obtain ⟨t, ht⟩ := ho
    have : m % 2 = 0 := by simpa using h
    omega
  · rw [Bool.and_eq_true] at hq
    have hp := isPrimeFast_sound hq.2
    have h2 := hp.two_le
    exact ⟨m - 8 * q, q, hp, isPrimeFast_sound hq.1, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok0 :
    (List.range' 0 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok1 :
    (List.range' 250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok2 :
    (List.range' 500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok3 :
    (List.range' 750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok4 :
    (List.range' 1000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok5 :
    (List.range' 1250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok6 :
    (List.range' 1500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok7 :
    (List.range' 1750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok8 :
    (List.range' 2000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok9 :
    (List.range' 2250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok10 :
    (List.range' 2500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok11 :
    (List.range' 2750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok12 :
    (List.range' 3000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok13 :
    (List.range' 3250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok14 :
    (List.range' 3500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok15 :
    (List.range' 3750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok16 :
    (List.range' 4000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok17 :
    (List.range' 4250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok18 :
    (List.range' 4500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok19 :
    (List.range' 4750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok20 :
    (List.range' 5000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok21 :
    (List.range' 5250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok22 :
    (List.range' 5500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok23 :
    (List.range' 5750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok24 :
    (List.range' 6000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok25 :
    (List.range' 6250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok26 :
    (List.range' 6500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok27 :
    (List.range' 6750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok28 :
    (List.range' 7000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok29 :
    (List.range' 7250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok30 :
    (List.range' 7500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok31 :
    (List.range' 7750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok32 :
    (List.range' 8000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok33 :
    (List.range' 8250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok34 :
    (List.range' 8500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok35 :
    (List.range' 8750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok36 :
    (List.range' 9000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok37 :
    (List.range' 9250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok38 :
    (List.range' 9500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok39 :
    (List.range' 9750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok40 :
    (List.range' 10000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok41 :
    (List.range' 10250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok42 :
    (List.range' 10500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok43 :
    (List.range' 10750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok44 :
    (List.range' 11000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok45 :
    (List.range' 11250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok46 :
    (List.range' 11500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok47 :
    (List.range' 11750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok48 :
    (List.range' 12000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok49 :
    (List.range' 12250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok50 :
    (List.range' 12500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok51 :
    (List.range' 12750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok52 :
    (List.range' 13000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok53 :
    (List.range' 13250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok54 :
    (List.range' 13500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok55 :
    (List.range' 13750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok56 :
    (List.range' 14000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok57 :
    (List.range' 14250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok58 :
    (List.range' 14500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok59 :
    (List.range' 14750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok60 :
    (List.range' 15000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok61 :
    (List.range' 15250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok62 :
    (List.range' 15500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok63 :
    (List.range' 15750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok64 :
    (List.range' 16000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok65 :
    (List.range' 16250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok66 :
    (List.range' 16500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok67 :
    (List.range' 16750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok68 :
    (List.range' 17000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok69 :
    (List.range' 17250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok70 :
    (List.range' 17500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok71 :
    (List.range' 17750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok72 :
    (List.range' 18000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok73 :
    (List.range' 18250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok74 :
    (List.range' 18500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok75 :
    (List.range' 18750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok76 :
    (List.range' 19000 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok77 :
    (List.range' 19250 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok78 :
    (List.range' 19500 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok79 :
    (List.range' 19750 250).all (fun i => chk (100527 + i)) = true := by
  decide +kernel

def H1 : Prop := ∀ m : ℕ, 100526 < m → m ≤ 120526 → Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

def H2 : Prop := ∀ m : ℕ, 120526 < m → Odd m → 17 < m → m ≠ 25 → m ≠ 49 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q

theorem H1_holds : H1 := by
  intro m h1 h2
  have hm : 100527 + (m - 100527) = m := by omega
  rw [← hm]
  apply chk_sound
  by_cases c0 : m - 100527 < 250
  · have hall := range_ok0
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c1 : m - 100527 < 500
  · have hall := range_ok1
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c2 : m - 100527 < 750
  · have hall := range_ok2
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c3 : m - 100527 < 1000
  · have hall := range_ok3
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c4 : m - 100527 < 1250
  · have hall := range_ok4
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c5 : m - 100527 < 1500
  · have hall := range_ok5
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c6 : m - 100527 < 1750
  · have hall := range_ok6
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c7 : m - 100527 < 2000
  · have hall := range_ok7
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c8 : m - 100527 < 2250
  · have hall := range_ok8
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c9 : m - 100527 < 2500
  · have hall := range_ok9
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c10 : m - 100527 < 2750
  · have hall := range_ok10
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c11 : m - 100527 < 3000
  · have hall := range_ok11
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c12 : m - 100527 < 3250
  · have hall := range_ok12
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c13 : m - 100527 < 3500
  · have hall := range_ok13
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c14 : m - 100527 < 3750
  · have hall := range_ok14
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c15 : m - 100527 < 4000
  · have hall := range_ok15
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c16 : m - 100527 < 4250
  · have hall := range_ok16
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c17 : m - 100527 < 4500
  · have hall := range_ok17
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c18 : m - 100527 < 4750
  · have hall := range_ok18
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c19 : m - 100527 < 5000
  · have hall := range_ok19
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c20 : m - 100527 < 5250
  · have hall := range_ok20
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c21 : m - 100527 < 5500
  · have hall := range_ok21
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c22 : m - 100527 < 5750
  · have hall := range_ok22
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c23 : m - 100527 < 6000
  · have hall := range_ok23
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c24 : m - 100527 < 6250
  · have hall := range_ok24
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c25 : m - 100527 < 6500
  · have hall := range_ok25
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c26 : m - 100527 < 6750
  · have hall := range_ok26
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c27 : m - 100527 < 7000
  · have hall := range_ok27
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c28 : m - 100527 < 7250
  · have hall := range_ok28
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c29 : m - 100527 < 7500
  · have hall := range_ok29
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c30 : m - 100527 < 7750
  · have hall := range_ok30
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c31 : m - 100527 < 8000
  · have hall := range_ok31
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c32 : m - 100527 < 8250
  · have hall := range_ok32
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c33 : m - 100527 < 8500
  · have hall := range_ok33
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c34 : m - 100527 < 8750
  · have hall := range_ok34
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c35 : m - 100527 < 9000
  · have hall := range_ok35
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c36 : m - 100527 < 9250
  · have hall := range_ok36
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c37 : m - 100527 < 9500
  · have hall := range_ok37
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c38 : m - 100527 < 9750
  · have hall := range_ok38
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c39 : m - 100527 < 10000
  · have hall := range_ok39
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c40 : m - 100527 < 10250
  · have hall := range_ok40
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c41 : m - 100527 < 10500
  · have hall := range_ok41
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c42 : m - 100527 < 10750
  · have hall := range_ok42
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c43 : m - 100527 < 11000
  · have hall := range_ok43
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c44 : m - 100527 < 11250
  · have hall := range_ok44
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c45 : m - 100527 < 11500
  · have hall := range_ok45
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c46 : m - 100527 < 11750
  · have hall := range_ok46
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c47 : m - 100527 < 12000
  · have hall := range_ok47
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c48 : m - 100527 < 12250
  · have hall := range_ok48
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c49 : m - 100527 < 12500
  · have hall := range_ok49
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c50 : m - 100527 < 12750
  · have hall := range_ok50
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c51 : m - 100527 < 13000
  · have hall := range_ok51
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c52 : m - 100527 < 13250
  · have hall := range_ok52
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c53 : m - 100527 < 13500
  · have hall := range_ok53
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c54 : m - 100527 < 13750
  · have hall := range_ok54
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c55 : m - 100527 < 14000
  · have hall := range_ok55
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c56 : m - 100527 < 14250
  · have hall := range_ok56
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c57 : m - 100527 < 14500
  · have hall := range_ok57
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c58 : m - 100527 < 14750
  · have hall := range_ok58
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c59 : m - 100527 < 15000
  · have hall := range_ok59
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c60 : m - 100527 < 15250
  · have hall := range_ok60
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c61 : m - 100527 < 15500
  · have hall := range_ok61
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c62 : m - 100527 < 15750
  · have hall := range_ok62
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c63 : m - 100527 < 16000
  · have hall := range_ok63
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c64 : m - 100527 < 16250
  · have hall := range_ok64
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c65 : m - 100527 < 16500
  · have hall := range_ok65
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c66 : m - 100527 < 16750
  · have hall := range_ok66
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c67 : m - 100527 < 17000
  · have hall := range_ok67
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c68 : m - 100527 < 17250
  · have hall := range_ok68
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c69 : m - 100527 < 17500
  · have hall := range_ok69
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c70 : m - 100527 < 17750
  · have hall := range_ok70
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c71 : m - 100527 < 18000
  · have hall := range_ok71
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c72 : m - 100527 < 18250
  · have hall := range_ok72
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c73 : m - 100527 < 18500
  · have hall := range_ok73
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c74 : m - 100527 < 18750
  · have hall := range_ok74
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c75 : m - 100527 < 19000
  · have hall := range_ok75
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c76 : m - 100527 < 19250
  · have hall := range_ok76
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c77 : m - 100527 < 19500
  · have hall := range_ok77
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c78 : m - 100527 < 19750
  · have hall := range_ok78
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hall := range_ok79
  rw [List.all_eq_true] at hall
  exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem main : H1 → H2 → OMA.R_oeis_a223175_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hv
  by_cases hle : m ≤ 120526
  · exact h1 m hv hle
  · exact h2 m (by omega)

end OMA.R_oeis_a223175_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
