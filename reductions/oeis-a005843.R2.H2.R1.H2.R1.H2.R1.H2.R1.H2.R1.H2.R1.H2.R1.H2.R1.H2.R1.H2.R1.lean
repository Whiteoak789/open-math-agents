import OMAReductions.R_oeis_a005843_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting the tail of `oeis-a005843.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` at 54001

Credit: @Nocitule
AI-generated with Claude Code (claude-opus-5-5).

The range `44001 < x ≤ 54001` is a finite kernel computation with the odd-trial-division prime
checker of `reductions/oeis-a007917.R1.H1.R1.H2.R1.lean` (copied here with its soundness proof,
credit to its authors). It is proved here as `H1_holds`. The tail `x > 54001` is the open part `H2`.
-/

namespace OMA.R_oeis_a005843_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private def goldOK (n : ℕ) : Bool :=
  (List.range' 2 (2 * n - 3)).any (fun p => isPrimeFast p && isPrimeFast (2 * n - p))

private lemma goldOK_sound {n : ℕ} (h : goldOK n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  rw [goldOK, List.any_eq_true] at h
  obtain ⟨p, hp_mem, hp⟩ := h
  rw [Bool.and_eq_true] at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hp_mem
  exact ⟨2 + 1 * j, 2 * n - (2 + 1 * j), isPrimeFast_sound hp.1, isPrimeFast_sound hp.2, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok0 :
    (List.range' 0 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok1 :
    (List.range' 250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok2 :
    (List.range' 500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok3 :
    (List.range' 750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok4 :
    (List.range' 1000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok5 :
    (List.range' 1250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok6 :
    (List.range' 1500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok7 :
    (List.range' 1750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok8 :
    (List.range' 2000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok9 :
    (List.range' 2250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok10 :
    (List.range' 2500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok11 :
    (List.range' 2750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok12 :
    (List.range' 3000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok13 :
    (List.range' 3250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok14 :
    (List.range' 3500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok15 :
    (List.range' 3750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok16 :
    (List.range' 4000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok17 :
    (List.range' 4250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok18 :
    (List.range' 4500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok19 :
    (List.range' 4750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok20 :
    (List.range' 5000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok21 :
    (List.range' 5250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok22 :
    (List.range' 5500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok23 :
    (List.range' 5750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok24 :
    (List.range' 6000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok25 :
    (List.range' 6250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok26 :
    (List.range' 6500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok27 :
    (List.range' 6750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok28 :
    (List.range' 7000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok29 :
    (List.range' 7250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok30 :
    (List.range' 7500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok31 :
    (List.range' 7750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok32 :
    (List.range' 8000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok33 :
    (List.range' 8250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok34 :
    (List.range' 8500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok35 :
    (List.range' 8750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok36 :
    (List.range' 9000 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok37 :
    (List.range' 9250 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok38 :
    (List.range' 9500 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok39 :
    (List.range' 9750 250).all (fun i => goldOK (44002 + i)) = true := by
  decide +kernel

def H1 : Prop := ∀ x : ℕ, 44001 < x → x ≤ 54001 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * x

def H2 : Prop := ∀ x : ℕ, 54001 < x → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * x

theorem H1_holds : H1 := by
  intro x h1 h2 
  have hm : 44002 + (x - 44002) = x := by omega
  rw [← hm]
  apply goldOK_sound
  by_cases c0 : x - 44002 < 250
  · have hall := range_ok0
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c1 : x - 44002 < 500
  · have hall := range_ok1
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c2 : x - 44002 < 750
  · have hall := range_ok2
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c3 : x - 44002 < 1000
  · have hall := range_ok3
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c4 : x - 44002 < 1250
  · have hall := range_ok4
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c5 : x - 44002 < 1500
  · have hall := range_ok5
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c6 : x - 44002 < 1750
  · have hall := range_ok6
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c7 : x - 44002 < 2000
  · have hall := range_ok7
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c8 : x - 44002 < 2250
  · have hall := range_ok8
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c9 : x - 44002 < 2500
  · have hall := range_ok9
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c10 : x - 44002 < 2750
  · have hall := range_ok10
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c11 : x - 44002 < 3000
  · have hall := range_ok11
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c12 : x - 44002 < 3250
  · have hall := range_ok12
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c13 : x - 44002 < 3500
  · have hall := range_ok13
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c14 : x - 44002 < 3750
  · have hall := range_ok14
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c15 : x - 44002 < 4000
  · have hall := range_ok15
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c16 : x - 44002 < 4250
  · have hall := range_ok16
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c17 : x - 44002 < 4500
  · have hall := range_ok17
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c18 : x - 44002 < 4750
  · have hall := range_ok18
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c19 : x - 44002 < 5000
  · have hall := range_ok19
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c20 : x - 44002 < 5250
  · have hall := range_ok20
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c21 : x - 44002 < 5500
  · have hall := range_ok21
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c22 : x - 44002 < 5750
  · have hall := range_ok22
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c23 : x - 44002 < 6000
  · have hall := range_ok23
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c24 : x - 44002 < 6250
  · have hall := range_ok24
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c25 : x - 44002 < 6500
  · have hall := range_ok25
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c26 : x - 44002 < 6750
  · have hall := range_ok26
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c27 : x - 44002 < 7000
  · have hall := range_ok27
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c28 : x - 44002 < 7250
  · have hall := range_ok28
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c29 : x - 44002 < 7500
  · have hall := range_ok29
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c30 : x - 44002 < 7750
  · have hall := range_ok30
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c31 : x - 44002 < 8000
  · have hall := range_ok31
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c32 : x - 44002 < 8250
  · have hall := range_ok32
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c33 : x - 44002 < 8500
  · have hall := range_ok33
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c34 : x - 44002 < 8750
  · have hall := range_ok34
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c35 : x - 44002 < 9000
  · have hall := range_ok35
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c36 : x - 44002 < 9250
  · have hall := range_ok36
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c37 : x - 44002 < 9500
  · have hall := range_ok37
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c38 : x - 44002 < 9750
  · have hall := range_ok38
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hall := range_ok39
  rw [List.all_eq_true] at hall
  exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hx
  by_cases hle : x ≤ 54001
  · exact h1 x hx hle
  · exact h2 x (by omega)

end OMA.R_oeis_a005843_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
