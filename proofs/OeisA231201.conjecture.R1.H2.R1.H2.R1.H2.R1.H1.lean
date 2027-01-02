import OMAReductions.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA231201.conjecture.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA231201.conjecture.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @wholien (Lucas certificate framework and packed witness checker)
-- Binary powering and Lucas criterion originally from the merged reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
-- New witnesses and Pratt certificates for 329 < m ≤ 658.

namespace CubePratt231201

open ZMod (val)
open List (all_eq_true mem_cons not_mem_nil range')

-- Binary powering and Lucas criterion from the merged A155860 reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) 
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) (h1 : 1 < p) (hf : factors.prod = p - 1) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.1 hq)
      (fun b hb => Nat.prime_iff.1 (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 5000) && (range' 2 69).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem trial_prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hb : p.minFac < 71 := by nlinarith
  have hm : p.minFac < p := by nlinarith
  have hd := all_eq_true.mp hall p.minFac (by rw [List.mem_range'_1]; omega)
  exact (of_decide_eq_true hd).resolve_left (not_le.2 hm) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))


private lemma nil_prime : ∀ q ∈ ([] : List ℕ), q.Prime := fun _ h => absurd h List.not_mem_nil

private lemma cons_prime {q : ℕ} {l : List ℕ} (hq : q.Prime) (hl : ∀ r ∈ l, r.Prime) :
    ∀ r ∈ q :: l, r.Prime := by
  intro r hr
  rcases mem_cons.mp hr with rfl | hr
  · exact hq
  · exact hl r hr

private lemma small_prime {l : List ℕ} (h : l.all trial = true) : ∀ r ∈ l, r.Prime :=
  fun r hr => trial_prime (all_eq_true.mp h r hr)

private theorem pr5153 : Nat.Prime 5153 :=
  lucas_prime _ 5 [2,2,2,2,2,7,23] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr281474976711281 : Nat.Prime 281474976711281 :=
  lucas_prime _ 3 [5153,2,2,2,2,5,11,43,359,4021] (cons_prime pr5153 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17047 : Nat.Prime 17047 :=
  lucas_prime _ 3 [2,3,3,947] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr9851 : Nat.Prime 9851 :=
  lucas_prime _ 2 [2,5,5,197] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr177319 : Nat.Prime 177319 :=
  lucas_prime _ 3 [9851,2,3,3] (cons_prime pr9851 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2494553 : Nat.Prime 2494553 :=
  lucas_prime _ 3 [2,2,2,163,1913] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr203186330957 : Nat.Prime 203186330957 :=
  lucas_prime _ 2 [2494553,2,2,7,2909] (cons_prime pr2494553 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr72057594037928567 : Nat.Prime 72057594037928567 :=
  lucas_prime _ 5 [177319,203186330957,2] (cons_prime pr177319 (cons_prime pr203186330957 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6133 : Nat.Prime 6133 :=
  lucas_prime _ 5 [2,2,3,7,73] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4194973 : Nat.Prime 4194973 :=
  lucas_prime _ 6 [6133,2,2,3,3,19] (cons_prime pr6133 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66221 : Nat.Prime 66221 :=
  lucas_prime _ 2 [2,2,5,7,11,43] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr9733 : Nat.Prime 9733 :=
  lucas_prime _ 2 [2,2,3,811] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr268436141 : Nat.Prime 268436141 :=
  lucas_prime _ 10 [9733,2,2,5,7,197] (cons_prime pr9733 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr7639 : Nat.Prime 7639 :=
  lucas_prime _ 7 [2,3,19,67] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr885222599 : Nat.Prime 885222599 :=
  lucas_prime _ 7 [7639,2,13,4457] (cons_prime pr7639 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4622632411979 : Nat.Prime 4622632411979 :=
  lucas_prime _ 2 [885222599,2,7,373] (cons_prime pr885222599 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr12009599006321443 : Nat.Prime 12009599006321443 :=
  lucas_prime _ 2 [4622632411979,2,3,433] (cons_prime pr4622632411979 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr72057594037928659 : Nat.Prime 72057594037928659 :=
  lucas_prime _ 2 [12009599006321443,2,3] (cons_prime pr12009599006321443 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17159 : Nat.Prime 17159 :=
  lucas_prime _ 7 [2,23,373] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr262957 : Nat.Prime 262957 :=
  lucas_prime _ 2 [2,2,3,17,1289] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1073742671 : Nat.Prime 1073742671 :=
  lucas_prime _ 7 [2,5,7,11,13,67,1601] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr56681 : Nat.Prime 56681 :=
  lucas_prime _ 3 [2,2,2,5,13,109] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr68719477591 : Nat.Prime 68719477591 :=
  lucas_prime _ 7 [56681,2,3,3,5,19,709] (cons_prime pr56681 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr263023 : Nat.Prime 263023 :=
  lucas_prime _ 3 [2,3,59,743] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr174799 : Nat.Prime 174799 :=
  lucas_prime _ 6 [2,3,3,3,3,13,83] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr699197 : Nat.Prime 699197 :=
  lucas_prime _ 2 [174799,2,2] (cons_prime pr174799 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4195183 : Nat.Prime 4195183 :=
  lucas_prime _ 3 [699197,2,3] (cons_prime pr699197 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66431 : Nat.Prime 66431 :=
  lucas_prime _ 7 [2,5,7,13,73] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17291 : Nat.Prime 17291 :=
  lucas_prime _ 6 [2,5,7,13,19] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8389061 : Nat.Prime 8389061 :=
  lucas_prime _ 2 [2,2,5,101,4153] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr16778123 : Nat.Prime 16778123 :=
  lucas_prime _ 2 [8389061,2] (cons_prime pr8389061 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66463 : Nat.Prime 66463 :=
  lucas_prime _ 10 [2,3,11,19,53] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17317 : Nat.Prime 17317 :=
  lucas_prime _ 2 [2,2,3,3,13,37] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4195231 : Nat.Prime 4195231 :=
  lucas_prime _ 3 [2,3,5,13,31,347] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8663 : Nat.Prime 8663 :=
  lucas_prime _ 5 [2,61,71] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17327 : Nat.Prime 17327 :=
  lucas_prime _ 5 [8663,2] (cons_prime pr8663 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5051 : Nat.Prime 5051 :=
  lucas_prime _ 2 [2,5,5,101] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr7951 : Nat.Prime 7951 :=
  lucas_prime _ 6 [2,3,5,5,53] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1049533 : Nat.Prime 1049533 :=
  lucas_prime _ 2 [7951,2,2,3,11] (cons_prime pr7951 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr33679 : Nat.Prime 33679 :=
  lucas_prime _ 3 [2,3,3,1871] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr108457 : Nat.Prime 108457 :=
  lucas_prime _ 5 [2,2,2,3,4519] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr18014398509482917 : Nat.Prime 18014398509482917 :=
  lucas_prime _ 5 [33679,108457,2,2,3,113,3637] (cons_prime pr33679 (cons_prime pr108457 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr10331 : Nat.Prime 10331 :=
  lucas_prime _ 2 [2,5,1033] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr112363 : Nat.Prime 112363 :=
  lucas_prime _ 2 [2,3,61,307] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr25089534271 : Nat.Prime 25089534271 :=
  lucas_prime _ 3 [112363,2,3,3,3,5,827] (cons_prime pr112363 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr72057594037928879 : Nat.Prime 72057594037928879 :=
  lucas_prime _ 7 [10331,25089534271,2,139] (cons_prime pr10331 (cons_prime pr25089534271 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5107 : Nat.Prime 5107 :=
  lucas_prime _ 2 [2,3,23,37] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5147 : Nat.Prime 5147 :=
  lucas_prime _ 2 [2,31,83] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr61681 : Nat.Prime 61681 :=
  lucas_prime _ 29 [2,2,2,2,3,5,257] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr549219466753 : Nat.Prime 549219466753 :=
  lucas_prime _ 7 [61681,2,2,2,2,2,2,2,2,2,3,11,17,31] (cons_prime pr61681 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1125899906843651 : Nat.Prime 1125899906843651 :=
  lucas_prime _ 2 [549219466753,2,5,5,41] (cons_prime pr549219466753 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5167 : Nat.Prime 5167 :=
  lucas_prime _ 6 [2,3,3,7,41] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5171 : Nat.Prime 5171 :=
  lucas_prime _ 2 [2,5,11,47] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr372833 : Nat.Prime 372833 :=
  lucas_prime _ 3 [2,2,2,2,2,61,191] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr67109941 : Nat.Prime 67109941 :=
  lucas_prime _ 7 [372833,2,2,3,3,5] (cons_prime pr372833 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr16657 : Nat.Prime 16657 :=
  lucas_prime _ 5 [2,2,2,2,3,347] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66629 : Nat.Prime 66629 :=
  lucas_prime _ 2 [16657,2,2] (cons_prime pr16657 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr263257 : Nat.Prime 263257 :=
  lucas_prime _ 5 [2,2,2,3,7,1567] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr917729 : Nat.Prime 917729 :=
  lucas_prime _ 3 [2,2,2,2,2,7,17,241] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1073742931 : Nat.Prime 1073742931 :=
  lucas_prime _ 2 [917729,2,3,3,5,13] (cons_prime pr917729 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr7207 : Nat.Prime 7207 :=
  lucas_prime _ 3 [2,3,1201] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr4294968409 : Nat.Prime 4294968409 :=
  lucas_prime _ 22 [7207,2,2,2,3,3,3,31,89] (cons_prime pr7207 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5237 : Nat.Prime 5237 :=
  lucas_prime _ 3 [2,2,7,11,17] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr12959 : Nat.Prime 12959 :=
  lucas_prime _ 7 [2,11,19,31] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr25919 : Nat.Prime 25919 :=
  lucas_prime _ 11 [12959,2] (cons_prime pr12959 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr89381 : Nat.Prime 89381 :=
  lucas_prime _ 2 [2,2,5,41,109] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8044291 : Nat.Prime 8044291 :=
  lucas_prime _ 2 [89381,2,3,3,5] (cons_prime pr89381 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr48265747 : Nat.Prime 48265747 :=
  lucas_prime _ 5 [8044291,2,3] (cons_prime pr8044291 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr37529996894791 : Nat.Prime 37529996894791 :=
  lucas_prime _ 7 [25919,48265747,2,3,5] (cons_prime pr25919 (cons_prime pr48265747 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1125899906843731 : Nat.Prime 1125899906843731 :=
  lucas_prime _ 10 [37529996894791,2,3,5] (cons_prime pr37529996894791 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr66683 : Nat.Prime 66683 :=
  lucas_prime _ 5 [2,7,11,433] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr263293 : Nat.Prime 263293 :=
  lucas_prime _ 2 [2,2,3,37,593] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5261 : Nat.Prime 5261 :=
  lucas_prime _ 2 [2,2,5,263] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr44797 : Nat.Prime 44797 :=
  lucas_prime _ 2 [2,2,3,3733] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6525373 : Nat.Prime 6525373 :=
  lucas_prime _ 2 [2,2,3,7,131,593] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr9829 : Nat.Prime 9829 :=
  lucas_prime _ 10 [2,2,3,3,3,7,13] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1574487853 : Nat.Prime 1574487853 :=
  lucas_prime _ 2 [9829,2,2,3,7,1907] (cons_prime pr9829 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr11959 : Nat.Prime 11959 :=
  lucas_prime _ 3 [2,3,1993] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr260227841 : Nat.Prime 260227841 :=
  lucas_prime _ 3 [11959,2,2,2,2,2,2,2,2,5,17] (cons_prime pr11959 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr3122734093 : Nat.Prime 3122734093 :=
  lucas_prime _ 2 [260227841,2,2,3] (cons_prime pr260227841 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1859281 : Nat.Prime 1859281 :=
  lucas_prime _ 11 [2,2,2,2,3,5,61,127] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr163921301 : Nat.Prime 163921301 :=
  lucas_prime _ 2 [2,2,5,5,397,4129] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr609551520889163 : Nat.Prime 609551520889163 :=
  lucas_prime _ 2 [1859281,163921301,2] (cons_prime pr1859281 (cons_prime pr163921301 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr3657309125334979 : Nat.Prime 3657309125334979 :=
  lucas_prime _ 2 [609551520889163,2,3] (cons_prime pr609551520889163 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr766247770432944429179173513575154591809369561091801589 : Nat.Prime 766247770432944429179173513575154591809369561091801589 :=
  lucas_prime _ 2 [44797,6525373,1574487853,3122734093,3657309125334979,2,2,7,7,7,11,13,743] (cons_prime pr44797 (cons_prime pr6525373 (cons_prime pr1574487853 (cons_prime pr3122734093 (cons_prime pr3657309125334979 (small_prime (by decide +kernel))))))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1532495540865888858358347027150309183618739122183603179 : Nat.Prime 1532495540865888858358347027150309183618739122183603179 :=
  lucas_prime _ 2 [766247770432944429179173513575154591809369561091801589,2] (cons_prime pr766247770432944429179173513575154591809369561091801589 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr6389 : Nat.Prime 6389 :=
  lucas_prime _ 2 [2,2,1597] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr498343 : Nat.Prime 498343 :=
  lucas_prime _ 3 [6389,2,3,13] (cons_prime pr6389 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr77741509 : Nat.Prime 77741509 :=
  lucas_prime _ 2 [498343,2,2,3,13] (cons_prime pr498343 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1177681 : Nat.Prime 1177681 :=
  lucas_prime _ 11 [2,2,2,2,3,5,7,701] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr8521 : Nat.Prime 8521 :=
  lucas_prime _ 13 [2,2,2,3,5,71] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr23262331 : Nat.Prime 23262331 :=
  lucas_prime _ 7 [8521,2,3,5,7,13] (cons_prime pr8521 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr382961 : Nat.Prime 382961 :=
  lucas_prime _ 3 [2,2,2,2,5,4787] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr25275427 : Nat.Prime 25275427 :=
  lucas_prime _ 3 [382961,2,3,11] (cons_prime pr382961 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr53230049263 : Nat.Prime 53230049263 :=
  lucas_prime _ 3 [25275427,2,3,3,3,3,13] (cons_prime pr25275427 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5833077664869592771156373 : Nat.Prime 5833077664869592771156373 :=
  lucas_prime _ 2 [1177681,23262331,53230049263,2,2] (cons_prime pr1177681 (cons_prime pr23262331 (cons_prime pr53230049263 (small_prime (by decide +kernel))))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr2720833558686950581471128671921143 : Nat.Prime 2720833558686950581471128671921143 :=
  lucas_prime _ 3 [77741509,5833077664869592771156373,2,3] (cons_prime pr77741509 (cons_prime pr5833077664869592771156373 (small_prime (by decide +kernel)))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr941408411305684901189010520484715479 : Nat.Prime 941408411305684901189010520484715479 :=
  lucas_prime _ 7 [2720833558686950581471128671921143,2,173] (cons_prime pr2720833558686950581471128671921143 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr87112285931760246646623899502532662133787 : Nat.Prime 87112285931760246646623899502532662133787 :=
  lucas_prime _ 2 [941408411305684901189010520484715479,2,13,3559] (cons_prime pr941408411305684901189010520484715479 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5279 : Nat.Prime 5279 :=
  lucas_prime _ 7 [2,7,13,29] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5281 : Nat.Prime 5281 :=
  lucas_prime _ 7 [2,2,2,2,2,3,5,11] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17579 : Nat.Prime 17579 :=
  lucas_prime _ 2 [2,11,17,47] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr5297 : Nat.Prime 5297 :=
  lucas_prime _ 3 [2,2,2,2,331] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr131231 : Nat.Prime 131231 :=
  lucas_prime _ 7 [2,5,11,1193] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr1049849 : Nat.Prime 1049849 :=
  lucas_prime _ 3 [131231,2,2,2] (cons_prime pr131231 (small_prime (by decide +kernel))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem pr17683 : Nat.Prime 17683 :=
  lucas_prime _ 5 [2,3,7,421] (small_prime (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def large : List ℕ := [5051,5107,5147,5167,5171,5237,5261,5279,5281,5297,17047,17159,17291,17317,17327,17579,17683,66221,66431,66463,66629,66683,262957,263023,263257,263293,1049533,1049849,4194973,4195183,4195231,16778123,67109941,268436141,1073742671,1073742931,4294968409,68719477591,281474976711281,1125899906843651,1125899906843731,18014398509482917,72057594037928567,72057594037928659,72057594037928879,87112285931760246646623899502532662133787,1532495540865888858358347027150309183618739122183603179]

private theorem large_prime : ∀ p ∈ large, Nat.Prime p :=
  (cons_prime pr5051 (cons_prime pr5107 (cons_prime pr5147 (cons_prime pr5167 (cons_prime pr5171 (cons_prime pr5237 (cons_prime pr5261 (cons_prime pr5279 (cons_prime pr5281 (cons_prime pr5297 (cons_prime pr17047 (cons_prime pr17159 (cons_prime pr17291 (cons_prime pr17317 (cons_prime pr17327 (cons_prime pr17579 (cons_prime pr17683 (cons_prime pr66221 (cons_prime pr66431 (cons_prime pr66463 (cons_prime pr66629 (cons_prime pr66683 (cons_prime pr262957 (cons_prime pr263023 (cons_prime pr263257 (cons_prime pr263293 (cons_prime pr1049533 (cons_prime pr1049849 (cons_prime pr4194973 (cons_prime pr4195183 (cons_prime pr4195231 (cons_prime pr16778123 (cons_prime pr67109941 (cons_prime pr268436141 (cons_prime pr1073742671 (cons_prime pr1073742931 (cons_prime pr4294968409 (cons_prime pr68719477591 (cons_prime pr281474976711281 (cons_prime pr1125899906843651 (cons_prime pr1125899906843731 (cons_prime pr18014398509482917 (cons_prime pr72057594037928567 (cons_prime pr72057594037928659 (cons_prime pr72057594037928879 (cons_prime pr87112285931760246646623899502532662133787 (cons_prime pr1532495540865888858358347027150309183618739122183603179 nil_prime)))))))))))))))))))))))))))))))))))))))))))))))

-- The eight bits at offset 8*m give the exponent index k.
private def packed : ℕ := 0x10603010100020000040009010000010300010000040102010102020400040403020002020302010002020000010300010100050006040103010005050400014300590100050102020008020700011802050000040f0201010e020308020003020003010002010700010c0004010002000005000501011801030204000205000001030301000002030301000202000001040501000004040001000202011b01000202001a0103000109000201000500020201060103000a06000701000400020b01000103060200030207000100030a01080104110204000200000e0005010105010400040000020002010103010300050408020000020000010103010000020302010100050306040003021b05010300020002020100010002020005010300010003040002010003010300010d020400030207000104020a001b020400010600170002050103000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def check (m : ℕ) : Bool :=
  let k := (packed >>> (8 * m)) % 256
  let j := (m - k) / 3
  let e := (m - k) % 3
  let p := 4 ^ (k + 1) + (6 * j + 1 + 2 * e)
  decide (m = k + 3 * j + e ∧ e < 2 ∧ (p ∈ large ∨ trial p = true))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem verified : (range' 330 329).all check = true := by decide +kernel

theorem solve : OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  have h := all_eq_true.mp verified m (by rw [List.mem_range'_1]; omega)
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨heq, he, hp⟩ := h
  let k := (packed >>> (8 * m)) % 256
  refine ⟨k, (m - k) / 3, ⟨(m - k) % 3, he⟩, heq, ?_⟩
  exact hp.elim (large_prime _) trial_prime

end CubePratt231201

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := CubePratt231201.solve
