import OMAReductions.R_oeis_a370500_R1_H1_R1
import Mathlib

/-!
For the surjectivity branch of #247166 by @thread3d, it suffices to
control primes and prime powers. A large base keeps a missing number
coprime to the current term. The exponent supplies the common factor
of the two factor sums.

Source: https://oeis.org/A370500 (Scott R. Shannon).
Statement by Sudharsan Rajendiran. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a370500_R1_H1_R1_H2_R1

open OMA.S_oeis_a370500

private lemma keep {k s t : ℕ} (h : s ≤ t) (hk : k ∈ terms s) : k ∈ terms t := by
  induction t, h using Nat.le_induction with
  | base => exact hk
  | succ t _ ih => exact List.mem_cons_of_mem _ ih

private lemma size (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma observed {m t : ℕ} (h : m ∈ terms t) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr h)
  have bound : i < t+2 := by simpa [size] using hi
  have stable (s u : ℕ) (hsu : s ≤ u) (hs : i < s+2) :
      (terms u).reverse.getD i 0 = (terms s).reverse.getD i 0 := by
    induction u, hsu using Nat.le_induction with
    | base => rfl
    | succ u hu ih =>
      rw [terms, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, size]; omega), ih]
  refine ⟨i+1, by omega, ?_⟩
  have eq : (terms t).reverse.getD i 0 = m := by
    rw [List.getD_eq_getElem _ _ hi, he]
  change (terms (i+1)).reverse.getD i 0 = m
  rcases le_total t (i+1) with ht | ht
  · exact (stable _ _ ht bound).trans eq
  · exact (stable _ _ ht (by omega)).symm.trans eq

private lemma factor (k : ℕ) : ∃ r : ℕ, r.Prime ∧ r ∣ sopfr k := by
  have h : sopfr k ≠ 1 := by
    unfold sopfr
    cases e : k.primeFactorsList with
    | nil => simp
    | cons p ps =>
      have hp := (Nat.prime_of_mem_primeFactorsList (n := k) (p := p) (by simp [e])).two_le
      rw [List.sum_cons]
      omega
  exact ⟨_, Nat.minFac_prime h, Nat.minFac_dvd _⟩

private lemma force {k j q r : ℕ} (hk : 0 < k) (hq : q.Prime) (hb : k < q)
    (hr : r.Prime) (hd : r ∣ sopfr k) (head : (terms j).headD 0 = q ^ r)
    (prev : ∀ i, 0 < i → i < k → i ∈ terms j) : k ∈ terms (j+1) := by
  by_cases seen : k ∈ terms j
  · exact keep (Nat.le_succ j) seen
  let S := {i : ℕ | 0 < i ∧ i ∉ terms j ∧ Nat.Coprime i ((terms j).headD 0) ∧
    ¬ Nat.Coprime (sopfr i) (sopfr ((terms j).headD 0))}
  have ok : k ∈ S := by
    refine ⟨hk, seen, ?_, ?_⟩
    · rw [head]
      have h := hq.coprime_iff_not_dvd.mpr (show ¬ q ∣ k from fun d => hb.not_ge (Nat.le_of_dvd hk d))
      exact h.symm.pow_right r
    · rw [head]
      have d : r ∣ sopfr (q ^ r) := by
        simp [sopfr, hq.primeFactorsList_pow, List.sum_replicate]
      intro h
      have e := Nat.dvd_gcd hd d
      rw [h.gcd_eq_one] at e
      exact hr.ne_one (Nat.dvd_one.mp e)
  have mem : sInf S ∈ S := Nat.sInf_mem ⟨k, ok⟩
  have he : sInf S = k :=
    le_antisymm (Nat.sInf_le ok) (le_of_not_gt fun lt => mem.2.1 (prev _ mem.1 lt))
  rw [terms]
  exact List.mem_cons.mpr (Or.inl he.symm)

/-- Every prime occurs in a finite prefix. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → ∃ t, r ∈ terms t

/-- For each prime already seen, arbitrarily late terms include
powers with that exponent and arbitrarily large prime bases. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → ∀ t, r ∈ terms t → ∀ B : ℕ,
    ∃ j q : ℕ, B ≤ j ∧ B < q ∧ q.Prime ∧ (terms j).headD 0 = q ^ r

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1_H1_R1.H2 := by
  intro primes powers
  have cover (m : ℕ) : ∃ t, ∀ k, 0 < k → k ≤ m → k ∈ terms t := by
    induction m with
    | zero => exact ⟨0, fun k hk le => by omega⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨r, hr, hd⟩ := factor (m+1)
      obtain ⟨t, ht⟩ := primes r hr
      obtain ⟨j, q, hj, hb, hq, head⟩ := powers r hr t ht (s+m+1)
      have small : ∀ k, 0 < k → k < m+1 → k ∈ terms j :=
        fun k pos lt => keep (by omega) (hs k pos (by omega))
      refine ⟨j+1, fun k pos le => ?_⟩
      rcases le.eq_or_lt with rfl | lt
      · exact force pos hq (by omega) hr hd head small
      · exact keep (Nat.le_succ j) (small k pos lt)
  intro m hm
  obtain ⟨t, ht⟩ := cover m
  exact observed (ht m hm le_rfl)

end OMA.R_oeis_a370500_R1_H1_R1_H2_R1
