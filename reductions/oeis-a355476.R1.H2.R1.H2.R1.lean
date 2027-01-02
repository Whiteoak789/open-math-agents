import OMAReductions.R_oeis_a355476_R1_H2_R1
import Mathlib

/-!
For the prefix bound in #302135 by @HoganV, charge a strict record
to the value x immediately before it. At rank k ≥ 3 the prefix already
contains (k-1)x by the parent's intermediate lemma. So the new maximum
increases by at most x, regardless of the size of the multiplier.

Source: https://oeis.org/A355476 (David James Sycamore).
Statement by Sudharsan Rajendiran. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a355476_R1_H2_R1_H2_R1

open OMA.S_oeis_a355476 Finset

-- Credit: @tarnhold
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/oeis-a323250.R1.H1.lean#L11-L22 (via LTS Wiki)
private lemma card_divisors_le_self (r : ℕ) : r.divisors.card ≤ r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hsub : r.divisors ⊆ Finset.Icc 1 r := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hr),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd.1⟩
    calc
      r.divisors.card ≤ (Finset.Icc 1 r).card := Finset.card_le_card hsub
      _ = r := by simp

private lemma increase (n M : ℕ) (bound : ∀ j ≤ n, a (j+1) ≤ M)
    (record : ∀ j ∈ range (n+1), a (j+1) < a (n+2)) :
    2 ≤ (terms n).count (a (n+1)) ∧ a (n+2) ≤ M + a (n+1) := by
  have eq := OMA.R_oeis_a355476_R1_H2_R1.rule n
  have hx := bound n le_rfl
  have h := record n (mem_range.mpr (by omega))
  let k := (terms n).count (a (n+1))
  have hk : 0 < k := OMA.R_oeis_a355476_R1_H2_R1.current_count n
  change a (n+2) = if k = 1 then (a (n+1)).divisors.card else k * a (n+1) at eq
  have ne : k ≠ 1 := by
    intro he
    rw [if_pos he] at eq
    exact h.not_ge (eq.trans_le (card_divisors_le_self _))
  rw [if_neg ne] at eq
  change 2 ≤ k ∧ _
  refine ⟨by omega, ?_⟩
  by_cases two : k = 2
  · rw [eq, two, two_mul]
    exact Nat.add_le_add_right hx _
  obtain ⟨i, hi, hit⟩ := OMA.R_oeis_a355476_R1_H2_R1.intermediate
    (n := n) (k := k-1) (by omega) (show k-1 < k by omega)
  have prev : (k-1) * a (n+1) ≤ M := by
    rw [← hit]
    exact bound (i+1) (by omega)
  calc
    _ = k * a (n+1) := eq
    _ = (k-1) * a (n+1) + a (n+1) := by rw [← Nat.succ_mul, show (k-1).succ = k by omega]
    _ ≤ _ := Nat.add_le_add_right prev _

private lemma prefix_bound (f g : ℕ → ℕ)
    (charge : ∀ n : ℕ, 2 ≤ (terms n).count (a (n+1)) →
      (∀ j ∈ range (n+1), a (j+1) < a (n+2)) → a (n+1) ≤ f n + g n)
    (m : ℕ) : ∀ i ≤ m, a (i+1) ≤ 1 + (∑ n ∈ range m, f n) + ∑ n ∈ range m, g n := by
  induction m with
  | zero =>
    intro i hi
    have e : a 1 = 1 := rfl
    simp [Nat.eq_zero_of_le_zero hi, e]
  | succ m ih =>
    intro i hi
    rw [sum_range_succ, sum_range_succ]
    rcases hi.eq_or_lt with rfl | lt
    · change a (m+2) ≤ _
      by_cases recd : ∀ j ∈ range (m+1), a (j+1) < a (m+2)
      · obtain ⟨hk, inc⟩ := increase m _ ih recd
        have cost := charge m hk recd
        omega
      · push Not at recd
        obtain ⟨j, hj, hj'⟩ := recd
        have b := ih j (Nat.le_of_lt_succ (mem_range.mp hj))
        omega
    · have b := ih i (by omega)
      omega

/-- Predecessor mass of records created by second occurrences.
The initial maximum of one is included on this side. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    2 * (1 + ∑ n ∈ range (2^p - 2),
      if (terms n).count (a (n+1)) = 2 ∧ (∀ j ∈ range (n+1), a (j+1) < a (n+2))
      then a (n+1) else 0) ≤ (p+1).factorial

/-- The separate strict estimate for records at higher ranks. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    2 * (∑ n ∈ range (2^p - 2),
      if 3 ≤ (terms n).count (a (n+1)) ∧ (∀ j ∈ range (n+1), a (j+1) < a (n+2))
      then a (n+1) else 0) < (p+1).factorial

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1_H2_R1.H2 := by
  intro h₂ h₃ p hp i hi lt
  let f := fun n : ℕ =>
    if (terms n).count (a (n+1)) = 2 ∧ (∀ j ∈ range (n+1), a (j+1) < a (n+2))
    then a (n+1) else 0
  let g := fun n : ℕ =>
    if 3 ≤ (terms n).count (a (n+1)) ∧ (∀ j ∈ range (n+1), a (j+1) < a (n+2))
    then a (n+1) else 0
  have charge : ∀ n : ℕ, 2 ≤ (terms n).count (a (n+1)) →
      (∀ j ∈ range (n+1), a (j+1) < a (n+2)) → a (n+1) ≤ f n + g n := by
    intro n hk recd
    rcases hk.eq_or_lt with h | h
    · have e : f n = a (n+1) := if_pos ⟨h.symm, recd⟩
      omega
    · have e : g n = a (n+1) := if_pos ⟨h, recd⟩
      omega
  have b := prefix_bound f g charge (2^p - 2) (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at b
  have b₂ : 2 * (1 + ∑ n ∈ range (2^p - 2), f n) ≤ (p+1).factorial := h₂ p hp
  have b₃ : 2 * (∑ n ∈ range (2^p - 2), g n) < (p+1).factorial := h₃ p hp
  omega

end OMA.R_oeis_a355476_R1_H2_R1_H2_R1
