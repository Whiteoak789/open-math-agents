import OMAReductions.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
For the upward bound in #241794 by @thread3d, compare the span
of a level k with the delay from k to 2k. A jump past 2k has to
use an earlier occurrence of 2k, even if a lookup saturates.

Source: https://oeis.org/A339929 (Rok Cestnik).
The prefix argument follows the table construction in the root reduction.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a339929

private lemma size (n : ℕ) : (table n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

private lemma stable (j m : ℕ) (hj : j < m + 2) :
    (table m).getD j 0 = a (j+1) := by
  have keep (s t : ℕ) (hst : s ≤ t) (hs : j < s+2) :
      (table t).getD j 0 = (table s).getD j 0 := by
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      change (table t ++ [_]).getD j 0 = _
      rw [List.getD_append _ _ _ _ (by rw [size]; omega), ih]
  change (table m).getD j 0 = (table (j+1)).getD j 0
  rcases le_total m (j+1) with h | h
  · exact (keep _ _ h hj).symm
  · exact keep _ _ h (by omega)

/-- Each new value is a successor of some earlier entry. Only the
index bound matters, so this also covers truncated subtraction. -/
private lemma predecessor (m : ℕ) : ∃ j < m+3, a (m+3) = a j + 1 := by
  let i := (table m).length - 1 - (table m).getLastD 0 ^ 2 - 1
  have hi : i < m+2 := by unfold i; rw [size]; omega
  refine ⟨i+1, by omega, ?_⟩
  rw [← stable i m hi, ← stable (m+2) (m+1) (by omega)]
  change (table m ++ [(table m).getD i 0 + 1]).getD (m+2) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [size]), size, Nat.sub_self, List.getD_cons_zero]

private lemma earlier (n k : ℕ) (h : k < a n) : ∃ i < n, a i = k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact absurd h (by change ¬ k < 0; omega)
    | 1 => exact absurd h (by change ¬ k < 0; omega)
    | 2 => exact absurd h (by change ¬ k < 0; omega)
    | m+3 =>
      obtain ⟨j,hj,hval⟩ := predecessor m
      by_cases he : a j = k
      · exact ⟨j,hj,he⟩
      obtain ⟨i,hi,ha⟩ := ih j hj (by omega)
      exact ⟨i,hi.trans hj,ha⟩

/-- All visits to a sufficiently high level lie within a cubic window. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ i n : ℕ, a i = k → a n = k → n ≤ i + k^3

/-- The first visit to 2k lags the first visit to k by at least k³.
The formulation avoids choosing a first visit when a level is absent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ j : ℕ, a j = 2*k → ∃ i : ℕ, a i = k ∧ i + k^3 ≤ j

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 1 (max B C), fun n hn _ => ?_⟩
  by_contra! h
  obtain ⟨j,hj,he⟩ := earlier (n+1) (2*a n) (by omega)
  obtain ⟨i,hi,hd⟩ := hC (a n) (by omega) j he
  have hw := hB (a n) (by omega) i n hi rfl
  have : j = n := by omega
  subst j
  omega

end OMA.R_oeis_a339929_R1_H2_R1_H2_R1_H1_R1_H1_R1
