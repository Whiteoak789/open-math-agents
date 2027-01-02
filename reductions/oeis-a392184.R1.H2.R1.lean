import OMAReductions.R_oeis_a392184_R1
import Mathlib

/-!
For the odd-prime branch of #425651 by @adavidzh, isolate two kinds of
descent. A triple with prime product has either one distinct prime in
the middle, or all the required distinct primes in the middle. In the
latter case a neighbor with just one prime divisor may still be composite.

Source: https://oeis.org/A392184 (Juri-Stepan Gerasimov).
Conjecture by Vaclav Kotesovec. Statement by Sudharsan Rajendiran.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a392184_R1_H2_R1

open OMA.S_oeis_a392184

private lemma from_midpoint {p t : ℕ} (ht : omega t = p)
    (hl : (t-1).Prime) (hr : (t+1).Prime) :
    0 < t-1 ∧ omega (t-1) * omega (t-1+1) * omega (t-1+2) = p := by
  have pos := hl.pos
  have left : omega (t-1) = 1 := by simp [omega, hl.primeFactors]
  have right : omega (t+1) = 1 := by simp [omega, hr.primeFactors]
  refine ⟨pos, ?_⟩
  rw [left, show t-1+1 = t by omega, show t-1+2 = t+1 by omega, ht, right, one_mul, mul_one]

/-- If the middle has only one distinct prime divisor, some smaller
positive starting point realizes the same product. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 0 < k →
    omega (k+1) = 1 → omega k * omega (k+2) = p →
    ∃ j : ℕ, 0 < j ∧ j < k ∧ omega j * omega (j+1) * omega (j+2) = p

/-- If the middle has p distinct prime divisors, descend only when
the two one-prime-divisor neighbors are not both primes. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 0 < k →
    omega (k+1) = p → omega k = 1 → omega (k+2) = 1 →
    ¬ (k.Prime ∧ (k+2).Prime) →
    ∃ j : ℕ, 0 < j ∧ j < k ∧ omega j * omega (j+1) * omega (j+2) = p

theorem main : H1 → H2 → OMA.R_oeis_a392184_R1.H2 := by
  intro outer middle p _ hp h2
  let S := {t : ℕ | omega t = p ∧ (t-1).Prime ∧ (t+1).Prime}
  have midpoint_hit (t : ℕ) (ht : t ∈ S) :
      0 < t-1 ∧ omega (t-1) * omega (t-1+1) * omega (t-1+2) = p :=
    from_midpoint ht.1 ht.2.1 ht.2.2
  unfold a
  split_ifs with h
  · let k := Nat.find h
    obtain ⟨pos, prod⟩ : 0 < k ∧ omega k * omega (k+1) * omega (k+2) = p :=
      Nat.find_spec h
    have minimal (j : ℕ) (hj : 0 < j) (e : omega j * omega (j+1) * omega (j+2) = p) :
        k ≤ j := Nat.find_min' h ⟨hj, e⟩
    have eq : omega (k+1) * (omega k * omega (k+2)) = p := by
      rw [← mul_assoc, mul_comm (omega (k+1)), prod]
    have hm : omega (k+1) = p := by
      rcases hp.eq_one_or_self_of_dvd _ (show omega (k+1) ∣ p from ⟨_, eq.symm⟩) with one | e
      · rw [one, one_mul] at eq
        obtain ⟨j, hj, lt, e⟩ := outer p k hp h2 pos one eq
        exact (lt.not_ge (minimal j hj e)).elim
      · exact e
    rw [hm] at eq
    have ends : omega k * omega (k+2) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp.pos (eq.trans (mul_one p).symm)
    have twins : k.Prime ∧ (k+2).Prime := by
      by_contra no
      have hl : omega k = 1 := Nat.dvd_one.mp ⟨omega (k+2), ends.symm⟩
      have hr : omega (k+2) = 1 := by rw [hl, one_mul] at ends; exact ends
      obtain ⟨j, hj, lt, e⟩ := middle p k hp h2 pos hm hl hr no
      exact lt.not_ge (minimal j hj e)
    have hit : k+1 ∈ S := ⟨hm, by simpa using twins.1, twins.2⟩
    have least : sInf S = k+1 := by
      apply le_antisymm (Nat.sInf_le hit)
      obtain ⟨ht, e⟩ := midpoint_hit (sInf S) (Nat.sInf_mem ⟨_, hit⟩)
      have := minimal _ ht e
      omega
    change (k : ℤ) = (sInf S : ℕ) - (1 : ℤ)
    rw [least]
    omega
  · have empty : S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      exact h ⟨t-1, midpoint_hit t ht⟩
    have zero : A075590 p = 0 := by
      change sInf S = 0
      rw [empty, Nat.sInf_empty]
    simp [zero]

end OMA.R_oeis_a392184_R1_H2_R1
