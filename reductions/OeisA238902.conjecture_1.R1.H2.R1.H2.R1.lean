import OMAReductions.R_OeisA238902_conjecture_1_R1_H2_R1
import Mathlib

-- Reduction OeisA238902.conjecture_1.R1.H2.R1.H2.R1 of step OeisA238902.conjecture_1.R1.H2.R1.H2
-- Credit: @fak3plastic
--
-- The tail of OEIS A238902 conjecture 1 is reduced to the growth bound and the
-- square-plateau residue inequality of reduction OeisA238902.conjecture_1.R2
-- (reductions/OeisA238902.conjecture_1.R2.lean, Apache-2.0). The endpoint
-- lemmas and the plateau argument of main are adapted from that file.

namespace OMA.R_OeisA238902_conjecture_1_R1_H2_R1_H2_R1

open Finset
open scoped Nat.Prime

/-- A growth bound from Chebyshev's estimate, applied twice. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 < n → (n.sqrt + 1) ^ 2 < π (π (n * n))

/-- The net increase in endpoint residues is at most 99 percent of total interval length. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 < n →
    let endpoint := fun j : ℕ => Nat.nth Nat.Prime (Nat.nth Nat.Prime j - 1) - 1
    let roots := Icc (n.sqrt + 1) (π (π (n * n)) - 1).sqrt
    100 * (∑ r ∈ roots, ((endpoint (r ^ 2) % n : ℤ) - (endpoint (r ^ 2 - 1) % n : ℤ))) ≤
      99 * (∑ r ∈ roots, ((endpoint (r ^ 2) : ℤ) - (endpoint (r ^ 2 - 1) : ℤ)))

lemma lt_primeCounting_iff (j x : ℕ) :
    j < π x ↔ Nat.nth Nat.Prime j ≤ x := by
  rw [Nat.primeCounting, Nat.primeCounting']
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans Nat.lt_succ_iff

lemma lt_double_count_iff (j x : ℕ) :
    j < π (π x) ↔ Nat.nth Nat.Prime (Nat.nth Nat.Prime j - 1) - 1 < x := by
  rw [lt_primeCounting_iff]
  have h₁ := Nat.add_two_le_nth_prime j
  have h₂ := Nat.add_two_le_nth_prime (Nat.nth Nat.Prime j - 1)
  have h₃ := lt_primeCounting_iff (Nat.nth Nat.Prime j - 1) x
  omega

lemma endpoint_lt_endpoint {i j : ℕ} (h : i < j) :
    Nat.nth Nat.Prime (Nat.nth Nat.Prime i - 1) - 1 <
      Nat.nth Nat.Prime (Nat.nth Nat.Prime j - 1) - 1 := by
  have hs : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ := hs h
  have h₂ := Nat.add_two_le_nth_prime i
  have h₃ := hs (show Nat.nth Nat.Prime i - 1 < Nat.nth Nat.Prime j - 1 by omega)
  have h₄ := Nat.add_two_le_nth_prime (Nat.nth Nat.Prime i - 1)
  omega

lemma tail (hgrowth : H1) (hresidue : H2) :
    ∀ n : ℕ, 200000 < n → 0 < OeisA238902.a n := by
  intro n hnlarge
  have hn : 0 < n := by omega
  let endpoint := fun j : ℕ => Nat.nth Nat.Prime (Nat.nth Nat.Prime j - 1) - 1
  let roots := Icc (n.sqrt + 1) (π (π (n * n)) - 1).sqrt
  have hnet := hresidue n hnlarge
  change 100 * (∑ r ∈ roots, ((endpoint (r ^ 2) % n : ℤ) - (endpoint (r ^ 2 - 1) % n : ℤ))) ≤
    99 * (∑ r ∈ roots, ((endpoint (r ^ 2) : ℤ) - (endpoint (r ^ 2 - 1) : ℤ))) at hnet
  have hroot : n.sqrt + 1 ∈ roots := by
    apply mem_Icc.mpr
    refine ⟨le_rfl, Nat.le_sqrt.mpr ?_⟩
    have h := hgrowth n hnlarge
    simpa only [pow_two] using (show (n.sqrt + 1) ^ 2 ≤ π (π (n * n)) - 1 by omega)
  have hsquare (r) (hr : r ∈ roots) : 0 < r ^ 2 ∧ r ^ 2 < π (π (n * n)) := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hr
    refine ⟨pow_pos (by omega) _, ?_⟩
    have h : r ^ 2 ≤ π (π (n * n)) - 1 := Nat.le_sqrt'.mp hhi
    have hp : 0 < r ^ 2 := pow_pos (by omega) _
    omega
  have hwidth (r) (hr : r ∈ roots) : endpoint (r ^ 2 - 1) < endpoint (r ^ 2) :=
    endpoint_lt_endpoint (by have := (hsquare r hr).1; omega)
  have hpositive : 0 < ∑ r ∈ roots, ((endpoint (r ^ 2) : ℤ) - (endpoint (r ^ 2 - 1) : ℤ)) := by
    apply sum_pos'
    · intro r hr
      exact sub_nonneg.mpr (by exact_mod_cast (hwidth r hr).le)
    · exact ⟨_, hroot, sub_pos.mpr (by exact_mod_cast hwidth _ hroot)⟩
  by_contra hmissing
  have hno_multiple (r) (hr : r ∈ roots) :
      endpoint (r ^ 2 - 1) / n = endpoint (r ^ 2) / n := by
    apply le_antisymm (Nat.div_le_div_right (hwidth r hr).le)
    by_contra! hquot
    let k := endpoint (r ^ 2 - 1) / n + 1
    have hlo : endpoint (r ^ 2 - 1) < k * n :=
      (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    have hhi : k * n ≤ endpoint (r ^ 2) :=
      (Nat.le_div_iff_mul_le hn).mp (Nat.succ_le_of_lt hquot)
    have htop : endpoint (r ^ 2) < n * n :=
      (lt_double_count_iff _ _).mp (hsquare r hr).2
    have hkn : k ≤ n :=
      le_of_lt ((Nat.mul_lt_mul_right hn).mp (hhi.trans_lt htop))
    have hvalue : π (π (k * n)) = r ^ 2 := by
      have hl := (lt_double_count_iff _ _).mpr hlo
      have hu := mt (lt_double_count_iff (r ^ 2) (k * n)).mp (not_lt.mpr hhi)
      have hp := (hsquare r hr).1
      omega
    apply hmissing
    unfold OeisA238902.a
    apply card_pos.mpr
    refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _, hkn⟩, ?_⟩⟩
    change (π (π (k * n))).sqrt ^ 2 = π (π (k * n))
    rw [hvalue, Nat.sqrt_eq']
  have hremainder :
      (∑ r ∈ roots, ((endpoint (r ^ 2) % n : ℤ) - (endpoint (r ^ 2 - 1) % n : ℤ))) =
        ∑ r ∈ roots, ((endpoint (r ^ 2) : ℤ) - (endpoint (r ^ 2 - 1) : ℤ)) := by
    apply sum_congr rfl
    intro r hr
    have hl := Nat.mod_add_div (endpoint (r ^ 2 - 1)) n
    have hu := Nat.mod_add_div (endpoint (r ^ 2)) n
    rw [hno_multiple r hr] at hl
    omega
  rw [hremainder] at hnet
  linarith

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R1_H2_R1.H2 := by
  intro hgrowth hresidue
  unfold OMA.R_OeisA238902_conjecture_1_R1_H2_R1.H2
  intro n hn _hne
  exact tail hgrowth hresidue n hn

end OMA.R_OeisA238902_conjecture_1_R1_H2_R1_H2_R1
