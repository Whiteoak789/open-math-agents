import OMAStatements.S_oeis_a295286_c2
import Mathlib

/-!
Proof for A295286: products over the partitions of n into two parts, smaller part odd, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2w` re-indexes a sum over the pairs of `parts2w n` as a sum over the smaller
part i in 1..n / 2, with the larger part n - i; the filter on the parity of i becomes the
factor in Hurt's sum (`formula`). The count is then the former edition's sequence `P295286.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a295286.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P295286`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P295286
/-- A295286: `a(n) = Sum_{i=1..floor(n/2)} i * (n - i) * (i mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * (i % 2)
/-! Colin Barker's recurrence for Wesley Ivan Hurt's sequence, verified by
Robert Israel (OEIS A295286). First Lean proof in #13855, with earlier
shortenings in #41653 and #106474.
When n increases by one, each old odd part i contributes i more, and
a new equal-parts partition contributes a square exactly at n ≡ 1 mod 4.
The resulting increment is quadratic along each residue class. -/

open Finset

lemma oddSum (m : ℕ) :
    ∑ i ∈ Icc 1 m, i * (i % 2) = ((m + 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
    · rw [h, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]; simp
    · rw [h, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega]
      nlinarith [show m + 1 = 2 * ((m + 1) / 2) + 1 by omega]

lemma increment (n : ℕ) : a (n+1) = a n + ((n+2)/4)^2 +
    (if n % 4 = 1 then (n/2+1)^2 else 0) := by
  have base : ∑ i ∈ Icc 1 (n/2), i * (n+1-i) * (i%2) = a n + ((n+2)/4)^2 := by
    rw [show (n+2)/4 = (n/2+1)/2 by omega, ← oddSum, a, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := (mem_Icc.mp hi).2
    rw [show n+1-i = n-i+1 by omega]
    ring
  conv_lhs => unfold a
  by_cases h : (n+1)/2 = n/2
  · rw [h, base, if_neg (by omega)]; simp
  · rw [show (n+1)/2 = n/2+1 by omega, sum_Icc_succ_top (by omega), base]
    by_cases r : n%4 = 1
    · rw [if_pos r, show (n/2+1)%2 = 1 by omega, show n+1-(n/2+1) = n/2+1 by omega]
      simp [pow_two]
    · rw [if_neg r, show (n/2+1)%2 = 0 by omega]; simp

theorem pmain : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n-13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have eqn (j : ℕ) : (a (m+4*j+1) : ℤ) = a (m+4*j) +
      (((m+2)/4 : ℕ) + (j : ℤ))^2 + (if m%4=1 then ((m/2+1 + 2*j : ℕ) : ℤ)^2 else 0) := by
    have diff := increment (m + 4*j)
    rw [show (m+4*j+2)/4 = (m+2)/4+j by omega,
        show (m+4*j)%4 = m%4 by omega,
        show (m+4*j)/2+1 = m/2+1+2*j by omega] at diff
    split_ifs at * <;> exact_mod_cast diff
  have d0 := eqn 0
  have d1 := eqn 1
  have d2 := eqn 2
  have d3 := eqn 3
  split_ifs at * <;> push_cast at * <;> norm_num [Nat.add_assoc] at * <;> linarith

end P295286

namespace Q295286
open Finset OMA.S_oeis_a295286_c2

lemma sum_parts2w {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ∑ t ∈ parts2w m, g t = ∑ i ∈ Icc 1 (m / 2), g (i, m - i) := by
  refine Finset.sum_bij' (fun t _ => t.1) (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_Icc]
    omega
  · intro i h
    simp only [mem_Icc] at h
    simp only [parts2w, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro i _
    rfl
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    have : y = m - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * (i % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2w]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hi
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h' : (i + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

lemma a_fun : a = P295286.a := funext fun n => (formula n).trans rfl

end Q295286

theorem OMA.solution : type_of% @OMA.S_oeis_a295286_c2.main := by
  refine ⟨Q295286.formula, ?_⟩
  rw [Q295286.a_fun]
  exact P295286.pmain
