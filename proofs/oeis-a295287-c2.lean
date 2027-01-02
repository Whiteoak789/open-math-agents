import OMAStatements.S_oeis_a295287_c2
import Mathlib

/-!
Proof for A295287: products over the partitions of n into two parts, smaller part even, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2w` re-indexes a sum over the pairs of `parts2w n` as a sum over the smaller
part i in 1..n / 2, with the larger part n - i; the filter on the parity of i becomes the
factor in Hurt's sum (`formula`). The count is then the former edition's sequence `P295287.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a295287.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P295287`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P295287
/-- A295287: `a(n) = Sum_{i=1..floor(n/2)} i * (n - i) * ((i+1) mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((i + 1) % 2)

theorem pmain : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 14 ≤ n from hn)
  have p : ∀ i c, (2*i+c)/2 = i + c/2 := by omega
  have q : ∀ i c, (2*i+c)%2 = c%2 := by omega
  have s (n m : ℕ) (hm : m ≤ n) : ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + 1) % 2) : ℕ) : ℚ) =
      n * (m/2 : ℕ) * ((m/2 : ℕ) + 1) - 2 * (m/2 : ℕ) * ((m/2 : ℕ) + 1) * (2 * (m/2 : ℕ) + 1) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
      push_cast [Nat.cast_sub hm]
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;> simp [add_assoc, p, q] <;> ring
  have g : ∀ x, (x+4)/2/2 = x/2/2 + 1 := by omega
  qify
  simp (disch := omega) only [a, s, g, Nat.reduceSubDiff]
  push_cast
  ring

end P295287

namespace Q295287
open Finset OMA.S_oeis_a295287_c2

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

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((i + 1) % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2w]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hi
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h' : (i + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

lemma a_fun : a = P295287.a := funext fun n => (formula n).trans rfl

end Q295287

theorem OMA.solution : type_of% @OMA.S_oeis_a295287_c2.main := by
  refine ⟨Q295287.formula, ?_⟩
  rw [Q295287.a_fun]
  exact P295287.pmain
