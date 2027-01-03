-- corrects: oeis-a276140
import Mathlib

/-!
# A276140 — Nonappearance in the greedy mixed-pair sequence

Source: https://oeis.org/A276140

Use zero-based indices for the positive terms. Pair k has absolute difference
a(k), and the prime pattern is nonprime, prime, prime, nonprime. At each pair
the first term is minimized subject to an available partner, then the second
term is minimized. The initial pair is (1,2). The target is the source's
nonpermutation conjecture, with existence included to avoid a vacuous implication.

Generating pairs this way matches the first 180 terms of the OEIS b-file,
starting 1, 2, 7, 9, 4, 11, 3, 12, 15, 19, 5, 16.
-/

namespace OMA.S_oeis_a276140_c2

def usable (a : ℕ → ℕ) (k x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ x ≠ y ∧
  (∀ i < 2 * k, a i ≠ x ∧ a i ≠ y) ∧
  (x.Prime ↔ Odd k) ∧ (y.Prime ↔ Even k) ∧ Nat.dist x y = a k

def greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧
  ∀ k : ℕ, 1 ≤ k →
    usable a k (a (2 * k)) (a (2 * k + 1)) ∧
    ∀ x y : ℕ, usable a k x y →
      a (2 * k) < x ∨ (a (2 * k) = x ∧ a (2 * k + 1) ≤ y)

theorem main :
    ∃ a : ℕ → ℕ, greedy a ∧ ∃ m : ℕ, 0 < m ∧ m ∉ Set.range a := by sorry

end OMA.S_oeis_a276140_c2
