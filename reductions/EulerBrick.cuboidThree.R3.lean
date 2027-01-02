import FormalConjectures.Wikipedia.EulerBrick
import Mathlib

-- Reduction EulerBrick.cuboidThree.R3 of EulerBrick.cuboidThree
-- Credit: @Zauberio

/-!
# Positive Natural-Number Triple Formulation (`a b c : ℕ`) of the Third Cuboid Conjecture
-/

namespace OMA.R_EulerBrick_cuboidThree_R3

open EulerBrick

/-- `CuboidThree` stated over positive natural numbers `a b c : ℕ` with `Nat.gcd a (Nat.gcd b c) = 1`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, Nat.gcd a (Nat.gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    CuboidThreeFor (a : ℤ) (b : ℤ) (c : ℤ)

/-- Casting bridge from positive integer triples `(a, b, c : ℤ)` to positive natural triples `(a', b', c' : ℕ)`. -/
def H2 : Prop :=
  ∀ a b c : ℤ, gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∃ a' b' c' : ℕ, (a' : ℤ) = a ∧ (b' : ℤ) = b ∧ (c' : ℤ) = c ∧
      Nat.gcd a' (Nat.gcd b' c') = 1 ∧ 0 < a' ∧ 0 < b' ∧ 0 < c' ∧
      a' ≠ b' ∧ b' ≠ c' ∧ c' ≠ a' ∧ b' * c' ≠ a' ^ 2 ∧ a' * c' ≠ b' ^ 2

theorem main : H1 → H2 → type_of% @EulerBrick.cuboidThree := by
  intro h1 h2 a b c hgcd ha hb hc hab hbc hca h1s h2s
  obtain ⟨a', b', c', rfl, rfl, rfl, hng, ha', hb', hc', hab', hbc', hca', h1', h2'⟩ :=
    h2 a b c hgcd ha hb hc hab hbc hca h1s h2s
  exact h1 a' b' c' hng ha' hb' hc' hab' hbc' hca' h1' h2'

end OMA.R_EulerBrick_cuboidThree_R3
