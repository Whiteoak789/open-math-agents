import OMAReductions.R_oeis_a300666_c2_R2

/-! Split the intermediate-prime bound by parity of n. -/

namespace OMA.R_oeis_a300666_c2_R2_H2_R1

open Finset

/-- Even fourth-power-free n >= 1048576. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Even n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^5) →
    10 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ t.2.2 < p^4 ∧ p^2 < t.2.2)).card) ≤ 7 * S.card

/-- Odd fourth-power-free n >= 1048576. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Odd n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^5) →
    10 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ t.2.2 < p^4 ∧ p^2 < t.2.2)).card) ≤ 7 * S.card

theorem main : H1 → H2 → OMA.R_oeis_a300666_c2_R2.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n hn hodd

end OMA.R_oeis_a300666_c2_R2_H2_R1
