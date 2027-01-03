import OMAReductions.R_oeis_a300666_c2_R2

/-! Split the prime-factor bound by parity of n. -/

namespace OMA.R_oeis_a300666_c2_R2_H1_R1

open Finset

/-- Even fourth-power-free n >= 1048576. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Even n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ e : ℕ, 4 ≤ e →
  (e = 4 ∨ n ≤ 2 * (6 * (∏ p ∈ (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^(e+1)) →
    7 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ p^e ≤ t.2.2)).card) ≤ 2*S.card

/-- Odd fourth-power-free n >= 1048576. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → Odd n → (∀ b : ℕ, 2 ≤ b → ¬b^4 ∣ n) →
  ∀ e : ℕ, 4 ≤ e →
  (e = 4 ∨ n ≤ 2 * (6 * (∏ p ∈ (range (n+1)).filter
    (fun p => p.Prime ∧ 7 ≤ p ∧ p%4 = 3 ∧ p^e ≤ n ∧ ¬p ∣ n), p))^4) →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    ((IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ a : ℕ, x^2+y^2+2^a*m = n) ∧
    ∀ p ∈ m.primeFactors, p%4 = 3 → ¬p ∣ n ∧ m < p^(e+1)) →
    7 * (∑ t ∈ S, (t.2.2.primeFactors.filter
      (fun p => p%4 = 3 ∧ p^e ≤ t.2.2)).card) ≤ 2*S.card

theorem main : H1 → H2 → OMA.R_oeis_a300666_c2_R2.H1 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hn hev
  · exact h2 n hn hodd

end OMA.R_oeis_a300666_c2_R2_H1_R1
