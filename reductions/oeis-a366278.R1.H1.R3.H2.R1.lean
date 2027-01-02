import OMAReductions.R_oeis_a366278_R1_H1_R3

/-! Split the two ratio bands for x / 2^k. -/

namespace OMA.R_oeis_a366278_R1_H1_R3_H2_R1

/-- Inner band 5/6 < x / 2^k < 6/7. -/
def H1 : Prop :=
  ∀ x k : ℕ, 1 < x → Odd x → x^4 % 256 = 1 →
    x < 2^k → 5 * 2^k < 6*x → 7*x < 6 * 2^k →
    (∀ a j : ℕ, 1 < a → Odd a → a < x → (2^j ∣ x-a ∨ 2^j ∣ x+a) → 2^(j+2) ≤ a^4) →
    15 ∣ 2^(4*k) - x^4 →
    let z := (2^(4*k) - x^4)/15
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+4

/-- Upper band 13/14 < x / 2^k < 1. -/
def H2 : Prop :=
  ∀ x k : ℕ, 1 < x → Odd x → x^4 % 256 = 1 →
    x < 2^k → 13 * 2^k < 14*x →
    (∀ a j : ℕ, 1 < a → Odd a → a < x → (2^j ∣ x-a ∨ 2^j ∣ x+a) → 2^(j+2) ≤ a^4) →
    15 ∣ 2^(4*k) - x^4 →
    let z := (2^(4*k) - x^4)/15
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+4

theorem main : H1 → H2 → OMA.R_oeis_a366278_R1_H1_R3.H2 := by
  intro h1 h2 x k hx hodd hmod hlt hband hgap hdvd
  rcases hband with ⟨hb1, hb2⟩ | hb3
  · exact h1 x k hx hodd hmod hlt hb1 hb2 hgap hdvd
  · exact h2 x k hx hodd hmod hlt hb3 hgap hdvd

end OMA.R_oeis_a366278_R1_H1_R3_H2_R1
