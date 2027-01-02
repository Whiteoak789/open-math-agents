import OMAReductions.R_oeis_a138004_R2_H2_R2_H2_R1

/-! Split the odd prime p by residue modulo 4. -/

namespace OMA.R_oeis_a138004_R2_H2_R2_H2_R1_H2_R1

open Finset

/-- Odd primes p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q → p % 4 = 1 →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → ¬ r.Prime →
    (∀ a : ℕ, 2 ≤ a → ¬ (2^a-1) ∣ p*q) → (p*q)^2+p*q+1 ≤ 2^r →
    ∀ m : ℕ, p*q ∣ m → p*q < m → m ∣ 2^r-1 → m < 2^r-1 →
      ∃ e d j : ℕ, 0 < e ∧ 1 < d ∧ e*d = m ∧ j < p*q ∧
        Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
          if p*q ∣ k+j then (e*i).choose k else 0)

/-- Odd primes p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q → p % 4 = 3 →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → ¬ r.Prime →
    (∀ a : ℕ, 2 ≤ a → ¬ (2^a-1) ∣ p*q) → (p*q)^2+p*q+1 ≤ 2^r →
    ∀ m : ℕ, p*q ∣ m → p*q < m → m ∣ 2^r-1 → m < 2^r-1 →
      ∃ e d j : ℕ, 0 < e ∧ 1 < d ∧ e*d = m ∧ j < p*q ∧
        Even (∑ i ∈ range d, ∑ k ∈ range (e*i+1),
          if p*q ∣ k+j then (e*i).choose k else 0)

theorem main : H1 → H2 → OMA.R_oeis_a138004_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 p q hp hq hlt hop hoq
  by_cases hm : p % 4 = 1
  · exact h1 p q hp hq hlt hop hoq hm
  · have h3 : p % 4 = 3 := by
      have := Nat.odd_iff.mp hop
      omega
    exact h2 p q hp hq hlt hop hoq h3

end OMA.R_oeis_a138004_R2_H2_R2_H2_R1_H2_R1
