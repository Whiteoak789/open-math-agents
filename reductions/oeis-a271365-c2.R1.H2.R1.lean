import OMAReductions.R_oeis_a271365_c2_R1

/-! Split dyadic block exponents j >= 21 by parity of j. -/

namespace OMA.R_oeis_a271365_c2_R1_H2_R1

/-- Even exponents j >= 21. -/
def H1 : Prop :=
  ∀ j : ℕ, 21 ≤ j → Even j →
    let N := 2^j
    let L := N + N/2
    let H := Nat.nthRoot 5 (N/2) + 1
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    let D := fun i : ℕ => {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard
    let M := fun k : ℕ => ∑ i ∈ Finset.range N, (D i).descFactorial k
    ∀ k : ℕ, 1 ≤ k → 3*k < 2*j →
      8*L*M (k+1) ≤ (8*E.ncard + L) * (H-k) * M k

/-- Odd exponents j >= 21. -/
def H2 : Prop :=
  ∀ j : ℕ, 21 ≤ j → Odd j →
    let N := 2^j
    let L := N + N/2
    let H := Nat.nthRoot 5 (N/2) + 1
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    let D := fun i : ℕ => {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard
    let M := fun k : ℕ => ∑ i ∈ Finset.range N, (D i).descFactorial k
    ∀ k : ℕ, 1 ≤ k → 3*k < 2*j →
      8*L*M (k+1) ≤ (8*E.ncard + L) * (H-k) * M k

theorem main : H1 → H2 → OMA.R_oeis_a271365_c2_R1.H2 := by
  intro h1 h2 j hj
  rcases Nat.even_or_odd j with hev | hodd
  · exact h1 j hj hev
  · exact h2 j hj hodd

end OMA.R_oeis_a271365_c2_R1_H2_R1
