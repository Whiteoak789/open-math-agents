import OMAReductions.R_oeis_a271365_c2_R1

/-! Split dyadic block exponents j >= 21 by parity of j. -/

namespace OMA.R_oeis_a271365_c2_R1_H1_R1

/-- Even exponents j >= 21. -/
def H1 : Prop :=
  ∀ j : ℕ, 21 ≤ j → Even j →
    let N := 2^j
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    5*E.ncard ≤ N + N/2

/-- Odd exponents j >= 21. -/
def H2 : Prop :=
  ∀ j : ℕ, 21 ≤ j → Odd j →
    let N := 2^j
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    5*E.ncard ≤ N + N/2

theorem main : H1 → H2 → OMA.R_oeis_a271365_c2_R1.H1 := by
  intro h1 h2 j hj
  rcases Nat.even_or_odd j with hev | hodd
  · exact h1 j hj hev
  · exact h2 j hj hodd

end OMA.R_oeis_a271365_c2_R1_H1_R1
