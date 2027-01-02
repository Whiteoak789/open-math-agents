import OMAReductions.R_oeis_a390352_c2_R1

/-! Separate the smallest odd multiplier q = 5 from odd multipliers q >= 7. -/

namespace OMA.R_oeis_a390352_c2_R1_H1_R1

/-- Base case q = 5. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ w Y a b c d e f : ℕ, ∃ T : Finset ℕ,
    N ≤ w ∧ w^2 ≤ Y ∧ 2^(w^4) ≤ Y^2 ∧
    a < b ∧ b < c ∧ c < 30*w^2 ∧ d < e ∧ e < f ∧ f < 30*w^2 ∧
    5*(a+b+c) = d+e+f ∧
    (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
      (∀ i ∈ ({a,b,c} : Finset ℕ), Y ≤ w*(x+i).minFac) ∧
      (∀ j ∈ ({d,e,f} : Finset ℕ), Y ≤ w*(5*x+j).minFac)) ∧
    108*Y^2 < T.card*w^25

/-- Higher odd multipliers q >= 7. -/
def H2 : Prop :=
  ∀ q : ℕ, 7 ≤ q → Odd q → ∀ N : ℕ,
    ∃ w Y a b c d e f : ℕ, ∃ T : Finset ℕ,
      N ≤ w ∧ w^2 ≤ Y ∧ 2^(w^4) ≤ Y^2 ∧
      a < b ∧ b < c ∧ c < 6*q*w^2 ∧ d < e ∧ e < f ∧ f < 6*q*w^2 ∧
      q*(a+b+c) = d+e+f ∧
      (∀ x ∈ T, Y^2 ≤ x ∧ x < 2*Y^2 ∧
        (∀ i ∈ ({a,b,c} : Finset ℕ), Y ≤ w*(x+i).minFac) ∧
        (∀ j ∈ ({d,e,f} : Finset ℕ), Y ≤ w*(q*x+j).minFac)) ∧
      (12*q+48)*Y^2 < T.card*w^25

theorem main : H1 → H2 → OMA.R_oeis_a390352_c2_R1.H1 := by
  intro h1 h2 q h5 hodd N
  by_cases hq5 : q = 5
  · subst hq5; exact h1 N
  · have h7 : 7 ≤ q := by
      have := Nat.odd_iff.mp hodd
      omega
    exact h2 q h7 hodd N

end OMA.R_oeis_a390352_c2_R1_H1_R1
