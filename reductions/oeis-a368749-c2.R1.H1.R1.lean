import OMAReductions.R_oeis_a368749_c2_R1

-- Reduction oeis-a368749-c2.R1.H1.R1 of step oeis-a368749-c2.R1.H1
-- Splits even n into small even cases n < 18 (verified by explicit consecutive prime pairs) and n >= 18.

namespace OMA.R_oeis_a368749_c2_R1_H1_R1

/-- Small even n < 18. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → n < 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
    ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

/-- Even n >= 18. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 18 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
    ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

theorem main : H1 → H2 → OMA.R_oeis_a368749_c2_R1.H1 := by
  intro h1 h2 n heven
  by_cases h : n < 18
  · exact h1 n heven h
  · exact h2 n heven (by omega)

end OMA.R_oeis_a368749_c2_R1_H1_R1
