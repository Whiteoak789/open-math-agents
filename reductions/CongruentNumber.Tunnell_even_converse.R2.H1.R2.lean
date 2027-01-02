import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R2

open CongruentNumber

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Squarefree m → Odd m →
    2 * (C (2 * m)).ncard = (D (2 * m)).ncard →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      ((2 * m : ℕ) : ℚ) = (2⁻¹ : ℚ) * a * b

def H2 : Prop :=
  (∀ m : ℕ, Odd m → 1 ≤ m) ∧
  (∀ n : ℕ, (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      (n : ℚ) = (2⁻¹ : ℚ) * a * b) → congruentNumber n)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R2.H1 := by
  rintro h1 ⟨hge, htri⟩ m hsqf hodd hcnt
  exact htri (2 * m) (h1 m (hge m hodd) hsqf hodd hcnt)

end OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R2
