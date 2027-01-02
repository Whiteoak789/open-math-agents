import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R3

open CongruentNumber

def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → Odd m →
    2 * (C (2 * m)).ncard = (D (2 * m)).ncard →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 4 * m * d ^ 2

def H2 : Prop :=
  ∀ m a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    a ^ 2 + b ^ 2 = c ^ 2 → a * b = 4 * m * d ^ 2 → congruentNumber (2 * m)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R2.H1 := by
  intro h1 h2 m hsqf hodd hcnt
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hpyth, harea⟩ := h1 m hsqf hodd hcnt
  exact h2 m a b c d ha hb hc hd hpyth harea

end OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R3
