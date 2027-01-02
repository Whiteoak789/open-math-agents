import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R3

open CongruentNumber

def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → Odd m →
    2 * (C (2 * m)).ncard = (D (2 * m)).ncard →
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 4 * (m : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Even n → ∃ m : ℕ, n = 2 * m ∧ Squarefree m ∧ Odd m

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R3.H1 := by
  intro h1 h2 n _ hsqf hev hcnt
  obtain ⟨m, rfl, hsm, hom⟩ := h2 n hsqf hev
  obtain ⟨a, b, c, ha, hb, hc, hpyth, harea⟩ := h1 m hsm hom hcnt
  refine ⟨a, b, c, ha, hb, hc, hpyth, ?_⟩
  push_cast
  linarith

end OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R3
