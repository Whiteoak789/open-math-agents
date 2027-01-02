import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R2

open CongruentNumber

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → Even n →
    2 * (C n).ncard = (D n).ncard →
    ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)

def H2 : Prop :=
  ∀ (n : ℕ) (a b c : ℚ), 0 < a → a < b → b < c → a * b = 2 * (n : ℚ) →
    0 < b ∧ 0 < c ∧ (n : ℚ) = (2⁻¹ : ℚ) * a * b

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R3.H1 := by
  intro h1 h2 n h2n hsqf hev hcnt
  obtain ⟨a, b, c, ha, hab, hbc, hpyth, harea⟩ := h1 n h2n hsqf hev hcnt
  obtain ⟨hb, hc, hn⟩ := h2 n a b c ha hab hbc harea
  exact ⟨a, b, c, ha, hb, hc, hpyth, hn⟩

end OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R2
