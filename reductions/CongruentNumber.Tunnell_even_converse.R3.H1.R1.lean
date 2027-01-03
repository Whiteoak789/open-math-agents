import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R1

open CongruentNumber

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree n → Even n →
    2 * (C n).ncard = (D n).ncard →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * n * d ^ 2

def H2 : Prop :=
  ∀ n a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * n * d ^ 2 →
    ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ (n : ℚ) = (2⁻¹ : ℚ) * x * y

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R3.H1 := by
  intro h1 h2 n h2n hsqf hev hcnt
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hpyth, harea⟩ := h1 n h2n hsqf hev hcnt
  exact h2 n a b c d ha hb hc hd hpyth harea

end OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R1
