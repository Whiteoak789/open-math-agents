import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R1

open CongruentNumber

def H1 : Prop :=
  ∀ k : ℕ, Squarefree (2 * k + 1) →
    2 * (C (4 * k + 2)).ncard = (D (4 * k + 2)).ncard → congruentNumber (4 * k + 2)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∃ k : ℕ, m = 2 * k + 1 ∧ 2 * m = 4 * k + 2

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R2.H1 := by
  intro h1 h2 m hsqf hodd hcnt
  obtain ⟨k, hm, h2m⟩ := h2 m hodd
  rw [h2m] at hcnt ⊢
  rw [hm] at hsqf
  exact h1 k hsqf hcnt

end OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R1
