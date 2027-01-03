import OMAReductions.R_Irrational_irrational_e_times_pi_R3

namespace OMA.R_Irrational_irrational_e_times_pi_R3_H1_R3

def H1 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → 0 < |(q : ℝ) * (Real.exp 1 * Real.pi) - (p : ℝ)|

def H2 : Prop :=
  ∀ a b : ℝ, 0 < |a - b| → a ≠ b

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_times_pi_R3.H1 :=
  fun h1 h2 p q hq => h2 _ _ (h1 p q hq)

end OMA.R_Irrational_irrational_e_times_pi_R3_H1_R3
