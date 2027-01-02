import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R2

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R2_H1_R3

open Mandelbrot

def H1 : Prop :=
  ∀ c : ℂ, (∀ k : ℕ, ‖(fun z ↦ z ^ 2 + c)^[k] 0‖ ≤ 2) →
    ∀ ε > (0 : ℝ), ∃ c' : ℂ, ‖c' - c‖ ≤ ε ∧
      ∃ p z, IsAttractingCycle (fun z ↦ z ^ 2 + c') p z

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_R2.H1 := by
  intro h1 h2 c hc ε hε
  obtain ⟨δ, hδ0, hδlt⟩ := h2 ε hε
  obtain ⟨c', hdist, hcyc⟩ := h1 c hc δ hδ0
  exact ⟨c', lt_of_le_of_lt hdist hδlt, hcyc⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_R2_H1_R3
