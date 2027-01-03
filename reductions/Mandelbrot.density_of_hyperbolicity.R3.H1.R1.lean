import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R3

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R1

open Mandelbrot Filter
open scoped Topology

def H1 : Prop :=
  ∀ c ∈ mandelbrotSet, ∃ seq : ℕ → ℂ,
    (∀ k : ℕ, ‖seq k - c‖ ≤ 1 / ((k : ℝ) + 1)) ∧
    ∀ k : ℕ, ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + seq k) m z

def H2 : Prop :=
  ∀ (c : ℂ) (seq : ℕ → ℂ),
    (∀ k : ℕ, ‖seq k - c‖ ≤ 1 / ((k : ℝ) + 1)) → Tendsto seq atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_R3.H1 := by
  intro h1 h2 c hc
  obtain ⟨seq, hrate, hhyp⟩ := h1 c hc
  exact ⟨seq, h2 c seq hrate, hhyp⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R1
