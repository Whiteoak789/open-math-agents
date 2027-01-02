import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R3

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R3

open Mandelbrot Filter
open scoped Topology

def H1 : Prop :=
  ∀ c ∈ mandelbrotSet, ∀ ε > (0 : ℝ), ∃ w : ℂ, ‖w - c‖ < ε ∧
    ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + w) m z

def H2 : Prop :=
  ∀ (c : ℂ) (S : Set ℂ),
    (∀ ε > (0 : ℝ), ∃ w ∈ S, ‖w - c‖ < ε) →
    ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 c) ∧ ∀ k : ℕ, seq k ∈ S

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_R3.H1 := by
  intro h1 h2 c hc
  exact h2 c {w : ℂ | ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + w) m z}
    fun ε hε => by
      obtain ⟨w, hdist, hhyp⟩ := h1 c hc ε hε
      exact ⟨w, hhyp, hdist⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_R3_H1_R3
