import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R2

open Mandelbrot MeasureTheory

def H1 : Prop :=
  ∀ ε : NNReal, 0 < ε → volume (frontier mandelbrotSet) ≤ (ε : ENNReal)

def H2 : Prop :=
  ∀ k : ℕ, ∃ ε : NNReal, 0 < ε ∧ (ε : ENNReal) ≤ 1 / ((k : ENNReal) + 1)

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3.H1 := by
  intro h1 h2 k
  obtain ⟨ε, hεpos, hεle⟩ := h2 k
  exact le_trans (h1 ε hεpos) hεle

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R2
