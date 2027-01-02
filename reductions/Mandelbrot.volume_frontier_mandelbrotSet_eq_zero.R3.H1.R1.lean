import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R1

open Mandelbrot MeasureTheory

def H1 : Prop :=
  ∀ k : ℕ, volume (frontier mandelbrotSet) ≤ 1 / (2 : ENNReal) ^ k

def H2 : Prop :=
  ∀ k : ℕ, (1 : ENNReal) / (2 : ENNReal) ^ (k + 1) ≤ 1 / ((k : ENNReal) + 1)

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3.H1 :=
  fun h1 h2 k => le_trans (h1 (k + 1)) (h2 k)

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R1
