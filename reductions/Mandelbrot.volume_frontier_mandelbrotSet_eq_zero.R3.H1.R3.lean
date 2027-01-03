import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R3

open Mandelbrot MeasureTheory

def H1 : Prop :=
  ∀ k : ℕ, ((k : ENNReal) + 1) * volume (frontier mandelbrotSet) ≤ 1

def H2 : Prop :=
  ∀ (k : ℕ) (μ : ENNReal), ((k : ENNReal) + 1) * μ ≤ 1 → μ ≤ 1 / ((k : ENNReal) + 1)

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3.H1 :=
  fun h1 h2 k => h2 k _ (h1 k)

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3_H1_R3
