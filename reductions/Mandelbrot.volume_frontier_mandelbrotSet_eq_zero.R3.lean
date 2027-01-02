import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R3 of Mandelbrot.volume_frontier_mandelbrotSet_eq_zero
-- Credit: @Zauberio

/-!
# Countable Unit-Fraction Measure Bound (`volume (∂M) ≤ 1 / (k + 1)`) for the Mandelbrot Boundary
-/

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3

open Mandelbrot MeasureTheory

/-- The planar Lebesgue measure of `frontier mandelbrotSet` is at most `1 / (k + 1)` for every `k : ℕ`. -/
def H1 : Prop :=
  ∀ k : ℕ, volume (frontier mandelbrotSet) ≤ 1 / ((k : ENNReal) + 1)

/-- Archimedean zero-measure criterion in `ENNReal`. -/
def H2 : Prop :=
  ∀ μ : ENNReal, (∀ k : ℕ, μ ≤ 1 / ((k : ENNReal) + 1)) → μ = 0

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_mandelbrotSet_eq_zero :=
  fun h1 h2 => h2 _ h1

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3
