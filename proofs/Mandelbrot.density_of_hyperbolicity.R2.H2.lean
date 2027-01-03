import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R2
import Mathlib

-- Step Mandelbrot.density_of_hyperbolicity.R2.H2
-- Credit: @Zauberio

/-! Equivalence of `mandelbrotSet` with `‖orbit‖ ≤ 2` and metric characterization of `closure`. -/

open Mandelbrot

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R2.H2 := by
  intro S h c hc
  rw [mandelbrotSet_eq] at hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c', hc'S, hlt⟩ := h c hc ε hε
  refine ⟨c', hc'S, ?_⟩
  rw [dist_comm, Complex.dist_eq]
  exact hlt
