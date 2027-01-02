import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R3
import Mathlib

-- Step Mandelbrot.density_of_hyperbolicity.R3.H2
-- Credit: @Zauberio

/-! Sequential closure characterization in the metric space `ℂ`. -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R3.H2 := by
  intro A S h c hc
  obtain ⟨seq, htend, hmem⟩ := h c hc
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)
