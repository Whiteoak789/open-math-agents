import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R3
import Mathlib

/-
Credit: @Zauberio
A point of the complex plane that is a limit of a sequence from a set lies in the closure of that set.
-/

theorem OMA.solution :
    OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R3.H2 := by
  intro A S h c hc
  rw [mem_closure_iff_seq_limit]
  rcases h c hc with ⟨seq, htend, hmem⟩
  exact ⟨seq, hmem, htend⟩
