import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.MLC.R2 of Mandelbrot.MLC
-- Credit: @Zauberio

/-!
# Open Connected Neighborhood-Basis Formulation of Mandelbrot Local Connectivity (`MLC`)
-/

namespace OMA.R_Mandelbrot_MLC_R2

open Mandelbrot

/-- Every point of `mandelbrotSet` has arbitrarily small open connected neighborhoods in `mandelbrotSet`. -/
def H1 : Prop :=
  ∀ (x : mandelbrotSet) (U : Set mandelbrotSet),
    IsOpen U → x ∈ U → ∃ V : Set mandelbrotSet, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Bridge from open connected neighborhood bases to `LocallyConnectedSpace mandelbrotSet`. -/
def H2 : Prop :=
  (∀ (x : mandelbrotSet) (U : Set mandelbrotSet),
    IsOpen U → x ∈ U → ∃ V : Set mandelbrotSet, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V) →
  LocallyConnectedSpace mandelbrotSet

theorem main : H1 → H2 → type_of% @Mandelbrot.MLC :=
  fun h1 h2 => h2 h1

end OMA.R_Mandelbrot_MLC_R2
