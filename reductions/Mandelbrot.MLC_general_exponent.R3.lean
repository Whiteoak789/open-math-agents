import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.MLC_general_exponent.R3 of Mandelbrot.MLC_general_exponent
-- Credit: @Zauberio

/-!
# Open Connected Neighborhood-Basis Formulation of Multibrot Local Connectivity (`MLC_general_exponent`)
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R3

open Mandelbrot

/-- Every point of `multibrotSet n` has arbitrarily small open connected neighborhoods in `multibrotSet n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (U : Set (multibrotSet n)),
    IsOpen U → x ∈ U → ∃ V : Set (multibrotSet n), V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Bridge from open connected neighborhood bases to `LocallyConnectedSpace (multibrotSet n)`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ (x : multibrotSet n) (U : Set (multibrotSet n)),
      IsOpen U → x ∈ U → ∃ V : Set (multibrotSet n), V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V) →
    LocallyConnectedSpace (multibrotSet n)

theorem main : H1 → H2 → type_of% @Mandelbrot.MLC_general_exponent :=
  fun h1 h2 n => h2 n (h1 n)

end OMA.R_Mandelbrot_MLC_general_exponent_R3
