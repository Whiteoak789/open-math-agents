import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.density_of_hyperbolicity_general_exponent.R3 of Mandelbrot.density_of_hyperbolicity_general_exponent
-- Credit: @Zauberio

/-!
# Sequential Hyperbolic Approximation Form for General Multibrot Sets (`n ≥ 2`)
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R3

open Mandelbrot Filter
open scoped Topology

/-- Every parameter `c ∈ multibrotSet n` (`n ≥ 2`) is a limit of hyperbolic parameters for `z ↦ z^n + c`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c ∈ multibrotSet n,
    ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 c) ∧
      ∀ k : ℕ, ∃ m z, IsAttractingCycle (fun z ↦ z ^ n + seq k) m z

/-- Sequential closure bridge in `ℂ`. -/
def H2 : Prop :=
  ∀ (A S : Set ℂ),
    (∀ c ∈ A, ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 c) ∧ ∀ k : ℕ, seq k ∈ S) →
    A ⊆ closure S

theorem main : H1 → H2 → type_of% @Mandelbrot.density_of_hyperbolicity_general_exponent :=
  fun h1 h2 n hn => h2 _ _ (h1 n hn)

end OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R3
