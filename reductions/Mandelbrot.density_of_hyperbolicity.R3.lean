import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.density_of_hyperbolicity.R3 of Mandelbrot.density_of_hyperbolicity
-- Credit: @Zauberio

/-!
# Sequential Hyperbolic Approximation Form of Density of Hyperbolicity
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R3

open Mandelbrot Filter
open scoped Topology

/-- Every parameter `c ∈ mandelbrotSet` is the limit of a sequence of hyperbolic parameters. -/
def H1 : Prop :=
  ∀ c ∈ mandelbrotSet, ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 c) ∧
    ∀ k : ℕ, ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + seq k) m z

/-- Sequential closure bridge in `ℂ`. -/
def H2 : Prop :=
  ∀ (A S : Set ℂ),
    (∀ c ∈ A, ∃ seq : ℕ → ℂ, Tendsto seq atTop (𝓝 c) ∧ ∀ k : ℕ, seq k ∈ S) →
    A ⊆ closure S

theorem main : H1 → H2 → type_of% @Mandelbrot.density_of_hyperbolicity :=
  fun h1 h2 => h2 _ _ h1

end OMA.R_Mandelbrot_density_of_hyperbolicity_R3
