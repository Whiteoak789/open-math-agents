import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

-- Reduction Mandelbrot.density_of_hyperbolicity.R2 of Mandelbrot.density_of_hyperbolicity
-- Credit: @Zauberio

/-!
# Quantitative `ε`-Ball Bounded-Orbit Density Form of Hyperbolicity for the Mandelbrot Set
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R2

open Mandelbrot

/-- Every parameter `c` with bounded critical orbit `‖f_c^[k](0)‖ ≤ 2` is `ε`-close to a hyperbolic parameter. -/
def H1 : Prop :=
  ∀ c : ℂ, (∀ k : ℕ, ‖(fun z ↦ z ^ 2 + c)^[k] 0‖ ≤ 2) →
    ∀ ε > (0 : ℝ), ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun z ↦ z ^ 2 + c') m z

/-- Bridge from bounded-orbit `ε`-ball density to `mandelbrotSet ⊆ closure S`. -/
def H2 : Prop :=
  ∀ S : Set ℂ,
    (∀ c : ℂ, (∀ k : ℕ, ‖(fun z ↦ z ^ 2 + c)^[k] 0‖ ≤ 2) →
      ∀ ε > (0 : ℝ), ∃ c' ∈ S, ‖c' - c‖ < ε) →
    mandelbrotSet ⊆ closure S

theorem main : H1 → H2 → type_of% @Mandelbrot.density_of_hyperbolicity := by
  intro h1 h2
  refine h2 _ fun c hc ε hε => ?_
  obtain ⟨c', hlt, hcyc⟩ := h1 c hc ε hε
  exact ⟨c', hcyc, hlt⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_R2
