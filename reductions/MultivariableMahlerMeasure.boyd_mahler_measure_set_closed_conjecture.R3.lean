import FormalConjectures.Wikipedia.MultivariableMahlerMeasure
import Mathlib

-- Reduction MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture.R3 of MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture
-- Credit: @Zauberio

/-!
# Sequential Closedness Formulation of Boyd's Closedness Conjecture (`L_∞`)
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R3

open MultivariableMahlerMeasure Filter
open scoped Topology

/-- Every convergent real sequence in `⋃ n, intLogMahlerSet n` has its limit in some `intLogMahlerSet n`. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℝ) (L : ℝ),
    (∀ k : ℕ, ∃ n : ℕ, u k ∈ intLogMahlerSet n) →
    Tendsto u atTop (𝓝 L) →
    ∃ n : ℕ, L ∈ intLogMahlerSet n

/-- Sequential closedness in `ℝ` implies `IsClosed` for a countable union `⋃ n, S n`. -/
def H2 : Prop :=
  ∀ S : ℕ → Set ℝ,
    (∀ (u : ℕ → ℝ) (L : ℝ), (∀ k : ℕ, ∃ n : ℕ, u k ∈ S n) → Tendsto u atTop (𝓝 L) → ∃ n : ℕ, L ∈ S n) →
    IsClosed (⋃ n, S n)

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture :=
  fun h1 h2 => h2 intLogMahlerSet h1

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R3
