import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R3
import Mathlib

-- Step BatemanHornConjecture.bateman_horn_conjecture.R3.H2
-- Credit: @Zauberio

/-! Equivalence between `∀ ε > 0, |f - g| ≤ ε|g|` eventually and `f ~[atTop] g`. -/

open Asymptotics Filter

theorem OMA.solution : OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3.H2 := by
  intro f g h
  change (f - g) =o[atTop] g
  rw [isLittleO_iff]
  intro c hc
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using h c hc
