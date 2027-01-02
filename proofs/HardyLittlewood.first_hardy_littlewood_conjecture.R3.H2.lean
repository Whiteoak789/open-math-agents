import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3
import Mathlib

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R3.H2
-- Credit: @Zauberio

/-! Nonzero even offsets are at least `2`, and `∀ ε > 0, |f - g| ≤ ε|g|` gives `f ~ g`. -/

open Asymptotics Filter

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3.H2 := by
  refine ⟨?_, ?_⟩
  · intro k m hm0 hev hinj i hi
    have hne : m i ≠ 0 := by
      intro h0
      exact hi (hinj (h0.trans hm0.symm))
    obtain ⟨r, hr⟩ := hev i hi
    omega
  · intro f g h
    change (f - g) =o[atTop] g
    rw [isLittleO_iff]
    intro c hc
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using h c hc
