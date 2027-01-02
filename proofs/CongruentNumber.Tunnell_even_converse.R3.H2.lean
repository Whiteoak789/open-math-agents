import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3
import Mathlib

-- Step CongruentNumber.Tunnell_even_converse.R3.H2
-- Credit: @Zauberio

/-! Even squarefree naturals are `≥ 2`, and positive right triangles witness `congruentNumber`. -/

open CongruentNumber

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R3.H2 := by
  refine ⟨?_, ?_⟩
  · intro n hsqf ⟨k, hk⟩
    have hne0 : n ≠ 0 := hsqf.ne_zero
    omega
  · rintro n ⟨a, b, c, _, _, _, hpyth, harea⟩
    exact ⟨a, b, c, hpyth, harea⟩
