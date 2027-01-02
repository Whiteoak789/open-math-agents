import OMAReductions.R_AgohGiuga_agoh_giuga_R2
import Mathlib

-- Step AgohGiuga.agoh_giuga.R2.H2
-- Credit: @Zauberio

/-! Direct verification of Agoh's congruence at `p = 2` using `bernoulli' 1 = 1/2`. -/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R2.H2 := by
  refine ⟨fun _ => ?_, fun _ => Nat.prime_two⟩
  refine ⟨1, ?_⟩
  have hb : bernoulli' 1 = (1 / 2 : ℚ) := bernoulli'_one
  dsimp only
  rw [show 2 - 1 = 1 by rfl, hb]
  norm_num
