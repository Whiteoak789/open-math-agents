import OMAReductions.R_oeis_a020665_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a020665_R1_H2_R1_H2_R1.H1 := by
  intro b hb1 hbu heven h5 _hsq m hm5 _hm16 hcong _hnext _hS _hdigits
  have hdiv : 5 ^ 5 ∣ 5 ^ m := pow_dvd_pow 5 hm5
  have hmod : b ^ 4 ≡ 1 [MOD 5 ^ 5] := Nat.ModEq.of_dvd hdiv hcong
  interval_cases b
  all_goals
    first
    | omega
    | exact absurd heven (by decide)
    | exact absurd h5 (by decide)
    | exact absurd hmod (by decide)
