import OMAReductions.R_oeis_a006884_R1_H3_R1_H3_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a006884

private def stops : List ℕ := [100, 299, 131, 131, 100, 100, 149, 100, 149, 224, 237, 56, 237, 87, 69, 87, 100, 100, 100, 237, 131, 100, 237, 224, 100, 162, 162, 193, 162, 123, 193, 123, 193, 162, 193, 162, 123, 268, 162, 131, 149, 123, 56, 175, 149, 56, 149, 162, 100, 123, 162, 162, 69, 162, 123, 149, 100, 268, 69, 100, 100, 74, 162, 100, 118, 149, 100, 162, 69, 100, 299, 69, 193, 144, 144, 149, 74, 144, 144, 149, 100, 100, 299, 162, 144, 118, 144, 100, 100, 100, 118, 100, 193, 100, 100, 100, 100, 100, 206, 144, 100, 131, 162, 100, 206, 268, 100, 100, 237, 193, 100, 193, 100, 162, 268, 100, 193, 69, 237, 268, 118, 193, 193, 118, 206]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem trajectories : ∀ i : Fin 125,
    collatz^[stops.getD i.val 0] (131087 + 16 * i.val) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi hr hb _
  let i : Fin 125 := ⟨(n - 131087) / 16, by omega⟩
  have hn : n = 131087 + 16 * i.val := by dsimp [i]; omega
  rw [hn]
  exact ⟨_, trajectories i⟩
