import OMAReductions.R_oeis_a269304_R3_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a269304

private def times : List (ℕ × ℕ) := [
  (4, 5), (6, 7), (4, 6), (4, 4), (1, 1), (3, 9),
  (1, 5), (1, 4), (4, 2), (1, 3), (2, 1), (17, 11),
  (1, 5), (10, 14), (13, 11), (11, 35), (1, 2), (11, 8),
  (11, 6), (1, 1), (3, 8), (1, 2), (5, 6), (3, 2),
  (11, 25), (3, 2)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem meetings : ∀ t : Fin 26,
    let m := 306 + 12 * t.val
    let w := times.getD t.val (0,0)
    (step^[w.1]) m = (step^[w.2]) (m+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a269304_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro m h₁ h₂ hm hd _ _
  let t : Fin 26 := ⟨(m - 306) / 12, by omega⟩
  have ht : 306 + 12 * t.val = m := by dsimp [t]; omega
  have h := meetings t
  dsimp only at h
  rw [ht] at h
  exact ⟨_, _, h⟩
